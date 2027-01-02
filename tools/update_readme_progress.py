#!/usr/bin/env python3
"""Refresh both README dashboards from one committed Git snapshot, never drafts.

Only reads Git objects and source-index metadata; does not invoke Lean/Lake, use
the network, or run mathematical checks. The recorded evidence is not a new audit.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
from xml.sax.saxutils import escape, quoteattr

ROOT = Path(__file__).resolve().parents[1]
START = "<!-- progress:begin -->"
END = "<!-- progress:end -->"
COMPLETE = {"proved", "mathlib"}
KNOWN = COMPLETE | {"partial", "pending", "correction"}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# The numbered-object grammar is the same as books/generate_math_formalization_register.py.
# Unnumbered prose and equations do not have a comparable complete inventory.
OBJECT_KINDS = {
    "定义": "definition", "命题": "proposition", "定理": "theorem", "引理": "lemma",
    "推论": "corollary", "例题": "example", "例": "example", "反例": "counterexample",
    "外部输入": "external-input", "基础输入": "external-input", "先修": "external-input",
    "物理模型": "external-model", "公理": "principle", "原理": "principle",
    "猜想": "conjecture", "开放问题": "open-question",
}
OBJECT_START = re.compile(
    rf"^\s*\*\*({'|'.join(OBJECT_KINDS)})\s*(\d+(?:\.(?:\d+|[A-Za-z]))*(?:[a-z])?)(?=\s|[（(。．.:：*])"
)
OBJECT_BOUNDARY = re.compile(r"^\s*\*\*(?:证明|解答|解|外部输入|推导|证明状态)(?=[\s。．.:：（(*])")
EXERCISE_START = re.compile(r'<div\s+data-mb-exercise="([^"]+)">')
NON_PROOF = {"conjecture", "open-question", "external-model"}
KIND_ALIASES = {"def": "definition", "prop": "proposition", "thm": "theorem", "cor": "corollary"}


def git(*args: str) -> str:
    return subprocess.check_output(["git", "-C", str(ROOT), *args], text=True).strip()


class Snapshot:
    def __init__(self, ref: str):
        head = git("rev-parse", "--verify", f"{ref}^{{commit}}")
        # README-only refreshes must not invalidate their own dashboard.
        self.revision = git("log", "-1", "--format=%H", head, "--", "books", "formalization")
        if not self.revision:
            raise ValueError("No committed library data found")
        self.date = git("show", "-s", "--format=%cI", self.revision)
        self.paths = set(git("ls-tree", "-r", "--name-only", self.revision).splitlines())
        self.proc = subprocess.Popen(
            ["git", "-C", str(ROOT), "cat-file", "--batch"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        )

    def read(self, path: str) -> bytes:
        if path not in self.paths:
            raise ValueError(f"Missing snapshot file: {path}")
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.proc.stdin.write(f"{self.revision}:{path}\n".encode())
        self.proc.stdin.flush()
        header = self.proc.stdout.readline().split()
        if len(header) != 3 or header[1] != b"blob":
            raise ValueError(f"Cannot read blob: {path}")
        size = int(header[2])
        data = self.proc.stdout.read(size)
        if len(data) != size or self.proc.stdout.read(1) != b"\n":
            raise ValueError(f"Truncated blob: {path}")
        return data

    def rows(self, path: str):
        for row_number, raw in enumerate(self.read(path).splitlines(), 1):
            if raw.strip():
                try:
                    yield json.loads(raw)
                except ValueError as error:
                    raise ValueError(f"Invalid JSON at {path}:{row_number}") from error

    def close(self):
        assert self.proc.stdin is not None
        self.proc.stdin.close()
        if self.proc.wait():
            raise RuntimeError("git cat-file failed")


def catalog(snapshot: Snapshot, path: str):
    groups = {}
    slugs = {}
    group = None
    # Preserve the published catalog's order, labels and explicit stable anchors.
    for line in snapshot.read(path).decode().splitlines():
        anchor = re.fullmatch(r'<a name="([^"]+)"></a>', line)
        if anchor:
            group = anchor[1]
        elif line.startswith("## ") and group:
            groups[group] = line[3:]
        else:
            book = re.match(r"^- \[([^\]\n]+)\]\(([^)]+)\)", line)
            if book and group:
                slug = book[2].split("/", 1)[0]
                if slug in slugs:
                    raise ValueError(f"Duplicate catalog entry: {slug}")
                slugs[slug] = group
    if not groups or not slugs or set(slugs.values()) - set(groups):
        raise ValueError(f"Invalid catalog grouping: {path}")
    return groups, slugs


def msc(snapshot: Snapshot):
    covered, missing, primary = set(), set(), set()
    for line in snapshot.read("books/MSC2020_LEVEL2_COVERAGE.md").decode().splitlines():
        cells = [x.strip() for x in line.strip().strip("|").split("|")]
        if len(cells) != 5 or not re.fullmatch(r"\d\d", cells[0]):
            continue
        # Only the all-codes inventory table, not subsequent evidence tables.
        if not all(re.fullmatch(r"(?:\d\d[A-Z](?:,\s*\d\d[A-Z])*)|—", c) for c in cells[1:]):
            continue
        primary.add(cells[0])
        covered.update(re.findall(r"\b\d\d[A-Z]\b", " ".join(cells[1:4])))
        missing.update(re.findall(r"\b\d\d[A-Z]\b", cells[4]))
    if not primary or not covered or covered & missing:
        raise ValueError("MSC inventory missing or inconsistent")
    return len(primary), len(covered), len(covered | missing)


def numbered_objects(raw: bytes):
    """Find explicit numbered objects and exercise spans, using the register grammar."""
    lines = raw.decode("utf-8").splitlines()
    starts = []
    inside_code = False
    for i, line in enumerate(lines):
        if line.lstrip().startswith("```"):
            inside_code = not inside_code
            continue
        if inside_code:
            continue
        label = OBJECT_START.match(line)
        exercise = EXERCISE_START.search(line)
        if label:
            starts.append((i, OBJECT_KINDS[label[1]], label[2]))
        if exercise:
            starts.append((i, "exercise", exercise[1]))
    result = []
    for i, (start, kind, identifier) in enumerate(starts):
        stop = starts[i + 1][0] if i + 1 < len(starts) else len(lines)
        if kind == "exercise":
            stop = next((j + 1 for j in range(start + 1, len(lines))
                         if lines[j].strip() == "</div>"), 0)
            if not stop:
                return []  # Cannot establish full chapter coverage from a malformed span.
        else:
            stop = next((j for j in range(start + 1, stop) if lines[j].startswith("## ")), stop)
            stop = next((j for j in range(start + 1, stop) if OBJECT_BOUNDARY.match(lines[j])), stop)
        if kind not in NON_PROOF:
            result.append((start + 1, stop, kind, identifier))
    return result


def exact_excerpt(lines, location):
    start, end = location["start_line"], location["end_line"]
    if not 1 <= start <= end <= len(lines):
        return False
    excerpt = b"".join(lines[start - 1:end])
    return (hashlib.sha256(excerpt).hexdigest() == location["sha256"] and
            location["title"].encode("utf-8") in excerpt)


def chapter_coverage(snapshot, chapters, evidence_by_path, status_by_source):
    touched, full = Counter(), Counter()
    # Only candidate chapters with indexed evidence need source reads: the
    # remaining denominator chapters cannot satisfy either predicate.
    group_by_file = {path: group for group, paths in chapters.items() for path in paths}

    @lru_cache(maxsize=4)
    def solution_lines(path):
        return snapshot.read(path).splitlines(keepends=True) if path in snapshot.paths else ()

    def exercise_answer(record, identifier):
        source, solution = record["source"], record.get("solution")
        if (not solution or solution.get("status") != "conclusions_matched" or
                source.get("id") != identifier or solution.get("for") != identifier):
            return False
        lines = solution_lines(solution["path"])
        return (exact_excerpt(lines, solution) and
                f'data-mb-for="{identifier}"'.encode("utf-8") in
                b"".join(lines[solution["start_line"]-1:solution["end_line"]]))

    for path in sorted(evidence_by_path.keys() & group_by_file.keys()):
        raw = snapshot.read(path)
        lines = raw.splitlines(keepends=True)
        file_hash = hashlib.sha256(raw).hexdigest()
        valid = []
        for record in evidence_by_path[path]:
            source = record["source"]
            if (status_by_source[path, source["sha256"]] <= COMPLETE and
                    exact_excerpt(lines, source)):
                valid.append(record)
        if not valid:
            continue
        group = group_by_file[path]
        touched[group] += 1
        # Full here is deliberately an evidence-matched lower bound, not a claim
        # that every statement in the unnumbered prose has been formalized.
        by_start = defaultdict(list)
        for record in valid:
            if record["source"]["file_sha256"] == file_hash:
                by_start[record["source"]["start_line"]].append(record)

        def matches(item):
            start, end, kind, identifier = item
            return any(
                KIND_ALIASES.get(record["kind"], record["kind"]) == kind and
                record["source"]["end_line"] >= end and
                (kind != "exercise" or exercise_answer(record, identifier))
                for record in by_start[start]
            )

        objects = numbered_objects(raw)
        if objects and all(matches(item) for item in objects):
            full[group] += 1
    return touched, full


def editorial_review_coverage(snapshot, slugs, chapter_numbers):
    """Count unique chapters with a committed substantive Chinese review receipt.

    Titles, visual-only entries, mathematics-only corrections, and answer-only
    follow-ups are not additional reviewed chapters. A receipt records review
    history, not formal verification or a new audit of subsequent edits.
    """
    reviewed = defaultdict(set)
    ledger = "books/TEXTBOOK_EDITORIAL_REVIEW.jsonl"
    if ledger not in snapshot.paths:
        return reviewed
    for row in snapshot.rows(ledger):
        review = row.get("math_review")
        if (row.get("schema") != "math-library.textbook-editorial-review/1" or
                row.get("scope") not in (None, "chapter_prose_and_answers") or
                not isinstance(review, dict) or
                review.get("kind") != "manual_text_and_selected_calculations"):
            continue
        book = row.get("book")
        bounds = row.get("chapters")
        if book not in slugs or not isinstance(bounds, list) or len(bounds) != 2:
            raise ValueError("Malformed full-chapter review receipt")
        first, last = bounds
        if (type(first) is not int or type(last) is not int or
                not 0 < first <= last or last-first > 10000):
            raise ValueError("Invalid review chapter range")
        for number in range(first, last+1):
            paths = chapter_numbers[book].get(number, set())
            # The ledger uses chapter numbers. Do not choose between ambiguous
            # same-number chapters or count removed/unpublished chapters.
            if len(paths) == 1:
                reviewed[slugs[book]].update(paths)
    return reviewed


def progress_json(data):
    """Stable machine-readable counts; percentages belong to presentation."""
    metrics = {}
    names = ("planned", "chapters", "reviewed", "bilingual", "chapter_touched", "chapter_full")
    for name in names:
        metrics[name] = sum(data[name].values())
    return {
        "schema": 1, "sourceRevision": data["revision"], "sourceDate": data["date"],
        "bookCount": sum(data["books"].values()),
        "plannedChapters": metrics["planned"], "draftChapters": metrics["chapters"],
        "reviewedChapters": metrics["reviewed"], "bilingualChapters": metrics["bilingual"],
        "leanEvidenceChapters": metrics["chapter_touched"], "leanMatchedChapters": metrics["chapter_full"],
        "mscCovered": data["covered"], "mscTotal": data["codes"],
        "groups": {key: {
            "plannedChapters": data["planned"].get(key, 0),
            "draftChapters": data["chapters"].get(key, 0),
            "reviewedChapters": data["reviewed"].get(key, 0),
            "bilingualChapters": data["bilingual"].get(key, 0),
            "leanEvidenceChapters": data["chapter_touched"].get(key, 0),
            "leanMatchedChapters": data["chapter_full"].get(key, 0),
        } for key in data["zh"]},
    }


def collect(snapshot: Snapshot):
    zh, slugs = catalog(snapshot, "books/CATALOG.md")
    en, en_slugs = catalog(snapshot, "books/CATALOG.en.md")
    if set(zh) != set(en) or any(slugs.get(s) != group for s, group in en_slugs.items()):
        raise ValueError("Bilingual catalog group mismatch")
    book_counts = Counter(slugs.values())
    chapters = defaultdict(set)
    planned = defaultdict(set)
    bilingual = defaultdict(set)
    chapter_numbers = defaultdict(lambda: defaultdict(set))
    for slug, group in slugs.items():
        manifest = json.loads(snapshot.read(f"books/{slug}/book.json"))
        for entry in manifest["chapters"]:
            relative = PurePosixPath(entry["file"])
            if relative.is_absolute() or ".." in relative.parts:
                raise ValueError(f"Invalid chapter path: {relative}")
            match = re.fullmatch(r"(\d+)[_-].+\.md", relative.name)
            path = f"books/{slug}/{relative}"
            if not match or int(match[1]) <= 0:
                continue
            planned[group].add(path)
            if path not in snapshot.paths:
                continue
            chapters[group].add(path)
            chapter_numbers[slug][int(match[1])].add(path)
            for locale, translation in manifest.get("locales", {}).items():
                if not locale.lower().startswith("en"):
                    continue
                translated = translation.get("chapters", {}).get(entry["id"], {})
                translated_file = translated.get("file")
                if not isinstance(translated_file, str) or not translated_file:
                    continue
                translated_path = PurePosixPath(translated_file)
                if translated_path.is_absolute() or ".." in translated_path.parts:
                    raise ValueError(f"Invalid translated chapter path: {translated_path}")
                if (translated_path != relative and
                        f"books/{slug}/{translated_path}" in snapshot.paths):
                    bilingual[group].add(path)
                    break

    reviewed = editorial_review_coverage(snapshot, slugs, chapter_numbers)

    indexes = sorted(p for p in snapshot.paths if p.startswith("formalization/") and p.endswith(".jsonl"))
    records, status_by_source = 0, defaultdict(set)
    evidence_by_path = defaultdict(list)
    for index in indexes:
        for record in snapshot.rows(index):
            source = record["source"]
            path, digest, status = source["path"], source["sha256"], record["status"]
            if not re.fullmatch(r"[0-9a-f]{64}", digest) or status not in KNOWN:
                raise ValueError(f"Invalid source-index metadata: {index}")
            parts = PurePosixPath(path).parts
            if len(parts) < 3 or parts[0] != "books" or parts[1] not in slugs:
                raise ValueError(f"Unclassified source in {index}: {path}")
            if status in COMPLETE:
                declarations = record.get("lean")
                if not declarations or any(
                    not isinstance(d.get("axioms"), list) or
                    set(d["axioms"]) - STANDARD_AXIOMS for d in declarations
                ):
                    raise ValueError(f"Unqualified complete evidence: {index}")
            # Same text fingerprint in the same file counts once, even across
            # revisions. Conflicting states are kept apart from complete evidence.
            status_by_source[(path, digest)].add(status)
            if status in COMPLETE:
                evidence_by_path[path].append(record)
            records += 1

    categories = Counter()
    complete_by_group = Counter()
    for (path, _), states in status_by_source.items():
        if states <= COMPLETE:
            categories["proved" if "proved" in states else "mathlib"] += 1
            complete_by_group[slugs[PurePosixPath(path).parts[1]]] += 1
        elif len(states) > 1:
            categories["mixed"] += 1
        else:
            categories[next(iter(states))] += 1

    touched, full = chapter_coverage(snapshot, chapters, evidence_by_path, status_by_source)
    register = sum(1 for _ in snapshot.rows("books/FORMALIZATION_REGISTER.jsonl"))
    lean_files = sum(p.startswith("formalization/") and p.endswith(".lean") for p in snapshot.paths)
    primary, covered, codes = msc(snapshot)
    return {
        "zh": zh, "en": en, "books": book_counts, "chapters": {k: len(v) for k, v in chapters.items()},
        "planned": {k: len(v) for k, v in planned.items()},
        "reviewed": {k: len(v) for k, v in reviewed.items()},
        "bilingual": {k: len(v) for k, v in bilingual.items()},
        "complete": complete_by_group, "chapter_touched": touched, "chapter_full": full,
        "categories": categories, "records": records,
        "spans": len(status_by_source), "indexes": len(indexes), "register": register,
        "lean_files": lean_files, "primary": primary, "covered": covered, "codes": codes,
        "revision": snapshot.revision, "date": snapshot.date, "en_catalog_count": len(en_slugs),
    }


def dashboard_markup(data, language: str) -> str:
    books = sum(data["books"].values())
    chapters = sum(data["chapters"].values())
    complete = sum(data["complete"].values())
    touched = sum(data["chapter_touched"].values())
    full = sum(data["chapter_full"].values())
    progress = progress_json(data)
    if language == "zh":
        alt = (f"教材 {books:,} 册；正文 {chapters:,} 章；Lean 源文件 {data['lean_files']:,}；"
               f"MSC 二级教学入口 {data['covered']}/{data['codes']}；完整形式化证据片段 {complete:,}；"
               f"有完整证据章节 {touched:,}/{chapters:,}（{touched/chapters:.1%}）；"
               f"编号对象全部匹配章节 {full:,}/{chapters:,}（{full/chapters:.1%}）。"
               f"初稿 {progress['draftChapters']:,}/{progress['plannedChapters']:,}，中文复审 {progress['reviewedChapters']:,}，英文正文 {progress['bilingualChapters']:,}。")
    else:
        alt = (f"{books:,} books; {chapters:,} chapters; {data['lean_files']:,} Lean source files; "
               f"{data['covered']}/{data['codes']} MSC secondary teaching entry points; "
               f"{complete:,} source fragments with complete recorded evidence; "
               f"{touched:,}/{chapters:,} chapters with evidence ({touched/chapters:.1%}); "
               f"{full:,}/{chapters:,} chapters with all numbered objects matched ({full/chapters:.1%}). "
               f"Drafts {progress['draftChapters']:,}/{progress['plannedChapters']:,}; reviewed {progress['reviewedChapters']:,}; English chapters {progress['bilingualChapters']:,}.")
    return ("<picture>\n"
            f'  <source media="(prefers-color-scheme: dark)" srcset="assets/progress/{language}-dark.svg">\n'
            f'  <img alt={quoteattr(alt)} src="assets/progress/{language}-light.svg">\n'
            "</picture>")


def dashboard_svg(data, language: str, dark: bool) -> str:
    """Small static, self-contained SVG; GitHub needs no scripts or CSS injection."""
    colors = (
        dict(card="#161b22", border="#30363d", text="#f0f6fc", muted="#9da7b3",
             track="#30363d", blue="#58a6ff", green="#3fb950", teal="#39c5cf")
        if dark else
        dict(card="#f6f8fa", border="#d0d7de", text="#1f2328", muted="#57606a",
             track="#d8dee4", blue="#0969da", green="#1a7f37", teal="#087f8c")
    )
    theme = "dark" if dark else "light"
    total = sum(data["complete"].values())
    c = data["categories"]
    zh = language == "zh"
    title = "Math Library 进度" if zh else "Math Library progress"
    elements = [f'<svg xmlns="http://www.w3.org/2000/svg" width="920" height="510" viewBox="0 0 920 510" role="img">',
                f'<title>{escape(title)} ({theme})</title>',
                '<g font-family="system-ui, -apple-system, BlinkMacSystemFont, Segoe UI, PingFang SC, Microsoft YaHei, sans-serif">']

    def rect(x, y, w, h, fill, radius=8, stroke=None):
        if w <= 0:
            return
        outline = f' stroke="{stroke}"' if stroke else ""
        elements.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{radius}" fill="{fill}"{outline}/>')

    def txt(x, y, value, size, color, weight=400, anchor="start"):
        elements.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" '
                        f'text-anchor="{anchor}" fill="{color}">{escape(str(value))}</text>')

    def card(x, y, w, h):
        rect(x + .5, y + .5, w - 1, h - 1, colors["card"], 12, colors["border"])

    metrics = [
        ("教材" if zh else "Textbooks", sum(data["books"].values()),
         f"{len(data['zh'])} 个学科卷群" if zh else f"{len(data['en'])} subject groups"),
        ("正文章节" if zh else "Chapters", sum(data["chapters"].values()),
         "已提交的编号正文" if zh else "Committed numbered chapters"),
        ("Lean 源文件" if zh else "Lean source files", data["lean_files"],
         "已提交" if zh else "Committed source files"),
    ]
    for i, (label, value, subtitle) in enumerate(metrics):
        x = i * 310
        card(x, 0, 300, 104)
        txt(x + 20, 27, label, 16, colors["muted"], 600)
        txt(x + 20, 67, f"{value:,}", 35, colors["text"], 650)
        txt(x + 20, 89, subtitle, 13, colors["muted"])

    card(0, 364, 455, 146)
    txt(20, 392, "MSC 二级教学入口" if zh else "MSC secondary entry points", 16, colors["muted"], 600)
    txt(20, 429, f"{data['covered']}/{data['codes']}", 31, colors["text"], 650)
    ratio = data["covered"] / data["codes"]
    txt(435, 427, f"{ratio:.1%}", 19, colors["green"], 600, "end")
    rect(20, 441, 415, 9, colors["track"], 5)
    rect(20, 441, round(415 * ratio, 2), 9, colors["green"], 5)
    txt(20, 478, "仅表示已有教学材料入口" if zh else "Teaching entry points only", 14, colors["muted"])
    txt(20, 496, "不是整类数学的完成率" if zh else "Not a measure of complete subject coverage", 12, colors["muted"])

    card(465, 364, 455, 146)
    txt(485, 392, "完整形式化证据片段" if zh else "Complete recorded evidence", 16, colors["muted"], 600)
    txt(485, 429, f"{total:,}", 31, colors["text"], 650)
    rect(485, 441, 415, 9, colors["track"], 5)
    if total:
        rect(485, 441, 415, 9, colors["teal"], 5)
        rect(485, 441, round(415*c["proved"]/total, 2), 9, colors["blue"], 5)
    rect(485, 466, 9, 9, colors["blue"], 2)
    txt(500, 475, f"本库证明  {c['proved']:,}" if zh else f"Library proofs  {c['proved']:,}", 14, colors["text"])
    rect(708, 466, 9, 9, colors["teal"], 2)
    txt(723, 475, f"Mathlib 复用  {c['mathlib']:,}" if zh else f"Mathlib reuse  {c['mathlib']:,}", 14, colors["text"])
    txt(485, 496, "色带为完整证据的构成，不是全库完成率" if zh else "Composition of recorded evidence, not overall completion", 12, colors["muted"])

    p = progress_json(data)
    stages = [
        ("初稿" if zh else "Draft coverage", p["draftChapters"], p["plannedChapters"], colors["green"],
         "当前目录编号正文已落盘" if zh else "Registered numbered drafts present"),
        ("中文复审" if zh else "Chinese review", p["reviewedChapters"], p["draftChapters"], colors["blue"],
         "已登记实质语体与数学复审" if zh else "Substantive language and mathematical review"),
        ("双语化" if zh else "Bilingual availability", p["bilingualChapters"], p["draftChapters"], colors["teal"],
         "存在对应英文正文，不等于双语复审" if zh else "English chapter exists; not bilingual re-review"),
        ("Lean 编号对象全匹配" if zh else "Lean: all numbered objects", p["leanMatchedChapters"], p["draftChapters"], colors["blue"],
         "当前编号对象及配答证据全部匹配" if zh else "All numbered objects and answers matched"),
    ]
    for i, (label, completed, denominator, accent, subtitle) in enumerate(stages):
        x, y = (i % 2)*465, 112 + (i//2)*126
        card(x, y, 455, 120)
        txt(x+20, y+27, label, 16, colors["muted"], 600)
        txt(x+20, y+64, f"{completed:,}/{denominator:,}", 30, colors["text"], 650)
        ratio = completed/denominator if denominator else 0
        txt(x+435, y+62, f"{ratio:.1%}", 19, accent, 600, "end")
        rect(x+20, y+76, 415, 9, colors["track"], 5)
        rect(x+20, y+76, round(415*ratio, 2), 9, accent, 5)
        txt(x+20, y+107, subtitle, 13, colors["muted"])
    return "\n".join(elements + ["</g>", "</svg>", ""])


def render(data, language: str) -> str:
    groups = data[language]
    c = data["categories"]
    chapters = sum(data["chapters"].values())
    touched = sum(data["chapter_touched"].values())
    full = sum(data["chapter_full"].values())
    parts = [START]
    progress = progress_json(data)
    revision = data["revision"]
    link = f"https://github.com/glenzli/math-library/commit/{revision}"
    if language == "zh":
        parts += [
            f"数据快照：[{revision[:8]}]({link}) · {data['date'][:10]}（已提交内容；非实时工作区）",
            "",
            dashboard_markup(data, language),
            "",
            f"- 初稿：{progress['draftChapters']:,}/{progress['plannedChapters']:,} 个当前目录编号正文文件存在；这是当前书目覆盖，不是全数学完成率。",
            f"- 中文复审：{progress['reviewedChapters']:,}/{chapters:,} 章登记过实质教材语体与数学复审（非人工通审或重新验证）。双语化：{progress['bilingualChapters']:,}/{chapters:,} 章有实际英文正文，不等于本轮双语复审完成。",
            f"- MSC：盘点 {data['primary']} 个一级类；{data['covered']} 个二级类已有至少一处教学材料入口，不表示整个类别已写完。",
            f"- 形式化：{data['records']:,} 条来源索引记录，按原文路径与片段哈希去重后 {data['spans']:,} 个片段。"
            f" 完整证据中本库证明 {c['proved']:,}、Mathlib 精确复用 {c['mathlib']:,}；"
            f"部分/待处理 {c['partial']+c['pending']:,}、待核定修正 {c['correction']:,}、混合状态 {c['mixed']:,} 未计入完整。",
            f"- 章节覆盖：{touched:,}/{chapters:,} 章（{touched/chapters:.1%}）有至少一处完整证据与当前原文片段匹配；"
            f"{full:,}/{chapters:,} 章（{full/chapters:.1%}）全部可识别编号对象与题解均有完整证据，为保守的编号对象覆盖口径，不代表未编号叙述已完成。",
            f"- 教材对象登记目前 {data['register']:,} 条；登记与形式化来源索引范围不同且仍在扩充，不以其作为全库形式化百分比的分母。",
            "",
            "### 按学科看进度",
            "",
            "| 学科（点击进入书目） | 册 | 初稿章 | 中文复审章 | 双语正文 | Lean 有证据章 | Lean 编号全匹配章 | 完整证据片段 |",
            "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        ]
        catalog_name = "CATALOG.md"
        note = "章数：书目对应 book.json 中存在的非零编号正文；含子卷，不重复计算翻译。完整证据：来源索引已登记 proved/mathlib、声明与标准公理元数据齐全且同一片段无其他未完成状态；按文件路径和原文 SHA-256 去重。有证据章要求当前原文区间 SHA-256 匹配。编号全匹配章要求当前整章文件哈希一致，按教材登记器现有编号规则识别的全部非开放证明对象均有对应完整证据，习题配答须结论已核对且当前原文区间匹配；不包含未编号叙述，不将未识别对象或开放问题算作已证。统计脚本只读 Git 快照，不重新审查数学或执行 Lean。"
    else:
        parts += [
            f"Data snapshot: [{revision[:8]}]({link}) · {data['date'][:10]} (committed data, not live working files)",
            "",
            dashboard_markup(data, language),
            "",
            f"- Drafts: {progress['draftChapters']:,}/{progress['plannedChapters']:,} registered numbered source files exist; this is catalog coverage, not completion of all mathematics.",
            f"- Chinese review: {progress['reviewedChapters']:,}/{chapters:,} chapters have substantive review receipts (not a fresh audit or complete human review). Bilingual availability: {progress['bilingualChapters']:,}/{chapters:,} have an English chapter file, not a completed bilingual re-review.",
            f"- MSC: {data['primary']} primary classes inventoried; {data['covered']} secondary classes have at least one teaching entry point, not complete class coverage.",
            f"- Formalization: {data['records']:,} source-index rows, {data['spans']:,} distinct path/hash fragments. "
            f"Complete evidence: {c['proved']:,} library proofs and {c['mathlib']:,} exact Mathlib reuses. "
            f"Partial/pending {c['partial']+c['pending']:,}, corrections {c['correction']:,}, and mixed status {c['mixed']:,} are excluded.",
            f"- Chapters: {touched:,}/{chapters:,} ({touched/chapters:.1%}) have at least one complete evidence fragment matching current source; "
            f"{full:,}/{chapters:,} ({full/chapters:.1%}) have all identifiable numbered objects and paired solutions matched, a conservative numbered-object metric, not a claim about every unnumbered statement.",
            f"- The textbook register contains {data['register']:,} entries. It covers a different, still-growing inventory, not a denominator for total formalization.",
            "",
            "### Progress by subject",
            "",
            "| Subject (catalog link) | Books | Draft chapters | Chinese reviewed | Bilingual chapters | Lean evidence | Lean all numbered objects | Complete evidence fragments |",
            "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        ]
        catalog_name = "CATALOG.en.md"
        note = "Chapters are existing nonzero-numbered Markdown files registered in the canonical Chinese catalog's book.json manifests, including subvolumes but not duplicate translations. Complete evidence means a source-index entry marked proved/mathlib with declaration and standard-axiom metadata, and no competing incomplete status for the same path/SHA-256. Chapter coverage requires a matching current source-span SHA-256. All-numbered-object coverage requires a matching current whole-chapter hash and complete evidence for every identifiable non-open numbered object under the existing register grammar, with matched and source-bound exercise solutions. It excludes unnumbered prose and does not claim open questions are proved. The script neither re-audits mathematics nor runs Lean."
    for group, label in groups.items():
        parts.append(f"| [{label}](books/{catalog_name}#{group}) | {data['books'][group]:,} | {data['chapters'].get(group, 0):,} | {data['reviewed'].get(group, 0):,} | {data['bilingual'].get(group, 0):,} | {data['chapter_touched'][group]:,} | {data['chapter_full'][group]:,} | {data['complete'][group]:,} |")
    parts += ["", f"> {note}", END]
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="HEAD", help="Committed reference (default HEAD)")
    parser.add_argument("--check", action="store_true", help="Check for stale dashboard without writing")
    parser.add_argument("--export-json", action="store_true", help="Output only the shared progress data from the committed snapshot; never write")
    parser.add_argument("--repo", type=Path, help="Git repository to read in export mode")
    args = parser.parse_args()
    if args.repo is not None:
        if not args.export_json:
            parser.error("--repo is only permitted with --export-json")
        global ROOT
        ROOT = args.repo.resolve()
    snapshot = Snapshot(args.ref)
    try:
        data = collect(snapshot)
    finally:
        snapshot.close()
    if args.export_json:
        print(json.dumps(progress_json(data), ensure_ascii=False))
        return 0
    # Validate both marker pairs before any write.
    updates = []
    for path, language in [(ROOT / "README.md", "zh"), (ROOT / "README.en.md", "en")]:
        old = path.read_text(encoding="utf-8")
        if old.count(START) != 1 or old.count(END) != 1 or old.index(START) >= old.index(END):
            raise ValueError(f"Missing/invalid progress markers in {path.name}")
        new = old[:old.index(START)] + render(data, language) + old[old.index(END) + len(END):]
        if new != old:
            updates.append((path, new))
    for language in ("zh", "en"):
        for dark in (False, True):
            name = f"{language}-{'dark' if dark else 'light'}.svg"
            path = ROOT / "assets" / "progress" / name
            new = dashboard_svg(data, language, dark)
            if not path.exists() or path.read_text(encoding="utf-8") != new:
                updates.append((path, new))
    for path, new in updates:
        if not args.check:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(new, encoding="utf-8")
        print(f"{'STALE' if args.check else 'Updated'}: {path.relative_to(ROOT)}")
    if not updates:
        print("Both dashboards and SVG cards are current.")
    return int(args.check and bool(updates))


if __name__ == "__main__":
    raise SystemExit(main())
