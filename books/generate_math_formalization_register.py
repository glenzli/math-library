#!/usr/bin/env python3
"""Index stable mathematical statements for the manuscript's later formalization."""

import argparse
import hashlib
import json
from pathlib import Path
import re


BOOKS = Path(__file__).resolve().parent
OUTPUT = BOOKS / "FORMALIZATION_REGISTER.jsonl"
KINDS = {
    "定义": "definition",
    "命题": "proposition",
    "定理": "theorem",
    "引理": "lemma",
    "推论": "corollary",
    "例题": "example",
    "例": "example",
    "反例": "counterexample",
    "外部输入": "external-input",
    "基础输入": "external-input",
    "先修": "external-input",
    "物理模型": "external-model",
    "公理": "principle",
    "原理": "principle",
    "猜想": "conjecture",
    "开放问题": "open-question",
}
LABELS = "|".join(KINDS)
NUMBER = r"\d+(?:\.(?:\d+|[A-Za-z]))*(?:[a-z])?"
START = re.compile(rf"^\s*\*\*({LABELS})\s*({NUMBER})(?=\s|[（(。．.:：*])")
REFERENCE = re.compile(rf"({LABELS})\s*({NUMBER})")
BOUNDARY = re.compile(r"^\s*\*\*(?:证明|解答|解|外部输入|推导|证明状态)(?=[\s。．.:：（(*])")
CHAPTER = re.compile(r"^(?!00_)\d{2}_")
EXERCISE = re.compile(r'<div\s+data-mb-exercise="([^"]+)">')
SOLUTION = re.compile(r'<div\s+data-mb-solution="([^"]+)"\s+data-mb-for="([^"]+)">')
FRONTIER = re.compile(r"^##\s+.*(?:外部输入|近年进展)")
OPEN = re.compile(r"(?:猜想.{0,60}(?:未在|未解|尚未|仍然开放)|(?:未解决|仍然开放|仍是开放|作为猜想|研究边界))")
PREEXISTING_BOOKS = {
    "abstract-algebra", "point-set-topology", "category-theory",
    "homological-algebra", "algebraic-topology", "sheaf-theory",
    "arithmetic-tensor-geometry", "condensed-mathematics",
}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def locate_div(lines, start):
    for index in range(start + 1, len(lines)):
        if lines[index].strip() == "</div>":
            return index
    raise ValueError(f"Unclosed exercise or answer at line {start + 1}")


def label_id(book, chapter, kind, number):
    return f"{book}/{chapter}/{kind}-{number}"


def source_record(book, chapter, path, start, stop, heading):
    return {
        "book_id": book,
        "chapter_id": chapter,
        "file": path.relative_to(BOOKS).as_posix(),
        "line_start": start + 1,
        "line_end": stop,
        "section": heading,
        "source_sha256": sha256(path),
    }


def chapter_items(book, chapter, path, solution_entries, earlier_chapters):
    lines = path.read_text(encoding="utf-8").splitlines()
    starts = []
    heading = ""
    inside_code = False
    for index, line in enumerate(lines):
        if line.lstrip().startswith("```"):
            inside_code = not inside_code
            continue
        if inside_code:
            continue
        if line.startswith("#"):
            heading = line.lstrip("# ")
        match = START.match(line)
        if match:
            starts.append((index, match.group(1), match.group(2), heading))
        exercise = EXERCISE.search(line)
        if exercise:
            starts.append((index, "exercise", exercise.group(1), heading))

    entries = []
    for position, (start, label, number, heading) in enumerate(starts):
        next_item = starts[position + 1][0] if position + 1 < len(starts) else len(lines)
        if label == "exercise":
            stop = locate_div(lines, start)
            statement = "\n".join(lines[start + 1:stop]).strip()
            kind = "exercise"
            record = source_record(book, chapter, path, start, stop + 1, heading)
            record["answer"] = solution_entries.get(number)
            context = statement + "\n" + (record["answer"]["text_md"] if record["answer"] else "")
            proof_status = "paper_solution_present" if record["answer"] else "solution_not_indexed"
        else:
            stop = next_item
            for index in range(start + 1, next_item):
                if lines[index].startswith("## "):
                    stop = index
                    break
            statement_stop = next((index for index in range(start + 1, stop) if BOUNDARY.match(lines[index])), stop)
            statement = "\n".join(lines[start:statement_stop]).strip()
            kind = KINDS[label]
            record = source_record(book, chapter, path, start, statement_stop, heading)
            record["item_end_line"] = stop
            if statement_stop < stop:
                record["exposition_start_line"] = statement_stop + 1
            context = "\n".join(lines[start:stop])
            if kind == "definition":
                proof_status = "definition"
            elif kind == "external-input":
                proof_status = "external_input_or_reference"
            elif kind == "external-model":
                proof_status = "physical_model_input"
            elif kind == "principle":
                proof_status = "foundational_principle"
            elif kind in ("conjecture", "open-question"):
                proof_status = "open_question_or_conjecture"
            elif kind in ("example", "counterexample"):
                proof_status = "worked_example"
            elif re.search(r"\*\*外部输入|作为外部输入|证明见", context):
                proof_status = "external_input_or_reference"
            elif re.search(r"\*\*证明", context):
                proof_status = "paper_proof_present"
            else:
                proof_status = "statement_to_review"

        references = []
        for ref_label, ref_number in REFERENCE.findall(context):
            if (ref_label, ref_number) != (label, number):
                ref = (KINDS[ref_label], ref_number)
                if ref not in references:
                    references.append(ref)
        record.update({
            "id": label_id(book, chapter, kind, number),
            "kind": kind,
            "number": number,
            "statement_with_conditions_md": statement,
            "paper_status": proof_status,
            # These references are the explicit numbered references in the source;
            # implicit and cross-volume assumptions are checked when that edition is locked.
            "dependency_references": [{"kind": k, "number": n} for k, n in references],
            "named_external_inputs": list(dict.fromkeys(re.findall(
                r"\*\*(?:外部输入|基础输入)\s*[:：]\s*([^*\n]+)\*\*", context
            ))),
            "source_links": list(dict.fromkeys(re.findall(r"\]\((https://[^)\s]+)\)", context))),
            "cross_volume_links": list(dict.fromkeys(re.findall(r"\]\((\.\./[^)\s]+\.md(?:#[^)\s]+)?)\)", context))),
            "preceding_chapter_ids": earlier_chapters.copy(),
            "semantic_dependencies_status": "verify_at_edition_review",
            "lean_status": "not_a_proof_claim" if kind in ("conjecture", "open-question", "external-model") else "second_phase_pending",
        })
        entries.append(record)
    return entries


def solution_items(book_path, manifest):
    result = {}
    files = [book_path / entry["file"] for entry in manifest["chapters"]
             if Path(entry["file"]).name in ("SOLUTIONS.md", "COMPREHENSIVE_SOLUTIONS.md")]
    for file in files:
        if not file.is_file():
            continue
        lines = file.read_text(encoding="utf-8").splitlines()
        version = sha256(file)
        for start, line in enumerate(lines):
            match = SOLUTION.search(line)
            if not match:
                continue
            stop = locate_div(lines, start)
            answer_id, exercise_id = match.groups()
            answer = {
                "id": answer_id,
                "file": file.relative_to(BOOKS).as_posix(),
                "line_start": start + 1,
                "line_end": stop + 1,
                "source_sha256": version,
                "text_md": "\n".join(lines[start + 1:stop]).strip(),
            }
            if exercise_id in result and result[exercise_id]["text_md"] != answer["text_md"]:
                raise ValueError(f"Multiple distinct answers for {exercise_id} in {book_path.name}")
            result[exercise_id] = answer
    return result


def frontier_items(book, book_path):
    path = book_path / "FRONTIER.md"
    if not path.is_file():
        return []
    lines = path.read_text(encoding="utf-8").splitlines()
    candidates = [i for i, line in enumerate(lines) if FRONTIER.match(line)]
    if not candidates:
        # Guides with a different heading still retain a stable external-result ID.
        candidates = [i for i, line in enumerate(lines)
                      if re.search(r"\*\*.*外部输入", line) and not line.startswith("##")][:1]
    records = []
    for i, start in enumerate(candidates, 1):
        stop = next((j for j in range(start + 1, len(lines)) if lines[j].startswith("## ")), len(lines))
        record = source_record(book, "recent-research", path, start, stop, lines[start].lstrip("# "))
        record.update({
            "id": label_id(book, "recent-research", "external-result", str(i)),
            "kind": "external-result", "number": str(i),
            "statement_with_conditions_md": "\n".join(lines[start:stop]).strip(),
            "paper_status": "external_input_or_reference",
            "source_links": re.findall(r"https://[^)\s]+", path.read_text(encoding="utf-8")),
            "semantic_dependencies_status": "verify_at_edition_review",
            "lean_status": "not_yet_selected_for_formalization",
        })
        records.append(record)
    boundaries = [i for i, line in enumerate(lines) if OPEN.search(line) and not line.startswith("#")]
    for i, start in enumerate(boundaries, 1):
        record = source_record(book, "recent-research", path, start, start + 1, "研究边界")
        record.update({
            "id": label_id(book, "recent-research", "research-boundary", str(i)),
            "kind": "research-boundary", "number": str(i),
            "statement_with_conditions_md": lines[start],
            "paper_status": "research_boundary_or_open_question",
            "lean_status": "not_a_proof_claim",
        })
        records.append(record)
    return records


def index_book(slug):
    root = BOOKS / slug
    manifest = json.loads((root / "book.json").read_text(encoding="utf-8"))
    book = manifest["id"]
    solutions = solution_items(root, manifest)
    chapters = []
    records = []
    for chapter in manifest["chapters"]:
        file = root / chapter["file"]
        if not CHAPTER.match(file.name):
            continue
        records.extend(chapter_items(book, chapter["id"], file, solutions, chapters))
        chapters.append(chapter["id"])
    records.extend(frontier_items(book, root))

    lookup = {}
    for record in records:
        if record["kind"] not in ("exercise", "research-boundary", "external-result"):
            key = (record["kind"], record["number"])
            lookup.setdefault(key, []).append(record["id"])
    for record in records:
        for ref in record.get("dependency_references", []):
            ids = lookup.get((ref["kind"], ref["number"]), [])
            in_chapter = [ident for ident in ids if ident.startswith(f"{book}/{record['chapter_id']}/")]
            if len(in_chapter) == 1:
                ids = in_chapter
            if len(ids) == 1:
                ref["id"] = ids[0]
        record["manuscript_origin"] = "preexisting_book" if slug in PREEXISTING_BOOKS else "current_expansion"
    if slug == "formal-mathematics":
        reviewed_sources = {
            "TwoPow.lean": "43b21b09b96766ba26a8e77710a6f49986eb185500331fe395c2f6d542c8294a",
            "LogicBasics.lean": "a6f7b33a7cab66de3266419ff231340f6c14e89b74ff1c50deca587a05d8a0a4",
        }
        teaching_examples = {
            ("paper-proof-to-lean", "proposition", "1.1"): ("TwoPow.lean", "two_pow_ge_succ", "自然数倍增估计；纸笔正整数换元由教材说明", "54ef136969e977cb4e63a7a018ae480cb972cdd277fee5a0cb2475d0ae8bd1b9"),
            ("propositions-and-quantifiers", "proposition", "2.2"): ("LogicBasics.lean", "and_swap", "合取交换的蕴含", "1473188e0615b5a88d29ce381357c96f903e838286887800c008d8652ae527a6"),
            ("propositions-and-quantifiers", "proposition", "2.5"): ("LogicBasics.lean", "all_to_one", "全称自然数条件在零处的实例", "78c78e1e1c7518a86342af0b19029095000f88ae7509c85e6fc647045e695e41"),
            ("propositions-and-quantifiers", "proposition", "2.7"): ("LogicBasics.lean", "has_successor_witness", "先全称 n 再存在后继见证", "d0974d32cfbc47e6400d90e888d119bbb0844b000e28ebd882bb1cdb72353210"),
        }
        for record in records:
            key = (record["chapter_id"], record["kind"], record["number"])
            if key in teaching_examples:
                file, theorem, scope, statement_version = teaching_examples[key]
                source = root / "examples" / file
                statement_hash = hashlib.sha256(record["statement_with_conditions_md"].encode("utf-8")).hexdigest()
                if source.is_file() and sha256(source) == reviewed_sources[file] and statement_hash == statement_version and (root / "LEAN_REVIEW.md").is_file():
                    record["lean_status"] = "checked_teaching_example_recorded"
                    record["lean_example"] = {
                        "file": source.relative_to(BOOKS).as_posix(),
                        "source_sha256": sha256(source),
                        "theorem": theorem,
                        "scope": scope,
                        "review_file": f"{slug}/LEAN_REVIEW.md",
                        "reviewed_lean_version": "4.35.0",
                    }
    return records


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("books", nargs="+", help="Book directory names under books/")
    args = parser.parse_args()
    replaced = set(args.books)
    records = []
    if OUTPUT.exists():
        records = [row for line in OUTPUT.read_text(encoding="utf-8").splitlines()
                   if (row := json.loads(line))["book_id"] not in replaced]
    for slug in args.books:
        records.extend(index_book(slug))
    ids = [record["id"] for record in records]
    if len(ids) != len(set(ids)):
        duplicates = sorted({ident for ident in ids if ids.count(ident) > 1})
        raise ValueError(f"Duplicate mathematical statement IDs: {duplicates}")
    records.sort(key=lambda row: (row["book_id"], row["file"], row["line_start"]))
    temporary = OUTPUT.with_suffix(".tmp")
    with temporary.open("w", encoding="utf-8") as handle:
        for record in records:
            handle.write(json.dumps(record, ensure_ascii=False, separators=(",", ":")) + "\n")
    temporary.replace(OUTPUT)
    print(f"indexed={len(records)} unique_ids={len(ids)} book_roots={len({r['book_id'] for r in records})}")


if __name__ == "__main__":
    main()
