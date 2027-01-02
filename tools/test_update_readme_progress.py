"""Focused tests for the metadata-only chapter coverage predicate."""
import hashlib
import unittest
from collections import defaultdict

from update_readme_progress import chapter_coverage, numbered_objects, editorial_review_coverage, progress_json


def location(path, raw, start, end, title, **extra):
    span = b"".join(raw.splitlines(keepends=True)[start - 1:end])
    return dict(path=path, file_sha256=hashlib.sha256(raw).hexdigest(),
                start_line=start, end_line=end, sha256=hashlib.sha256(span).hexdigest(),
                title=title, **extra)


class Fixture:
    def __init__(self, paths):
        self.paths = paths

    def read(self, path):
        return self.paths[path]


class ChapterCoverageTests(unittest.TestCase):
    def test_grammar_excludes_code_and_open_questions(self):
        raw = ("**定义 1.1。** A\n**证明。** P\n"
               "```text\n**定理 1.2。** Not a claim\n```\n"
               "## Next\n**开放问题 1.3。** Q\n"
               '<div data-mb-exercise="ex">\nE\n</div>\n').encode()
        self.assertEqual(numbered_objects(raw),
                         [(1, 1, "definition", "1.1"), (8, 10, "exercise", "ex")])

    def test_partial_coverage_and_paired_exercise(self):
        path, answer = "books/demo/01_chapter.md", "books/demo/SOLUTIONS.md"
        raw = ('**命题 1.1。** P\n**证明。** Q\n'
               '<div data-mb-exercise="ex">\nE\n</div>\n').encode()
        solution = b'<div data-mb-solution="ans" data-mb-for="ex">\nAnswer\n</div>\n'
        proof = dict(kind="prop", source=location(path, raw, 1, 1, "命题 1.1"), status="proved")
        exercise = dict(kind="exercise", status="proved",
                        source=location(path, raw, 3, 5, "E", id="ex"))
        snap = Fixture({path: raw, answer: solution})
        states = defaultdict(set)
        for record in (proof, exercise):
            states[path, record["source"]["sha256"]].add("proved")
        chapters = {"demo": {path}}
        self.assertEqual(chapter_coverage(snap, chapters, {path: [proof, exercise]}, states),
                         ({"demo": 1}, {}))
        exercise["solution"] = location(answer, solution, 1, 3, "Answer",
                                         **{"for": "ex", "status": "conclusions_matched"})
        self.assertEqual(chapter_coverage(snap, chapters, {path: [proof, exercise]}, states),
                         ({"demo": 1}, {"demo": 1}))
        states[path, proof["source"]["sha256"]].add("partial")
        self.assertEqual(chapter_coverage(snap, chapters, {path: [proof, exercise]}, states),
                         ({"demo": 1}, {}))

    def test_changed_chapter_cannot_be_counted_fully_matched(self):
        path = "books/demo/01_chapter.md"
        raw = "**定理 1.1。** T\n**证明。** P\n".encode()
        complete = dict(kind="theorem", status="proved",
                        source=location(path, raw, 1, 1, "定理 1.1"))
        states = {(path, complete["source"]["sha256"]): {"proved"}}
        snap = Fixture({path: raw + b"Changed context\n"})
        self.assertEqual(chapter_coverage(snap, {"demo": {path}}, {path: [complete]}, states),
                         ({"demo": 1}, {}))


class Ledger:
    paths = {"books/TEXTBOOK_EDITORIAL_REVIEW.jsonl"}
    def __init__(self, rows):
        self.records = rows
    def rows(self, _):
        return iter(self.records)

def row(scope, chapters, book="sample"):
    return {"schema": "math-library.textbook-editorial-review/1", "book": book,
            "scope": scope, "chapters": chapters,
            "math_review": {"kind": "manual_text_and_selected_calculations"}}

class ProgressTests(unittest.TestCase):
    def test_review_unique_scope_and_no_ambiguous_or_removed_chapters(self):
        nums = defaultdict(lambda: defaultdict(set))
        nums["sample"][1] = {"books/sample/01_a.md"}
        nums["sample"][2] = {"books/sample/02_a.md"}
        nums["sample"][3] = {"books/sample/03_a.md", "books/sample/03_b.md"}
        ledger = Ledger([row(None,[1,2]),row("chapter_prose_and_answers",[1,4]),
                         row("chapter_title_and_directory_editorial",[2,3]),
                         row("pedagogical_visualization",[2,3])])
        self.assertEqual(editorial_review_coverage(ledger,{"sample":"test"},nums),
                         {"test":{"books/sample/01_a.md","books/sample/02_a.md"}})
    def test_malformed_range_rejected(self):
        with self.assertRaises(ValueError):
            editorial_review_coverage(Ledger([row(None,[2,1])]),{"sample":"test"}, {})
    def test_single_snapshot_and_group_totals(self):
        d={"zh":{"a":"A","b":"B"},"books":{"a":2,"b":1},"planned":{"a":10,"b":4},
           "chapters":{"a":9,"b":4},"reviewed":{"a":2},"bilingual":{"b":3},
           "chapter_touched":{"a":3},"chapter_full":{"a":1},"revision":"f"*40,
           "date":"2027-01-02","covered":5,"codes":6}
        p=progress_json(d)
        self.assertEqual([p[k] for k in ("plannedChapters","draftChapters","reviewedChapters","bilingualChapters","leanEvidenceChapters","leanMatchedChapters")],[14,13,2,3,3,1])
        self.assertEqual(p["groups"]["a"]["bilingualChapters"],0)
        self.assertEqual(p["sourceRevision"],"f"*40)


if __name__ == "__main__":
    unittest.main()
