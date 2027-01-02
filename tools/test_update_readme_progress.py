"""Focused tests for the metadata-only chapter coverage predicate."""
import hashlib
import unittest
from collections import defaultdict

from update_readme_progress import chapter_coverage, numbered_objects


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


if __name__ == "__main__":
    unittest.main()
