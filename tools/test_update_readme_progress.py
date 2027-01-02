"""Focused tests for shared editorial dashboard counts."""
import unittest
from collections import defaultdict
from update_readme_progress import editorial_review_coverage, progress_json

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

if __name__=="__main__":
    unittest.main()
