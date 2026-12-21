PYTHON ?= python3

.PHONY: check
check:
	$(PYTHON) books/audit_oet_rigor.py --strict
	$(PYTHON) books/audit_textbook_narrative.py --all --strict
	$(PYTHON) books/category-theory/validate.py
	git diff --check
