# Math Library

[简体中文](README.md)

**If AI can already reason about mathematics at least as well as most humans, and we have plenty of compute to spare, why not try something a little absurd? Organize all of human mathematics into textbooks, then gradually formalize it all.**

Start with familiar undergraduate calculus and linear algebra, follow the branches of modern mathematics, and keep an eye on research as it happens. Not just a pile of definitions and theorems: actual derivations, proofs, counterexamples, worked examples, and exercises. Then let Lean check as many of those mathematical statements as we can.

This is not a project we expect to call finished anytime soon. Mathematics keeps growing, and we keep writing.

Maintained by [glenzli](https://github.com/glenzli). Humans and AI collaborate on topic selection, derivation, writing, and review; the maintainer makes the final editorial decisions.

## Where to start

[Full catalog](books/CATALOG.en.md) · [Modern mathematics roadmap](books/MODERN_MATHEMATICS_MASTER_PLAN.md) · [MSC 2020 primary matrix](books/MSC2020_COVERAGE_MATRIX.md) · [secondary matrix](books/MSC2020_LEVEL2_COVERAGE.md)

| Interested in… | Start here |
| --- | --- |
| Analysis | [Mathematical Analysis](books/mathematical-analysis/README.md) → [Measure and Integration](books/measure-and-integration/README.md) → [Functional Analysis](books/functional-analysis/README.md) |
| Algebra and geometry | [Linear Algebra](books/linear-algebra/README.md) → [Abstract Algebra](books/abstract-algebra/README.md) → [Commutative Algebra and Algebraic Geometry](books/commutative-algebra-and-algebraic-geometry/README.md) |
| Topology | [Point-Set Topology](books/point-set-topology/README.md) → [Algebraic Topology and Homotopy Theory](books/algebraic-topology/README.md) |
| Probability | [Probability and Mathematical Statistics](books/probability-and-statistics/README.md) → [Stochastic Processes](books/stochastic-processes/README.md) → [Stochastic Calculus](books/stochastic-calculus/README.md) |
| Modern number theory | [Classical Number Theory](books/classical-number-theory/README.md) → [Introduction to the Langlands Program](books/langlands-program/README.md) |
| Checkable mathematics | [Formal Mathematics and Checkable Proofs](books/formal-mathematics/README.md) → [Lean project](formalization/README.md) |

Browse by subject or prerequisite. The books are Markdown, with a `book.json` for reading in Markdown Book. Most of the current textbooks are in Chinese, with English editions linked where available.

## How far have we got?

<!-- progress:begin -->
Data snapshot: [dda8443d](https://github.com/glenzli/math-library/commit/dda8443d2d74cd16c2ce4ac48b7e2fba075f2893) · 2027-01-02 (committed data, not live working files)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/progress/en-dark.svg">
  <img alt="535 books; 11,426 chapters; 4,965 Lean source files; 530/534 MSC secondary teaching entry points; 7,020 source fragments with complete recorded evidence; 829/11,426 chapters with evidence (7.3%); 148/11,426 chapters with all numbered objects matched (1.3%). Drafts 11,426/11,426; reviewed 771; English chapters 127." src="assets/progress/en-light.svg">
</picture>

- Drafts: 11,426/11,426 registered numbered source files exist; this is catalog coverage, not completion of all mathematics.
- Chinese review: 771/11,426 chapters have substantive review receipts (not a fresh audit or complete human review). Bilingual availability: 127/11,426 have an English chapter file, not a completed bilingual re-review.
- MSC: 63 primary classes inventoried; 530 secondary classes have at least one teaching entry point, not complete class coverage.
- Formalization: 7,221 source-index rows, 7,168 distinct path/hash fragments. Complete evidence: 6,587 library proofs and 433 exact Mathlib reuses. Partial/pending 101, corrections 5, and mixed status 42 are excluded.
- Chapters: 829/11,426 (7.3%) have at least one complete evidence fragment matching current source; 148/11,426 (1.3%) have all identifiable numbered objects and paired solutions matched, a conservative numbered-object metric, not a claim about every unnumbered statement.
- The textbook register contains 5,413 entries. It covers a different, still-growing inventory, not a denominator for total formalization.

### Progress by subject

| Subject (catalog link) | Books | Draft chapters | Chinese reviewed | Bilingual chapters | Lean evidence | Lean all numbered objects | Complete evidence fragments |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Guides, History, and Education](books/CATALOG.en.md#education) | 13 | 52 | 0 | 0 | 0 | 0 | 0 |
| [Logic and Formalization](books/CATALOG.en.md#logic) | 13 | 471 | 0 | 0 | 35 | 5 | 280 |
| [Discrete Mathematics](books/CATALOG.en.md#discrete-mathematics) | 12 | 1,032 | 0 | 0 | 48 | 12 | 340 |
| [Algebra and Representation Theory](books/CATALOG.en.md#algebra-and-representation) | 39 | 491 | 0 | 0 | 39 | 2 | 244 |
| [Modern Algebra and Geometry](books/CATALOG.en.md#modern-algebra-and-geometry) | 32 | 622 | 55 | 127 | 59 | 4 | 330 |
| [Number Theory and the Langlands Program](books/CATALOG.en.md#number-theory-and-langlands) | 12 | 196 | 0 | 0 | 43 | 22 | 350 |
| [Linear Algebra and Numerical Methods](books/CATALOG.en.md#linear-and-numerical-mathematics) | 22 | 938 | 120 | 0 | 95 | 9 | 881 |
| [Real Analysis, Complex Analysis, and Approximation](books/CATALOG.en.md#analysis-foundations) | 33 | 926 | 348 | 0 | 114 | 45 | 1,560 |
| [Harmonic Analysis, Functional Analysis, and Operators](books/CATALOG.en.md#analysis-and-operators) | 29 | 876 | 150 | 0 | 26 | 0 | 234 |
| [Equations and Evolution](books/CATALOG.en.md#equations-and-evolution) | 27 | 292 | 0 | 0 | 16 | 0 | 71 |
| [Geometry and Topology](books/CATALOG.en.md#geometry-and-topology) | 69 | 1,490 | 46 | 0 | 148 | 9 | 910 |
| [Probability, Statistics, and Information](books/CATALOG.en.md#probability-statistics-and-information) | 90 | 1,628 | 52 | 0 | 51 | 6 | 495 |
| [Mathematical Computing](books/CATALOG.en.md#mathematical-computing) | 9 | 162 | 0 | 0 | 22 | 8 | 249 |
| [Optimization and Decision Theory](books/CATALOG.en.md#optimization-and-decisions) | 28 | 691 | 0 | 0 | 62 | 14 | 536 |
| [Mathematical Physics](books/CATALOG.en.md#mathematical-physics) | 74 | 1,077 | 0 | 0 | 66 | 10 | 518 |
| [Applied Mathematical Modeling](books/CATALOG.en.md#applied-modeling) | 33 | 482 | 0 | 0 | 5 | 2 | 22 |

> Chapters are existing nonzero-numbered Markdown files registered in the canonical Chinese catalog's book.json manifests, including subvolumes but not duplicate translations. Complete evidence means a source-index entry marked proved/mathlib with declaration and standard-axiom metadata, and no competing incomplete status for the same path/SHA-256. Chapter coverage requires a matching current source-span SHA-256. All-numbered-object coverage requires a matching current whole-chapter hash and complete evidence for every identifiable non-open numbered object under the existing register grammar, with matched and source-bound exercise solutions. It excludes unnumbered prose and does not claim open questions are proved. The script neither re-audits mathematics nor runs Lean.
<!-- progress:end -->

## How we keep going

1. **Write textbooks.** Connect definitions, results, proofs, examples, and counterexamples through clear learning paths.
2. **Review and verify.** Check assumptions, derivations, dependencies and exercises. Distinguish proofs in the book from external results and open questions.
3. **Formalize.** Match mathematical objects in the text to Lean declarations. Reuse Mathlib when it fits exactly, and fill gaps with new proofs. Only source evidence that has passed the corresponding independent checks is recorded as complete.

[Writing standards](books/SKILL.md) · [Textbook object register](books/FORMALIZATION_REGISTER.jsonl) · [Formalization and source indexes](formalization/README.md#来源索引)

`make check` checks book structure, formula markup, local links and some writing rules; it is not a full mathematical audit. Refresh the progress dashboard with `python3 tools/update_readme_progress.py`, which only reads committed Git data and does not run Lean or Lake.

## License

The text is licensed under [Creative Commons Attribution-NonCommercial-NoDerivatives 4.0 International (CC BY-NC-ND 4.0)](LICENSE). Please cite **glenzli, *Book Title*, Math Library** and link to the repository or book. External sources and material with separate rights notices remain under their own terms.
