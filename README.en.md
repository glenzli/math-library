# Math Library

[简体中文](README.md)

Math Library is a collection of mathematics textbooks, from undergraduate foundations to graduate theory and modern research topics. Books follow their prerequisites and develop each subject through definitions, proofs, worked examples, and exercises with solutions. Results used from elsewhere are cited and their scope is stated.

Maintained by [glenzli](https://github.com/glenzli), who selects the topics, makes editorial decisions, and is responsible for final revisions. AI assists with research, derivations, drafting, and review.

## Where to start

**[Full catalog · 16 subject groups](books/CATALOG.en.md)**. Each book has its own contents page. An English edition is linked where one exists.

- **Analysis:** [Mathematical Analysis](books/mathematical-analysis/README.md) → [Measure and Integration](books/measure-and-integration/README.md) → [Functional Analysis](books/functional-analysis/README.md).
- **Algebra and geometry:** [Linear Algebra](books/linear-algebra/README.md) → [Abstract Algebra](books/abstract-algebra/README.md) → [Commutative Algebra and Algebraic Geometry](books/commutative-algebra-and-algebraic-geometry/README.md).
- **Topology:** [Point-Set Topology](books/point-set-topology/README.md) → [Algebraic Topology and Homotopy Theory](books/algebraic-topology/README.md).
- **Probability:** [Probability and Mathematical Statistics](books/probability-and-statistics/README.md) → [Stochastic Processes](books/stochastic-processes/README.md) → [Stochastic Calculus](books/stochastic-calculus/README.md).
- **Specialized paths:** [Introduction to the Langlands Program](books/langlands-program/README.md) starts from concrete number theory; [Formal Mathematics and Checkable Proofs](books/formal-mathematics/README.md) leads from paper proofs to Lean.

Read the Markdown directly or open a book's `book.json` in Markdown Book. The MSC 2020 [primary](books/MSC2020_COVERAGE_MATRIX.md) and [secondary](books/MSC2020_LEVEL2_COVERAGE.md) coverage matrices help identify gaps; they do not determine reading order or indicate completion. The [modern mathematics master plan](books/MODERN_MATHEMATICS_MASTER_PLAN.md) describes the subject roadmap and two-stage development.

## Writing and verification

- **Mathematical text:** The [writing standards](books/SKILL.md) require precise assumptions and conclusions, and distinguish proofs given in the book, results taken from outside sources, and open problems.
- **Repository checks:** `make check` uses Python 3 and Git to check Markdown, formula markup, local links, and selected book structure. A passing check is not a proof-by-proof mathematical review.
- **Lean formalization:** Writing and review come first, followed by formalization in batches. Only statements matched to the text and checked in Lean count as formalized; the [formalization register](books/FORMALIZATION_REGISTER.jsonl) inventories textbook objects, while [module-level source indexes and verification notes](formalization/README.md#来源索引) record checked evidence.

## License

The text is licensed under [Creative Commons Attribution-NonCommercial-NoDerivatives 4.0 International (CC BY-NC-ND 4.0)](LICENSE). Please cite **glenzli, *Book Title*, Math Library** and link to the repository or book. External sources and material with separate rights notices remain under their own terms.
