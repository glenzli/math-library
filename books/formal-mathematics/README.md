# 形式化数学与可检查证明

从人人能手算的定理追踪命题、证明和检查器之间的关系，逐步学习逻辑、类型和 Lean。

当前版本为扩写中的阶段稿。

## 正文

1. [从纸笔证明到 Lean 核检查](01_paper_proof_to_lean.md)
2. [命题、量词与证明构造](02_propositions_and_quantifiers.md)
3. [集合谓词与外延等式](03_sets_predicates_and_equality.md)
4. [归纳对象与结构归纳](04_inductive_types_and_structural_induction.md)
5. [依赖类型与带指标的命题](05_dependent_types_and_indexed_statements.md)
6. [等号、替换与依赖类型中的传输](06_equality_substitution_and_transport.md)
7. [合取的证明项与消去规则](07_proof_objects_and_conjunction_elimination.md)
8. [析取的构造与分情况证明](08_logical_disjunction_and_elimination.md)
9. [存在消去：临时见证与可计算数据](09_existential_elimination_and_witness_data.md)
10. [可以判定、可以分情况，不是一回事](10_decidability_classical_logic_and_kripke_examples.md)

- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)

[形式化校核记录](LEAN_REVIEW.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

以《数学分析》《抽象代数》的已有定理为练习材料，随章节扩展到类型论与大型证明工程。

第九、十章区分存在量词与见证数据，比较构造推理、有限 Kripke 模型和经典原理。后续可继续研究数学库与证明重构，再进入大型形式化项目的可检查接口和语义审计。
