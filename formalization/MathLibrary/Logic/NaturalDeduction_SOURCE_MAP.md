# 命题自然演绎形式化来源

- [稳定锚文稿](../../source-anchors/book-natural-deduction/01-natural-deduction.md) 与 [独立来源索引](../../source-anchors/book-natural-deduction/natural-deduction.jsonl)。
- 模块 `MathLibrary.Logic.NaturalDeduction`：覆盖《逻辑与集合论》第六章定理 6.6 的两项断言（逐树语义可靠性与推导导致语义后承）。
- 命题语法、布尔赋值、带开放标签集的推导树与合法解除记号按原文定义 6.1/6.2 和规则 6.3 实现。对子树标签的完整记录也保留已解除但仍出现于原树的叶；对同一标签的多叶、未使用标签的解除、析取消去的两条分支分别处理。允许使用的公式集合不要求每项实际出现。推导和它的真值是不同类型。
- 内部归纳证明实际上对开放集正确但未验证全局解除命名卫生的较宽类树成立；公开声明对满足 `Tree.Legal` 的原文合法树作精确特化。没有以待证真值作为合法性条件。没有重复引入 Mathlib 的普通命题等价证明：此次对象是显式有限推导树自身的语义可靠性。
- 来源固定教材修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，章文件 SHA-256 与 2026-12-27 已完成独立核验时的同章记录一致。第 6.8 命题及习题不计本轮覆盖。
- 最小可重现检查（在 formalization 目录）：`lake build MathLibrary.Logic.NaturalDeduction`；`python3 verify_sources.py --index source-anchors/book-natural-deduction/natural-deduction.jsonl`。协调者负责共享入口的后续集成；本批不修改 `MathLibrary.lean` 或共享来源索引。
