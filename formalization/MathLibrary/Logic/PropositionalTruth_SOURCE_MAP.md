# 命题公式的有限真值表、对偶和逐行推导：形式化来源

- [稳定锚文稿](../../source-anchors/book-propositional-truth/01-propositional-truth.md) 与 [独立来源索引](../../source-anchors/book-propositional-truth/propositional-truth.jsonl)。
- `MathLibrary.Logic.PropositionalTruth` 完整覆盖《逻辑与集合论》第三章命题 3.3、3.12 和 3.15，合计三个源对象、四个锚定声明。
- `finite_truth_table`：原文全部七种语法和布尔连接词；有限支集成立求值一致、行域的精确计数、任意行的延伸、每一全赋值由相应行覆盖、空集一行。行以有限函数域索引，而非预设具体枚举次序。
- `duality` 和 `duality_equiv`：准确限制无蕴涵公式；对偶交换合取、析取与真、假常元，保留字母和否定。完整证明求值式、重言式与不可满足式的双向互换以及等价在对偶下的保持与反映。
- `lineproof_sound`：原文仅有许可公式或由此前公式按肯定前件规则推导的有限非空列表，逐前缀归纳得到全部行在满足许可公式的赋值下为真，末行因此为语义后承。这并非自然演绎树规则，也不声明完整性。Mathlib 的既有布尔、有限类型与列表工具用于证明，不重造其已有的结果；未发现对应本章完整语法、有限支集、对偶和逐行系统的现成对象。
- 来源固定教材修订 `9f0c9e56408130fd65943089b0c48ad719e2cf41`，章节 SHA-256 与此前独立核验时的同章记录一致。其他命题及习题不计本轮覆盖。
- 最小可重现检查（在 formalization 目录）：`lake build MathLibrary.Logic.PropositionalTruth`；`python3 verify_sources.py --index source-anchors/book-propositional-truth/propositional-truth.jsonl`。此批不修改共享入口或共享索引。
