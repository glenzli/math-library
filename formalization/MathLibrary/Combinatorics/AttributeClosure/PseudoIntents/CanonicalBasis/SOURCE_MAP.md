# 伪内涵和规范蕴含基

本模块对应《序集与格》第四十一章第 7–13、19–30 行。索引以发布修订 `32a22174cab00dc9d23eec24a82458d6df21a84c` 的整章与区段 SHA-256 固定原文。该快照的原生 Math Workspace 锚点数为零。[教材第四十一章](../../../../../../books/ordered-sets-and-lattices/41_pseudo_intents_and_minimum_implication_bases.md)

| 教材区段 | Lean 对应 |
| --- | --- |
| 第 7–13 行，伪内涵 | `IsPseudoIntent` 沿真子集递归，每次调用都严格减小基数。`isPseudoIntent_iff` 展开教材判据，`eq_of_pseudoIntent_recurrence` 证明它唯一确定谓词。`empty_pseudoIntent_iff` 核对空集情形。 |
| 第 19–30 行，规范蕴含基 | `canonicalBasis` 为每个伪内涵 $P$ 建立真实规则 $P\Rightarrow c(P)$。`canonical_models_iff_closed` 核对其模型恰是固定点。`canonical_saturation` 将既有前向饱和结果与原闭包逐输入对齐。`erase_rule_new_model` 证明删去任一条时，它的前提本身成为新模型。`conclusion_diff_iff` 核对已在前提中的属性可以从结论中省去。 |

独立枚举核对了至多三个属性的 71 个闭集族及 117 次单规则删除。[前向闭包](../../Forward/Saturation.lean)
