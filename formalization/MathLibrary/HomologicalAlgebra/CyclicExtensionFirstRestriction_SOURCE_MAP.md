# 循环群不分裂与分裂扩张上的真正 H¹ 限制（练习31.3）

来源：《同调代数》第31章 [练习31.3](../../../books/homological-algebra/31_group_extension_spectral_sequence_and_five_term_transgression.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，70–74行，`ch31-ex03`，区间 SHA256 `2646924b530d7fad6d8feb3157cb413f85ef2b326289a9c7f1523ad04b594fef`，整章 SHA256 `a642e30872f6b0a4537f5695040b02c022ee95f2f3b5cf7b7233410b77e503b4`。

配对 [练习31.3 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十一章)，1097–1101行，`ch31-ex03-answer`，区间 SHA256 `938f862be89ba59afb9c8ad021010ac7db71af8cf32d1a1430a832e720cd0507`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文两个扩张和维数的上下文36–46行区间 SHA256 `136e176a53cdab5036123030bad0f1dfbefb57aaddb3ee16c16527330ac27bbf`。三个精确区间在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）及当前逐字一致。

[Lean 源码](CyclicExtensionFirstRestriction.lean) · [局部来源索引](CyclicExtensionFirstRestriction_SOURCE_INDEX.jsonl)

- 真实 E=Multiplicative(ZMod(p³))，t 是其加法代表1，N 是由 t^p 生成的真子群。`order_t/card_N/nGenerator_generates/kernelCyclicIso` 核验 N 阶 p²、具体生成元、真 C_p² 群同构。`reduction` 是真实 mod p 环同态的乘法标签，`reduction_surj/subgroup_le_ker/card_ker/kernel_eq/quotientCyclicIso` 验证满射、真核等于 N、真实 C_p 商群同构。另一侧以真实 N×Q 及包含、第一坐标、第二坐标投影给分裂模型，验证第二坐标满射和核等于第一坐标包含像。
- `pullH1` 使用 Mathlib 真正 groupCohomology.map，`pull_cocycle` 是真一余循环预复合。`cyclic_restriction_cocycle_zero` 通过真实平凡表示余循环的同态识别将 t^p 的值化为 p 倍而为零，再对生成子群任意元素证明零。`nonsplit_restriction_zero` 通过真实 H1π 给出实际限制零映射。`split_restriction_right_inverse` 通过实际投影诱导的 H¹ 映射延拓任意实际类，给精确右逆；`split_restriction_surj` 得真实满射。
- `cyclicH1Coordinate/cyclicH2Coordinate` 直接复用 Mathlib 真实周期循环群上同调同构，并由 `trivial_difference_zero/trivial_norm_zero` 核验两真实微分为零；`H1NCoord/H2QCoord` 得实际 Fp 线性同构到 Fp，`H1N_finrank/H2Q_finrank` 给各维数1。
- `nonsplit_exact_next_bijective/split_exact_next_zero` 对任何实际下一线性箭头，只要它与上面实际限制满足明确的像=核正合条件，即分别为双射、零。这是配答最后五项列推论的精确条件形式；未构建一般 LHS 谱序列或识别其 d₂。这两个条件证明不假设限制结论、维数或目标本身。

完整核验原题直接限制计算及配答的明确正合条件推论。未触旧受限/不一致范围。仅本地冻结，06:00以后不提交不推送。
