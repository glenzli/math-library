# 奇素数阶旋转的二面体群一次上同调及商群作用（练习31.5）

来源：《同调代数》第31章 [练习31.5](../../../books/homological-algebra/31_group_extension_spectral_sequence_and_five_term_transgression.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，82–86行，`ch31-ex05`，区间 SHA256 `57f501f3ab03e935886fe8de68d8e9b3ae4956aad25d885a938de547836d5fdb`，整章 SHA256 `a642e30872f6b0a4537f5695040b02c022ee95f2f3b5cf7b7233410b77e503b4`。

配对 [练习31.5 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十一章)，1117–1121行，`ch31-ex05-answer`，区间 SHA256 `1076f08a70601ff1834c757bfba6d03fe3876a573d3ee90aaaa1ed023969f4ed`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。两个精确区间在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）与当前逐字一致。

[Lean 源码](DihedralOddFirstCohomology.lean) · [局部来源索引](DihedralOddFirstCohomology_SOURCE_INDEX.jsonl)

- 模型为 Mathlib 的真实二面体群 E，构造真循环旋转群 N 的单射 `rotation`、真 C₂ 群的满射 `parity`、实际核等于旋转群像 `rotation_range_eq_ker` 和真群商同构 `quotientIso`。`conjugate_rotation` 核证真实反射共轭在 N 上恰为求逆。
- `reflection_cocycle_zero` 用实际平凡表示余循环乘法和反射平方为1，及 p 奇使2非零，证明任意真实一余循环在所有反射处零。旋转为两反射乘积，`rotation_cocycle_zero` 故也零；`cocycle_zero/H1_eq_zero/H1_isZero` 由实际 Mathlib H1π 证明整个真实 H¹(E,Fp) 为零对象。
- `inversionH1` 是实际 groupCohomology.map 并非人为定义负恒等，`inversionH1_neg` 从真实余循环求逆公式核证它等于负恒等。`quotientAction` 是真实 C₂ 线性表示，且 `quotient_action_matches` 核证反射作用与真实上同调映射一致；`quotient_fixed_submodule_bot` 得实际不变量子模为零。
- `quotient_positive_zero` 复用前置有限群阶乘法双射推出实际上同调消失的定理：2 在 Fp 非零，故任意实际 C₂ 表示的所有正次数真实群上同调为零。这给出配答中 E₂ 正下标列消失的数学内容（以教材 LHS 的 E₂ 定义为背景）。`invariant_arrow_zero` 证明任意从该真实不变量子模出发的线性箭头均为零，因而不存在非零传递造成消失；真正的消失已在不变量中发生。

前置模块已在固定 HEAD 中，当前逐字一致：`FiniteGroupCohomologyDetection.lean` SHA256 `98ba8c6920d2d775120099c89015fdd3796685da53c0b1c4ee292259c56fd625`；其传递依赖 `GroupCohomologyTransfer.lean` SHA256 `f714782007ce69a689627574171cd39f8abec17da1dddbada0fcb30e74b2231b`。

配答实际数学结论全部核证；未声称一般 LHS 谱序列、其 d₂ 构造/识别或一般收敛已形式化。未触旧受限/不一致范围。只本地冻结，06:00以后不提交不推送。
