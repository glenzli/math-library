# 有限过滤扰动的真实幂零和有限逆（练习36.2）

来源：《同调代数》第36章 [练习36.2](../../../books/homological-algebra/36_finite_filtered_homological_perturbation_lemma.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，87–91行，`ch36-ex02`，区间 SHA256 `52886e557ec0cfe4beea3c6f85c292338eb29192ba29574d9e3e2127da0acc97`，整章 SHA256 `07721924400bdf95699fb1c54e26a702b121a17afd72a33b9267ab92560e4b30`。

配对 [练习36.2 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十六章)，同固定修订，1285–1294行，`ch36-ex02-answer`，区间 SHA256 `293b955af636656455cb7131fd052824e7d2dc42502cbbf07250895f27bb0f91`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。两个唯一 ID 块在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）及当前工作树逐字一致。

[Lean 源码](FiniteFilteredPerturbation.lean) · [局部来源索引](FiniteFilteredPerturbation_SOURCE_INDEX.jsonl)

- `Preserves` 与 `Lowers` 使用真实 Mathlib 线性自同态和真实 `Submodule` 的逐元素包含关系；将教材的 F₋₁,F₀,…,F_N 依次重编号为 Lean 的 F 0,F 1,…,F(N+1)，底层等于零子模、顶层等于全空间。`lowers_preserves`（需过滤单调）、`preserves_mul` 等核证保过滤与严格降过滤在真实复合、取负、幂下的性质。
- `lowers_pow_apply` 逐次归纳证明降低算子的第 k 幂实际把 F(j+k) 中任意向量送到 F j，`lowers_nilpotent` 由顶层全、底层零证明真实自同态的 N+1 次幂为零。`perturbation_nilpotent` 直接对 δh 和 hδ 应用该结论，因为 h 保过滤、δ 严格降过滤；不把幂零当作过滤结论的额外前提。
- `series` 是实际非交换自同态环中 N+1 项交替几何和。`series_left_inverse`、`series_right_inverse` 直接复用 Mathlib 非交换几何级数恒等式与上述幂零性，核证它为 1+f 的真双侧逆；`seriesUnit` 构造该环中真正的单位，`seriesUnit_value/inverse` 核证其精确值和逆。没有使用解析收敛或交换性。
- `power_intertwine` 从结合律核证 (−δh)^j δ=δ(−hδ)^j，`correction_right` 确证左右等价；`correction_left_expansion` 与 `correction_right_expansion` 逐项使用 `neg_pow` 和幂交换穿越 δ，得到题解明确的两个交替和（带 (−1)^j）；`correction_inverse_forms` 将两式与真实单位之逆直接相等，`correction_left_identity/right_identity` 核证左右消去式。
- `correction_lowers` 证明每个真实线性项先下降再保过滤，真实子模封闭于有限和，故 A 严格降过滤。`last_summand_zero`、`last_summand_zero_right` 核证第 N 项（幂次 N 加一个 δ）也确实为零，`correction_short_expansion` 给出省去末项的合法截断，连 N=0 也成立。
- `finite_filtered_correction` 汇总完整练习要求：两真实自同态幂零、两相关环单位、两精确有限展开及严格降过滤。适用于任意环上线性模，特别是教材链复形忘记分次后的底层模；这里的结论不依赖分次符号。没有声称已证明第36.1定理的新微分、链映射或同伦缩减公式，也没有证明分次条件本身。只本地验证，不提交推送，未触碰旧模块或其他受限范围。
