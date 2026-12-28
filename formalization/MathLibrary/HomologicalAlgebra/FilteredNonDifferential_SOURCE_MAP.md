# 严格降过滤不保证微分平方为零的真实反例（练习36.5）

来源：《同调代数》第36章 [练习36.5](../../../books/homological-algebra/36_finite_filtered_homological_perturbation_lemma.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，105–109行，`ch36-ex05`，区间 SHA256 `d02514a48d2e7b91b46d38a6fb2780e430020c4631e8e744505397b168e05500`，整章 SHA256 `07721924400bdf95699fb1c54e26a702b121a17afd72a33b9267ab92560e4b30`。

配对 [练习36.5 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十六章)，同固定修订，1308–1312行，`ch36-ex05-answer`，区间 SHA256 `39df515c2b733845d3972477a2d9f9e040bb9b48970777d6ec7e74f0d472c36a`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。本题与答案自足，所引用的实际公式 (36.1)、(36.2)、(36.3) 块也分别在固定8–11（SHA `2e54279aacab651758fd6108889fa00a5d526f5de69b25e22f83fc1295b1621e`）、18–24（SHA `010fcebb341580c8d3ab3e0bf73a215835677e558e8280a537c71d2a9e682dd5`）、26–33（SHA `735f4f58a583affdbc4a7139eb7326647dcd3e42866d9b1c833542e0f39cac41`）行。以上五块在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）及当前逐字一致。

[Lean 源码](FilteredNonDifferential.lean) · [局部来源索引](FilteredNonDifferential_SOURCE_INDEX.jsonl)

- 选有理数为例，`V=ℚ³`、`w0,w1,w2` 是真实三个标准基向量，`delta` 是真正 Mathlib 线性自同态 (x₀,x₁,x₂)↦(x₁,x₂,0)，直接验证 δw₂=w₁、δw₁=w₀、δw₀=0。`delta_sq_w2` 和 `w0_nonzero` 证明实际 δ²w₂=w₀≠0，故 `delta_sq_ne_zero` 是真实自同态平方非零。
- `F` 是重新编号的真实子模过滤 F₋₁,F₀,F₁,F₂ 对应 Lean 的 F 0,F 1,F 2,F 3。底零，第一层是尾两坐标投影的核，第二层是末坐标投影的核，第三层全空间。`F_one_mem/F_two_mem` 明确核证各层恰为题设基向量张成的子空间（相应高坐标为零），`F_monotone` 给出真实单调过滤，`w0_layer/w1_layer/w2_layer` 核验三个指定层次以及不属于前一层。`delta_lowers` 对真实全部过滤层逐一核证严格下降，`delta_cube_zero` 由此前有限过滤幂零定理得真实三次方零，同时二次方仍非零。
- `actual_correction` 复用前一独立具体练习36.2的真实 `correction` 定义；当 h=0，实际有限和就是 A=δ，`candidateDK` 用题面的 d_K=0、p=i=1 真实线性自同态运算定义，`candidateDK_eq_delta` 和 `candidateDK_sq_ne_zero` 核证公式所得恰为 δ 且其平方非零，而不是假设候选微分满足平方零。
- `C` 是真正 Mathlib ChainComplex，次数0、1、2为一维 ℚ、其余为零对象，旧微分全部零。`oldEquiv` 为实际同伦等价的恒等构造，`old_hom_id`、`old_inv_id`、`old_homotopy_zero` 核证 i=p=1、h=0。`gradeIncl` 是各真实链群的包含到 V，真实生成元对应 w₀,w₁,w₂；`candidateD_graded` 核证由真实候选总自同态得到的次数−1的实际有类型候选链边界映射在各次与这些包含严格可交换，`candidateD_bottom` 核证最低次 δ 为零。`candidateD_composite_nonzero` 在真正 Mathlib ModuleCat 中证明 2→1→0 的候选边界复合不为零，`failed_chain_condition` 直接说明这些真实有类型映射不能构成链复形的微分。由 `counterexample` 汇总严格下降、三次幂零但二次幂不为零、候选公式及实际链条件失败。

完整核证本题和配对答案，体现不能删除 (d+δ)²=0。依赖本地已冻结具体练习36.2模块 `FiniteFilteredPerturbation.lean` (WorkResult tree `bab5b75db2af6c643a853546dcfb9858713db791`, SHA256 `703c1b3b44454a56d7bcb28a4dad99b48b026dd9de73083f01dcdef6c544b1e5`），后续独立验收须先核验编译该前置。没有处理第36.1一般定理及36.3未固定例子上下文或其他受限范围。仅本地验证，不提交推送，不改旧文件。
