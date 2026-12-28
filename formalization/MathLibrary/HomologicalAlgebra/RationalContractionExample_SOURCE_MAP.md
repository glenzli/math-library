# 有理数二项链复形的真实收缩与全部边条件（练习36.1）

来源：《同调代数》第36章 [练习36.1](../../../books/homological-algebra/36_finite_filtered_homological_perturbation_lemma.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，81–85行，`ch36-ex01`，区间 SHA256 `ee24c1789495057766d56e8a0b9305b0d7218ffe5b2f5ace962deced834fb05e`，整章 SHA256 `07721924400bdf95699fb1c54e26a702b121a17afd72a33b9267ab92560e4b30`。所引用式 (36.1) 本身的固定8–11行区间 SHA256 `2e54279aacab651758fd6108889fa00a5d526f5de69b25e22f83fc1295b1621e`。

配对 [练习36.1 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十六章)，同固定修订，1279–1283行，`ch36-ex01-answer`，区间 SHA256 `24913c4aab23b49e4500b441b5253fd421be298810bc585d6243b5edb510edf9`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。上述题目、式 (36.1) 和配对解答三个精确块在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）与当前工作树逐字一致。因此本题具体有理数复形及全部边条件可以独立处理；一般定理36.1及36.3具体两阶补偿例子周边的审核前置文本不同，未处理其未固定范围。

[Lean 源码](RationalContractionExample.lean) · [局部来源索引](RationalContractionExample_SOURCE_INDEX.jsonl)

- `differential` 是真正 ℚ²→ℚ 的线性映射 (x,y)↦2x；`differential_basis_u`、`differential_basis_w` 核证 du=2v,dw=0。`C`、`K` 是真正 Mathlib ChainComplex：C 的零次是 ℚv、一次是 ℚu⊕ℚw，K 仅一次保留 ℚw，其他次数实际为零对象；`cSq,kSq` 逐次验证真实微分复合为零。
- `includeW` 是 y↦(0,y)，`projectW` 是 (x,y)↦y；在真实基上的像由 `includeW_basis`, `projectW_basis_w`, `projectW_basis_u` 核验。`incl`, `proj` 是真实链映射并实际检查所有交换微分方程，`proj_degree_zero` 核证 p 杀掉 v。`retraction` 逐次证明实际链映射复合 p i 为小复形恒等。
- `liftU` 是 v↦(v/2,0)，`liftU_basis` 核证指定 h(v)=u/2。`contraction` 是实际 Mathlib `Homotopy`，其同伦等式逐次核证真链映射等式：恒等 = d h + h d + i p。零次核证 d(u/2)=v；一次核证 h d(x,y)+i p(x,y)=(x,0)+(0,y)=(x,y)；高次因零对象消失。`contraction_degree_zero`、`contraction_degree_one` 确证 h 的唯一非零分量确为指定 h。
- `h_i_zero`、`p_h_zero`、`h_h_zero` 在每个实际次数（或次数组合）核验 hi=0, ph=0, h²=0。`all_conditions` 汇总五项真实链类别中的式 (36.1)，未将任何一项作为待证结论的假设；`actualEquiv` 构造真正 Mathlib `HomotopyEquiv C K`，由上述恒等和同伦证明，不只是抽象同调群相等。

完整核证具体练习36.1及配对答案。未声称证明正文一般扰动定理36.1，未处理第36.3次扰动例子的未固定上下文，也未触及此前35.4及其他受限范围。所有证明仅依赖 Mathlib，不修改旧文件及共享入口；06:00 后仅本地验证冻结，不提交推送。
