# 多项式环的错位系数与 Hochschild Ext 消失（练习23.4）

来源：[同调代数第23章练习23.4](../../../books/homological-algebra/23_polynomial_hochschild_cohomology_via_koszul.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，81–85行，`ch23-ex04`，区间 SHA256 `0006b1cea82101733a1a06142e75846bcadd97b5b1d75e07d8d05d1a90a0afde`，固定整章 SHA256 `022865a5d3e2bc40807cba79078dac472c5613b4f239811024c540b9a1dae887`。

配对 [练习23.4 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十三章)，804–813行，`ch23-ex04-answer`，区间 SHA256 `91a7c406d904612461044ad0b2feb52bd2800976a65ebb6bab08d6b714388804`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。变量差7–11行、Koszul微分14–22行及Phi交替张量27–36行分别为 `560fe93a7e88ad008d2a8aa238fd3ff6864fb371534726e9da363693fcfe2093`、`6eda96a62da185f1dcfa540570efeecc246e24d6f8076dcd54a382656110485e`、`a09188888369f98028ef33c5f0c8b0a7050e358005d19c91f02d0f431fcddb55`，在 HEAD、独立严格数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 与当前逐字一致。第12、23、57行其他审校差异不在此题的已证范围，实际 Ext 结论没有依赖它们。

[Lean 源码](OffDiagonalHochschildVanishing.lean) · [局部来源索引](OffDiagonalHochschildVanishing_SOURCE_INDEX.jsonl)

- 用标准 Mathlib 的 `tensorEquivSum` 与交换代数的 `AlgEquiv.toOpposite`，`envelopingOppEquiv` 实现真正 A⊗A^op 到四变量 S 的代数等价，`ell_from_opposite_tensor` 核证左右坐标差。`multiplication/character` 实现真实对角线 A 和指定错位评价的 M=k，通过 `Module.compHom` 构成 S 模，`offDiagonal_x/y` 证明 ℓ_u,ℓ_v 分别作用为 -1,0，`diagonal_ell` 证明对角线 A 的作用为零。
- `d1/d2` 为真正有序自由模的 S-线性微分，`d_squared` 核证平方零；`coord1/coord2` 实现真实 rank-one/rank-two Hom 项的加法等价；`first_matrix/second_matrix` 证明实际 Hom 复合的矩阵为 m↦(-m,0) 与 (a,b)↦-b。`delta0_injective/delta1_surjective/delta_exact` 核证坐标复形正合。`diagonal_hom_d0/d1` 证明真正 A 系数的两个 Hom 微分均为零。
- `ext_vanish` 在真实 Mathlib `Abelian.Ext (ModuleCat.of S A) (ModuleCat.of S M) q` 上证明所有次数（含零）消失。分离标量 -ℓ_u 在源作用为零、在目标作用为恒等；使用库 Ext 的实际双线性及零次复合，任意 Ext 元素等于零。此证明不需要先假设未形式化的通用 Koszul 比较。完成具体题答与真实 Ext 结论；未冒认一般 Koszul 正合性或普适 Hochschild/Ext 比较。
- 45 个真实 Lean 声明，标准公理和精确来源核验，仅本地冻结，无提交推送。
