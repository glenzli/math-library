# 多项式环的 Koszul 与 bar 二次生成元（练习23.1）

来源：[同调代数第23章练习23.1](../../../books/homological-algebra/23_polynomial_hochschild_cohomology_via_koszul.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，63–67行，`ch23-ex01`，区间 SHA256 `1c3f82fde88350a0fd0e0ff57be094e527c4cc12e1cb465f8c81221a8852a962`，固定整章 SHA256 `022865a5d3e2bc40807cba79078dac472c5613b4f239811024c540b9a1dae887`。

配对 [练习23.1 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十三章)，768–782行，`ch23-ex01-answer`，区间 SHA256 `25192079c9ff1e4a142143ddba0141390e12b5680607ec9d4b025104ddea9782`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。变量差7–11行、Koszul微分14–22行、Phi交替张量27–36行分别为 `560fe93a7e88ad008d2a8aa238fd3ff6864fb371534726e9da363693fcfe2093`、`6eda96a62da185f1dcfa540570efeecc246e24d6f8076dcd54a382656110485e`、`a09188888369f98028ef33c5f0c8b0a7050e358005d19c91f02d0f431fcddb55`；这些精确区间在 HEAD、独立严格数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 与当前逐字一致。章内12、23、57行审校差异不属于本题，未采用其中的正合性/一般比较论证。

[Lean 源码](PolynomialKoszulBarDegreeTwo.lean) · [局部来源索引](PolynomialKoszulBarDegreeTwo_SOURCE_INDEX.jsonl)

- 复用 [RawBarLowContraction](RawBarLowContraction.lean) 的真实 d2（三面交替和），冻结树 `1358f40e84c52536cce33308a6293fb3c88cd26e`，Lean SHA256 `3060d42548b61ded25f98338b1a7f188a19baa68cc408eabd43869c286be967a`；以及 [FreeAlgebraBimoduleProjectivity](FreeAlgebraBimoduleProjectivity.lean) 的真实包络代数作用，冻结树 `789318016f1c114a1419029a8ad925926ad543d7`，Lean SHA256 `0a904d10837adcd3d0291f9098a0d317193cdcfbf52b72051abaa2f532abdcf7`，均与当前逐字一致。
- `phi2` 是交替四张量，`boundary2` 是 Koszul 二次基的实际有序自由坐标 (-ℓ_v,ℓ_u)；`phi1` 是实际 E-线性映射，`phi1_eu/ev` 确认两个基的像。`six_terms` 对真实 d2 六项展开，`four_terms` 以交换性抵消中间两项并用真实两侧外端作用给剩余四项。`generator_chain_identity/polynomial_chain_identity` 确证生成元等式。
- `distinct_outer_actions/variables` 在真实二元多项式环通过三因子评价线性探针，分离 (u,v,1) 与 (1,v,u)；`same_diagonal_action` 确证目标 A 上同一个乘法。
- 完整题答，仅低次生成元比较，不冒认一般 Koszul 正合性、全次数链映射或 HH/Ext 比较。30 个实际 Lean 声明与标准公理核验，仅本地冻结，无提交推送。
