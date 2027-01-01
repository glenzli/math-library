# Approximation Theory — Ch.79.1 rank-one lattice nodes

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Source L17–23, anchor h-adae7fd986addcc4.

真实带整体平移的秩一格点求积规则，准确坐标差整除充要条件，原始全部生成向量与N的最大公约数为一时节点两两不同、实际节点数N。 使用 Mathlib 原生 UnitAddTorus 与实际 AddCircle 商映射 θ+ℓz/N；实际复值积分规则为有限 ℓ∈range N 的等权平均，保留重复样点贡献。连续映射上实际有界线性求积及真实级数交换、常数保持与零号样点。两实际节点相等充要条件由原生 AddCircle.coe_eq_zero_iff 转化为 N 整除每坐标整数差乘积，完全双向。定义真实非负最大公约数为 Nat.gcd N (gcd_i |z_i|)，证明整除N和各整数生成坐标、任意共同因子整除它；利用整数natAbs乘法、Finset.gcd乘法和普通互素取消（Bézout后果）得到N整除指标差，在0≤ℓ<N的真实节点编号范围导出相等。对原始实际节点集合证明基数N。这是17–23独立对象，不声称尚待形式化的25–37频率公式。
