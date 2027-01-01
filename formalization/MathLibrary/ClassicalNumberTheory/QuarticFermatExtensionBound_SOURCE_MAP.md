# 第42章练习42.5：四次 Fermat 曲线的分子及全扩域点数偏差界

[题面](../../../books/classical-number-theory/42_fermat_curve_zeta_numerators_from_jacobi_eigenvalues.md) 91–95 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 2204–2208 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原题各结论已严格证实：实际复值乘法特征标的四次单位根子群完整分类，非平凡且积非平凡指标恰有六个，逆元操作无固定点并给出三对真实共轭 Jacobi 因子；每对倒根乘积为 p，模为 √p，实际乘积分子次数6、最高次系数 p³。原齐次非零三元组的标量商点，经真实仿射与无穷远归一化图等价、四次根纤维与实际乘法特征标展开，给出在每个有限域 q（4∣q−1，t≠0）自身的点数公式 q+1 减去六项当地 Jacobi 和。对每个正扩张次数 n，原生 GaloisField(p,n) 域基数 pⁿ，模4同余条件保持且底域非零 t 映入扩域仍非零；六项当地 Jacobi 倒根的模为 √(pⁿ)，三角不等式直接得到原题实际点数偏差至多 6p^(n/2)。配答中的底域六个倒根第 n 次幂和界也独立成立。这里采用当地计数的直接证明代替配答使用的一般提升步骤；未证明配答中当地点数偏差等于底域倒根幂和的中间恒等式，不登记一般 Hasse–Davenport、Jacobi 提升或所有扩域共用 zeta 倒根公式。三个模块65个具名标准公理声明经独立导入复核完全一致，原题结论只计一项。

三个依赖闭合模块：[真实 Jacobi 指标及分子](QuarticFermatJacobiNumerator.lean)、[真实射影商与当地计数](QuarticFermatProjectiveCounts.lean)、[全扩域偏差界](QuarticFermatExtensionBound.lean)。

[来源索引](../../source-anchors/book-classical-number-theory/quartic-fermat-extension-bound.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-ex-quartic-fermat-extensions.md)。
