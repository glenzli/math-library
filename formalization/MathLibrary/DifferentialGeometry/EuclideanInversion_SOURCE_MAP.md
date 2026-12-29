# Exercise 26.5 — actual Euclidean inversion and orientation

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter 26 lines 90–94, paired answer 1580–1591, context 53–58. Exact standard Mathlib distance and derivative components reused, complete reflection and orientation verification.

完整原题和完整配对题解。真实反演为 Mathlib EuclideanGeometry.inversion 0 1，严格证明其等于原书 x/|x|²，且任意非零 x 的像非零。直接复用 Mathlib dist_inversion_inversion，其底层 dist_div_norm_sq_smul 明确按实内积平方展开和非负平方根证明原式，不重复其定理；明确得到原配答中平方展开 1/|x|²+1/|y|²−2<x,y>/(|x|²|y|²)，未排除 x=y。Mathlib hasFDerivAt_inversion 给实际 Fréchet 导数而非另定义的抽象微分；进一步严格证明真实归一化径向范数一及实际微分逐向量等于 |x|⁻²(I−2u⊗u)。实际 reflection_radial、reflection_perpendicular 给径向负与垂直正特征值，真实导数范数由正倍率和线性等距得 |x|⁻²|v|。复用 Mathlib 精确反射行列式定理，实际双重正交补等于一维径向子空间，该子空间维数恰一；结合 LinearMap.det_smul 得实际微分行列式 −(|x|⁻²)^n 严格负，从而所有非零点都逆转取向。未假定 Liouville 刚性或一般共形曲率定理；整个综合习题独立完成，Mathlib标准子结论直接复用，不计重复新证明。

Exact source SHA256: 8b87de613e3699edf92f0d956da75d99dc41d10c93bddbe9a89e8e81684dd187

Exact paired solution SHA256: 218f7d971fe2ec06515c566873978be2b03e5178ecbeb25c33a4f8781b28113e
