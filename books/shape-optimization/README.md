# 形状优化

先处理一个可完全计算的例子，再建立形状优化的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [等周问题的第一个离散模型](01_shape_optimization_foundations.md)
2. [面积约束下的平面曲线一阶变分](02_first_variation_under_area_constraint.md)
3. [改变边界而不一样地挪动内部会发生什么](03_simple_area_shape_sensitivity.md)
4. [等周不等式与 Fourier 亏量](04_fourier_isoperimetry_and_deficit.md)
5. [把竖直截线移到中间，再找最优凸体](05_steiner_symmetrization_and_convex_existence.md)
6. [同面积的域，为什么圆盘的第一 Dirichlet 特征值最小](06_faber_krahn_via_level_set_rearrangement.md)
7. [第一 Dirichlet 特征值的 Hadamard 变分公式](07_hadamard_variation_of_first_dirichlet_eigenvalue.md)
8. [同面积下，圆盘为何最大化扭转刚度](08_torsional_rigidity_and_saint_venant.md)
9. [把边界挪一点，扭转刚度会怎样变](09_torsion_shape_derivative_and_area_constraint.md)
10. [第二 Dirichlet 特征值为何偏爱两只圆盘](10_nodal_domains_and_krahn_szego.md)
11. [自由边界下，圆盘怎样把首个非零频率推到最大](11_neumann_disk_and_szego_weinberger.md)
12. [频率写在边界上：圆盘与圆环的 Steklov 模态](12_steklov_spectrum_and_annular_modes.md)
13. [同周长的单连通区域，圆盘为何把第一个 Steklov 值推到最大](13_weinstock_inequality_and_conformal_centering.md)
14. [只知道低频表，怎样限制下一个谱隙](14_dirichlet_coordinate_commutators_and_spectral_gaps.md)
15. [不用知道鼓面形状，怎样约束累计谱表](15_yang_inequality_and_universal_riesz_growth.md)
16. [重 Dirichlet 特征值的 Hadamard 矩阵](16_hadamard_matrix_for_dirichlet_clusters.md)
17. [面积约束下的谱簇迹与圆盘模态分裂](17_constrained_spectral_clusters_and_disk_modes.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第 4 章用等速 Fourier 系数给出连续等周不等式及亏量估计；第 5 章用 Steiner 对称化和支撑函数证明凸体最优解的存在、唯一性。第 6 章用水平集圆重排得到首 Dirichlet 特征值的 Faber–Krahn 不等式，第 7 章给出首特征值的 Hadamard 导数。第 8 章从 Poisson 方程的层通量得到 Saint-Venant 不等式，第 9 章计算扭转刚度的域导数和等面积驻点。后续可研究定量谱稳定性，以及一般有限周长集合上的最优形状。

第十章用正负振型证明第二 Dirichlet 特征值的双圆盘下界；第十一章通过圆盘角向试探函数与径向交换证明第一非零 Neumann 特征值的圆盘上界。

第十二、十三章从边界 Rayleigh 商计算圆盘与圆环的 Steklov 模态，使用共形居中证明 Weinstock 不等式及等号，并算出圆环何时超过单连通上界。

第十四章用坐标乘法的两条和式证明 Dirichlet 普适谱隙；第十五章保留每项到阈值的距离，得到 Yang 界、带方差的下一项上界以及 Riesz 谱和的单调性。
