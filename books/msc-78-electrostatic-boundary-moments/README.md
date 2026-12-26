# 双边界圆环的静电矩量

两个同心圆上的电势都已给定时，怎样求两边界电荷？本书先计算平均电势差所对应的对数分支和通量，再把两端的非零角模配成矩量方程，最后用同向、反向谱分析圆环变薄时的有限带误差。

读者需要 Fourier 级数、Laplace 方程和实对称矩阵。《Laplace 方程的圆弧边界元》前两章提供单圆的对数单层势与 Galerkin 先修。本书从双边界入手，所有半径、势与电荷均为无量纲数学例。

## 正文

1. [圆环两端的平均电势差怎样决定通量](01_annular_mean_potential_and_flux.md)。用对数半径求平均势分支、外法向通量相容与电荷跳跃。
2. [同一角模怎样在两个圆之间传递](02_two_boundary_modes_and_moment_matrix.md)。从环域的 Dirichlet-to-Neumann 映射推双端矩量矩阵，并算出有限 Fourier 截断的能量误差。
3. [两条圆边界靠近时，哪些模式会变得敏感](03_thin_annulus_limits_and_bandwidth.md)。比较同向、反向谱，证明带宽误差和强极限，区分单模与完整系统的条件数。

[习题解答](SOLUTIONS.md)

## 延伸阅读

- Laplace 方程的对数基本解与单层势。[Auburn University，Single Layer Potential Theory](https://webhome.auburn.edu/~jzl0097/teaching/math_8970/lecture_Jan_22.pdf#page=1)
- 电磁中的矩量法与边界元分别见 78M05、78M15。[MSC2020，第 194 页](https://msc2020.org/MSC_2020.pdf#page=194)

书稿采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可。
