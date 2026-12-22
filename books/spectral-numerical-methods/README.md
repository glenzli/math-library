# 谱数值方法

从周期采样、谱微分和 Poisson 方程入手，再将角度网格映到区间上，建立 Chebyshev 插值及其误差估计。最后用内点配点和 Legendre–Galerkin 两条路线解区间 Dirichlet 边值问题。

当前版本为扩写中的阶段稿。

## 正文

1. [周期谱微分中的采样与混叠](01_introduction_to_spectral_numerical_methods.md)
2. [周期 Poisson 方程：零频与混叠](02_periodic_poisson_fourier_methods.md)
3. [Chebyshev 插值：把角度网格搬到区间上](03_chebyshev_lobatto_interpolation.md)
4. [Chebyshev 配点：把端点条件和方程分开](04_chebyshev_dirichlet_collocation.md)
5. [Legendre–Galerkin：用系住端点的基解方程](05_legendre_dirichlet_galerkin.md)
6. [二次积与消混叠](06_quadratic_products_and_dealiasing.md)
7. [非线性谱方程与能量](07_burgers_energy_and_split_forms.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第四章区分样值稳定性和逼近误差，第五章给出能量最佳逼近与矩阵带宽。第六、七章回到周期网格：先把二次积算对，再区分空间守恒、时间积分和激波后的耗散。
