# 数值分析与误差理论

从手工舍入、输入扰动和输出误差理解数值方法。需要实数、线性代数和初等函数。

当前版本为扩写中的阶段稿。

## 正文

1. [绝对误差、相对误差与条件性](01_errors_and_conditioning.md)
2. [浮点数表示与舍入误差](02_floating_point_and_rounding.md)
3. [多项式插值与误差公式](03_interpolation_and_error.md)
4. [数值求积与复合梯形公式](04_quadrature_and_trapezoidal_error.md)
5. [线性方程组、三角分解和残差](05_linear_systems_factorization_and_residuals.md)
6. [二分法与受保护的 Newton 迭代](06_bisection_and_safeguarded_newton.md)
7. [复合 Simpson 公式与误差](07_composite_simpson_error.md)
8. [高斯求积与正交多项式](08_gaussian_quadrature_and_orthogonal_polynomials.md)
9. [梯形误差怎样从区间端点读出](09_euler_maclaurin_trapezoidal_expansion.md)
10. [用两层网格消去同一项误差](10_romberg_extrapolation_and_diagnostics.md)
11. [周期梯形法何时比任何幂次都快](11_analytic_periodic_trapezoidal_rule.md)
12. [非周期的高斯求积，为何由一个椭圆决定速度](12_bernstein_ellipses_and_gaussian_quadrature.md)
13. [端点值发散，先改变量还是先减去奇项](13_endpoint_singular_quadrature_and_subtraction.md)
14. [把奇异端点送到无穷远，梯形公式还能有多快](14_tanh_sinh_and_infinite_trapezoidal_rule.md)
15. [线性相位的 Filon 求积、混叠反例与两种误差尺度](15_filon_quadrature_for_linear_oscillations.md)
16. [二次驻相、Fresnel 拟合与误差边界](16_stationary_phase_and_fresnel_fitted_quadrature.md)
17. [每个方向都能细分，为什么不必把所有方向同时细分](17_smolyak_sparse_grids_and_mixed_error.md)
18. [只有某几条轴难算，怎样把采样预算留给它们](18_anisotropic_sparse_grids_and_budget_rates.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与《微分方程与科学计算》及线性代数中的矩阵范数相接，后续处理科学模型。第十一、十二章把数值求积的指数收敛率分别追溯到周期解析带与 Bernstein 椭圆。

下一批章节依学科主线安排如下。

1. 非线性方程的迭代与停止准则（良性实函数）
2. 矩阵条件数、直接与迭代法
3. 数值特征值和奇异值
4. ODE/PDE 离散化、稳定性与收敛
5. 可复现实验与前沿科学计算

第十七章由嵌套梯形层差推导 Smolyak 的误差与出生节点数，第十八章把各轴混合光滑阶转成加权截断和采样预算界。
