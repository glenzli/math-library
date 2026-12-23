# 有限体积法的数学

从一维通量守恒与局部黎曼题入手，建立单调格式的误差、总变差和离散熵估计。

当前版本为扩写中的阶段稿。

## 正文

1. [一维守恒流量与迎风单元更新](01_introduction_to_finite_volume_mathematics.md)
2. [有激波时怎样从小黎曼题取通量](02_godunov_scalar_flux.md)
3. [两组单元初值之间的误差为何不会放大](03_monotone_scalar_flux_contraction.md)
4. [为什么总变差不会因单调推进而增大](04_finite_volume_tv_and_translates.md)
5. [单调通量如何传递离散熵](05_discrete_entropy_inequality.md)
6. [从单元平均到周期熵解](06_compactness_and_entropy_convergence.md)
7. [有限区间里，流入边界的量怎么记账](07_inflow_boundary_and_l1_stability.md)
8. [用限斜率重构，让前缘少糊一点](08_minmod_reconstruction_and_tvd.md)

9. [单元不等宽时，误差应该怎样加权](09_nonuniform_upwind_and_weighted_stability.md)
10. [怎样把单步稳定性带给高阶时间推进](10_ssp_runge_kutta_and_invariant_sets.md)
11. [扩散量也要在两格之间对上：正交网格的两点通量](11_orthogonal_diffusion_fluxes_and_boundary_balance.md)
12. [扩散是守恒的，浓度却可能算成负的](12_diffusive_time_steps_positivity_and_energy.md)
13. [一个格面上，为什么不能把平流和扩散各算一半](13_exponential_fitted_flux_and_upwind_limits.md)
14. [浓度未必变得均匀，怎样证明它走向正确平衡](14_gibbs_equilibrium_and_discrete_relative_entropy.md)
15. [可逆扩散的路径、谱隙与瓶颈](15_reversible_diffusion_path_bounds_and_bottlenecks.md)
16. [平方根密度、熵速率与隐式收敛](16_sqrt_density_entropy_rates_and_implicit_decay.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第六章把变差、时间估计与熵条件接起来，证明周期问题上的收敛。第七章在有限区间的常速输运上处理入口通量和 $L^1$ 收敛；第八章以周期 minmod 重构区分单轨总变差、两解收缩与局部精度。非线性边界熵条件与系统情形仍需进一步工具。

第九章处理非均匀周期网格的加权稳定性与局部误差；第十章证明二、三级 SSP 时间法的凸性继承并分别核算时间阶数。

第十一章由双曲守恒转入正交网格扩散，按面组装通量、处理混合边界；第十二章核对显隐热推进的保正、能量与均值衰减。

第十五章从路径负荷与跨界通量估计扩散谱隙；第十六章以平方根密度控制连续和隐式近似的熵下降。
