# 蒙特卡洛数值方法

从成对随机积分出发，比较在相同模拟预算下怎样减小误差，再进入相关抽样、稀有事件和粒子系统。贯穿全书的两种计算是估计量的期望与误差，前者检查目标是否对准，后者用不同方法量出有限预算带来的波动。

## 先修与阅读路线

第一部分可以从[非负函数的 Lebesgue 积分](https://github.com/glenzli/math-library/blob/main/books/measure-and-integration/04_nonnegative_lebesgue_integrals.md)与[方差有限时的弱大数律](https://github.com/glenzli/math-library/blob/main/books/probability-and-statistics/07_weak_law_of_large_numbers.md)起步。使用比值的渐近标准误时，接着读[独立样本的中心极限与 Slutsky 法则](https://github.com/glenzli/math-library/blob/main/books/probability-and-statistics/52_vector_limits_and_delta_method.md)。链抽样用到《随机过程》的[平稳分布与详细平衡](https://github.com/glenzli/math-library/blob/main/books/stochastic-processes/04_stationary_reversal_detailed_balance.md)及[可逆链的谱隙与混合](https://github.com/glenzli/math-library/blob/main/books/stochastic-processes/07_reversible_spectral_gap_and_mixing.md)。

- **独立重复与方差。** 第 1–6 章处理配对、重要性权重、控制变量、分层和误差区间。第 1 章以互相独立的读数为单位计算经验标准误。读[第 2 章](02_importance_sampling_variance.md)时先区分积分与自归一化读数，第 27–36 章再把格点、先导样本和混合提议带回同样的方差问题。
- **构造链与评估链。** 从[第 39 章](39_peskun_order_and_reversible_acceptance.md)的双向流和连续 MH 起步，用第 9、13–14 章计算依赖读数的均值误差。第 23–24 章给 HMC，第 43–46 章给从过去耦合与椭圆切片，第 47–48 章则将密度评估误差纳入链的状态。
- **分辨率、稀有事件与时间演化。** 第 8、11–12 章在多层模型间分配预算或消除截断偏差，第 19–22 章处理尾事件和改变模型路径时的权重。第 15–18 章可与第 37–38 章并读，跟踪粒子从重抽到平滑、再到条件采样的误差来源。

[MSC2020](https://msc2020.org/) 中，蒙特卡洛积分与误差控制归于 65C05，随机粒子构造及链抽样分别与 65C35、65C40 相接。

## 正文

1. [用成对样本减少积分估计的方差](01_introduction_to_monte_carlo_methods.md)
2. [改变抽样分布如何减少积分方差](02_importance_sampling_variance.md)
3. [已知平均值的辅助变量怎样降低抽样误差](03_control_variates_regression.md)
4. [怎样把有限的样本分给差异很大的层](04_stratified_fixed_allocation.md)
5. [抽样读数偶尔很大，怎样给均值一个概率误差界](05_median_of_means_and_finite_variance.md)
6. [每次都能查误差，不等于随时停都有同一保证](06_time_uniform_confidence_and_stopping.md)
7. [把整张积分网格随机挪一下](07_random_shift_quadrature.md)
8. [少做最贵的模拟，多做大小模型的差](08_multilevel_cost_allocation.md)
9. [相关样本的均值方差与批均值](09_correlated_means_and_batch_variance.md)
10. [共同随机数、反向变量与最佳一维配对](10_common_random_numbers_and_antithetic_pairs.md)
11. [只做随机选中的一层，怎样估计无限层的总和](11_random_single_level_debiasing.md)
12. [算过的粗层不丢掉：随机在哪里停](12_coupled_random_truncation.md)
13. [沿同一条链取平均，哪些波动会被放大](13_reversible_chain_variance_and_poisson_control.md)
14. [每次回到同一个状态，能否重新计算抽样误差](14_regenerative_monte_carlo_errors.md)
15. [用会复制的粒子跟踪看不见的状态](15_bootstrap_particle_filter_and_unbiased_normalizer.md)
16. [粒子滤波每天都不太错，累计似然为什么还会不准](16_particle_error_propagation_and_relative_variance.md)

17. [粒子滤波看着很稳，为什么回头一查祖先只剩几条](17_particle_backward_smoothing_and_genealogy.md)
18. [保留一条旧轨迹，怎样用粒子做出精确的 Gibbs 更新](18_conditional_smc_and_particle_gibbs.md)
19. [高斯尾概率几乎抽不到，怎样让一条模拟带回信息](19_rare_gaussian_tail_importance_sampling.md)
20. [可能有多种超标，怎样抽中至少一种又不重复计数](20_union_rare_event_conditional_mixtures.md)
21. [经过一串中间模型，怎样把归一化常数乘回来](21_annealed_importance_weights_and_reverse_paths.md)
22. [每一步都能重新混匀时，中间模型怎么摆才省方差](22_fully_refreshed_annealing_and_thermodynamic_length.md)
23. [用动量提案移动远一点：跳蛙法与精确接受率](23_hamiltonian_monte_carlo_and_reversible_proposals.md)
24. [把高斯 HMC 算到底：稳定、共振与维数步长](24_gaussian_leapfrog_stability_and_hmc_scaling.md)
25. [两条链错开一步相遇，怎样精确消掉初值偏差](25_lagged_markov_coupling_and_unbiased_estimators.md)
26. [把耦合修正摊进时间平均，再计算工作预算](26_averaged_coupling_corrections_and_cost_clt.md)
27. [拉丁超立方为什么优先消掉一维波动](27_latin_hypercube_exact_covariance_anova.md)
28. [光滑函数的分层速度，取决于是否有交互作用](28_latin_hypercube_additive_rates_and_cartesian_strata.md)
29. [二进制位反转点网与矩形差异度](29_dyadic_hammersley_nets_and_discrepancy.md)
30. [随机数字平移与 Walsh 谱的精确方差](30_random_digital_shifts_and_exact_walsh_variance.md)
31. [分层模拟的最佳抽样比例未知，先做多少试验才合适](31_pilot_stratified_neyman_allocation_and_risk_ratios.md)
32. [预试验样本能否重新计入正式均值，取决于哪些信息决定了配置](32_adaptive_stratified_sample_recycling_and_bias.md)
33. [高斯线性控制变量的同样本拟合与精确风险](33_gaussian_estimated_control_variates_exact_risk.md)
34. [交叉拟合控制变量的无偏性与风险](34_cross_fitted_control_variates_bias_and_variance.md)
35. [几种提议各抽一些时，为什么要除以总混合密度](35_multiple_importance_balance_and_fixed_mixture.md)
36. [怎样选混合比例，以及什么时候不该把两种方差混为一谈](36_convex_random_mixture_design_and_defensive_weights.md)
37. [第三十七章　重抽一批粒子，怎样少加一点额外的噪声](37_particle_resampling_conditional_variance_and_strata.md)
38. [第三十八章　每层共用一个随机位置，为什么粒子的次序会左右方差](38_systematic_particle_resampling_order_and_variation.md)
39. [第三十九章　同样的候选，少拒绝一些是否真的会算得更准](39_peskun_order_and_reversible_acceptance.md)
40. [第四十章　先做便宜的筛选，每步差一点反而可能更省时间吗](40_delayed_acceptance_and_wall_time_variance.md)
41. [第四十一章　对数凹密度的切线，怎样变成会自己变紧的提议](41_logconcave_adaptive_rejection_tangent_envelopes.md)
42. [第四十二章　只想抽高斯尾部，沿着阈值右侧走多远才好](42_exact_gaussian_tail_sampling_and_optimal_exponential_envelope.md)
43. [第四十三章　不等烧入：从过去耦合怎样给出精确的平稳样本](43_coupling_from_the_past_and_exact_stationary_sampling.md)
44. [第四十四章　只跟踪全正和全负，自旋系统怎样产生精确样本](44_monotone_ising_perfect_sampling_and_dobrushin_cost.md)
45. [高斯先验不用拒绝修正，怎样只按似然选择方向](45_gaussian_elliptical_slices_and_exact_angle_updates.md)
46. [试到失败就缩小角度范围，为什么还能作反向核对](46_elliptical_angle_shrinkage_and_pathwise_reversibility.md)
47. [第四十七章　只能无偏估计密度时，为什么拒绝后必须保留旧估计](47_pseudo_marginal_extended_targets_and_refresh_bias.md)
48. [第四十八章　目标分布仍然准确，权重噪声却会让链停住多久](48_pseudo_marginal_noise_acceptance_and_spectral_gaps.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七章证明随机平移网格的谱方差公式并区分重复网格与格内节点。第八章以耦合差和整数分配估算多层蒙特卡洛的精度与成本。第九章计算相关样本的长期方差、有效样本量并证明有限依赖时的批均值一致性；第十章用耦合控制差值或均值的方差。后续可研究更一般的随机化积分规则以及 Markov 链误差估计。

第十一章用随机单层加权消除截断偏差，分开二阶矩与计算成本；第十二章用共同路径的随机终止保留粗层，并显式计算跨层交叉项。

对第九章留下的 Markov 链误差估计，第十三章用有限可逆谱与 Poisson 方程计算长期方差，并构造控制变量；第十四章改用独立回返行程，比较按行程计数和固定步数时的标准误。

第十五章以有限状态重抽粒子构造乘积归一化量并证明无偏，区分归一经验概率。第十六章给滤波误差逐步传播与充分稳定条件，再算独立刷新模型的精确似然相对方差。

第十七章比较中性谱系合并与后向重新抽样，给平滑边际误差的几何传播。第十八章用保留谱系的条件 SMC 构造粒子 Gibbs，证明有限粒子数的不变目标及最早坐标的滞留，再用两块条件抽样说明固定扫掠的联合平衡与路径边际可逆性的区别。

第十九章精确比较高斯尾的直接模拟、正态平移与边界指数提议，区分对数效率和相对方差。第二十章以条件事件混合和覆盖次数校正估计并集，给有限方差界、半空间条件抽样及重叠概率决定的渐近效率。

第二十一章从有限离散路径推导退火重要性权重及无偏归一化比，用伴随逆路径刻画二阶误差与对数偏差。第二十二章在独立刷新假设下给出精确方差乘积，并证明按热力学长度等分的网格渐近最优，同时用不刷新例子说明限制。

第二十三章由保体积剪切、动量反演与接受拒绝在一般光滑密度上构造可逆 HMC。第二十四章精算标准高斯的离散旋转、能量差和高维接受率，区分不变性与有效混合。

第二十五、二十六章把无偏化用于平稳 Markov 链积分：用滞后一阶的忠实耦合截住期望望远镜级数，再推导区间平均修正、固定预算的首阶方差和完成样本均值的精确条件偏差。

第二十七、二十八章从拉丁超立方的精确张量配对核出发，推导单变量方差消除、加法光滑分层的三次方速度以及完整网格的梯度平方常数，并解释用独立设计复本评估误差的条件。

第二十九章由位反转和有限域秩证明二维数字网各互补尺度精确占用，推出星差异度和混合导数积分误差界。第三十章用共享随机数字位平移保留占用与无偏，证明 Walsh 谱方差、反转匹配条件及加法和乘积函数的精确方差。

第三十一章推导独立预试验Neyman配置风险平方差与相对尺度误差界，正态卡方保证、整数分配和一阶预算最优。第三十二章利用正态均值与方差独立性证明条件无偏再利用，比较有限风险并给出一般数据依赖再利用偏差反例。

第三十三章从高斯中心化设计的 Gram 逆精确期望推导同样本控制回归截距的风险、维数临界及独立先导风险。第三十四章证明一般正交残差下交叉拟合无偏、双折交叉矩精确方差、同样本偏差反例与固定多折最优一阶风险。

第三十五章把重叠提议写成混合密度，分别计算平衡权重与固定标签数消掉的两种方差。第三十六章给随机混合的凸最优性证书与保底分母界，并用两点模型区分随机与固定设计的最优分配。

第三十七章将加权粒子重抽的条件误差拆成多项、残差和独立分层三种方差；第三十八章给系统重抽的次序反例、确定总变差界与一维排序条件。

第三十九章用可逆链的能量与逆算子变分证明 Peskun 序，再由接受流量构造连续提议 MH，并给有界权重的独立提议估算初值偏差。第四十章给出延迟接受的精确平衡、随机步成本换算及两状态的单位工时临界点。

第四十一章证明切线包络自适应更新下的精确拒绝抽样与弦筛选；第四十二章优化高斯右尾的移位指数包络，区分抽条件样本与估算尾概率。

第四十三章证明固定历史的从过去耦合恰给平稳样本，并用两状态链展示刷新的停止偏差。第四十四章将保序夹逼用于有限铁磁 Ising 热浴，推导高温分歧收缩和加倍寻找窗口的成本。

第四十五章用高斯旋转和高度切片构造精确均匀角度更新。第四十六章将收缩括号算法写成可以逐条反演的提议轨迹，证明多段切片下仍可逆，并区分其角度核与整片均匀抽样。

第四十七章证明非负无偏权重的伪边际算法有确切边际，并给独立刷新旧估计的反例。第四十八章用两端权重的接受流量比较能量与右谱隙，推导相关高斯对数噪声的平均接受率。
