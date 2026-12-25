# 随机过程

先处理一个可完全计算的例子，再建立随机过程的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [有限马尔可夫链与转移算子](01_stochastic_processes_foundations.md)
2. [吸收链与首次到达时间](02_absorption_and_hitting_times.md)
3. [分布为何忘掉了马尔可夫链的起点](03_finite_chain_uniform_contraction.md)
4. [把马尔可夫链倒着播，什么时候看不出区别](04_stationary_reversal_detailed_balance.md)
5. [有限马尔可夫链的长期报酬](05_finite_chain_reward_poisson_equation.md)
6. [有限链的回返与再生计数](06_mean_return_cycles.md)
7. [可逆链的谱间隙与混合](07_reversible_spectral_gap_and_mixing.md)
8. [瓶颈、导通率与 Cheeger 界](08_conductance_and_cheeger_bounds.md)
9. [状态在不确定的时刻改变：有限连续时间链](09_finite_ctmc_generators.md)
10. [让统一的随机时钟来计算连续时间转移](10_ctmc_uniformization_and_mixing.md)
11. [首次到达的时间和出口由哪个矩阵决定](11_ctmc_hitting_killed_generators.md)
12. [跳跃过程扣掉局部漂移之后，剩下什么鞅](12_dynkin_martingale_and_stopping.md)
13. [只看没停机的设备，分布会不会稳定](13_quasi_stationarity_in_finite_ctmc.md)
14. [知道它能活到很久以后，眼前的跳转会怎样变](14_doob_transform_and_q_process.md)
15. [随机选一个目的地，等待竟然与起点无关](15_kemeny_constant_and_fundamental_matrix.md)
16. [走遍一张有限路线图，平均要多少步](16_matthews_cover_time.md)
17. [随机游走的分岔，可以用一张电路图计算](17_electrical_energy_and_effective_resistance.md)
18. [来回走的总时间，等于有效电阻乘上全图的权重](18_commute_time_and_weighted_tree_walks.md)
19. [后一次读数怎样修正前一次的工况判断](19_hidden_markov_forward_backward_smoothing.md)
20. [看不见实际工况，怎样估计它的切换概率](20_hidden_markov_baum_welch_likelihood.md)

21. [许多只开关一起忘记初值，为什么会突然变快](21_hypercube_total_variation_cutoff.md)
22. [最后一只开关没刷新，哪种距离还看得见](22_product_refresh_separation_and_multirate.md)

23. [布朗式的缩放还在，增量为什么记得上一段](23_fractional_brownian_covariance_and_memory.md)
24. [网格越细，平方增量和是变小还是变大](24_fractional_brownian_variation_and_semimartingales.md)

25. [状态在跳，读数是连续的，怎样随时更新概率](25_gaussian_observations_and_finite_state_zakai.md)
26. [知道后来发生什么，能怎样修正先前的判断](26_wonham_innovations_and_backward_smoothing.md)
27. [离开一个区域前，该从哪一扇门开始计时](27_set_capacity_and_equilibrium_occupation.md)
28. [只记回到几座站的时刻，距离不变，走的时间却变了](28_trace_chains_schur_complements_and_clocks.md)
29. [一条长路径走得反常，停留与跳转分别付多少代价](29_empirical_occupation_and_flow_large_deviations.md)
30. [只看各站停了多久，可逆链怎样把跳转消掉](30_reversible_occupation_rate_and_reward_spectrum.md)
31. [停留和跳转同时记账，怎样算出波动](31_joint_jump_reward_covariance_and_central_limit.md)
32. [越过平方根的远尾，何时仍由同一份方差支配](32_finite_chain_reward_moderate_deviations.md)
33. [只知道一条连续时间链的两端，怎样补出中间的随机路径](33_finite_ctmc_endpoint_bridges_and_exact_uniformization.md)
34. [没有记录中间跳转，怎样估计停留时间和跳转率](34_bridge_occupation_jump_counts_and_transition_scores.md)
35. [非可逆连续时间链的时间平均方差与对称化](35_nonreversible_chain_additive_variance_symmetrization.md)
36. [环流的强弱、方向频率与混合速度的区别](36_circulation_strength_and_cycle_variance_modes.md)
37. [怎样选择一个真正忘掉起点的停止时刻](37_strong_stationary_times_and_filling_rule.md)
38. [一维近邻链的分离怎样化成吸收时间](38_birth_death_duality_and_absorption_spectrum.md)
39. [第三十九章　马尔可夫链走向平稳时，概率密度的熵怎样一点点消失](39_reversible_markov_entropy_dissipation_and_refresh_products.md)
40. [第四十章　为什么时间过去之后，可以用更高阶的范数检查同一个函数](40_log_sobolev_hypercontractivity_and_two_point_constant.md)
41. [第四十一章　把布朗加噪过程倒过来看，漂移从哪里冒出来](41_brownian_time_reversal_heat_kernel_and_score.md)
42. [第四十二章　反向漂移知道了，有限步转移还少了什么](42_exact_reverse_steps_gaussian_and_atomic_endpoints.md)
43. [第四十三章　把平稳跳转记录倒着放，正放究竟比倒放更可能多少](43_stationary_path_entropy_production_and_reversal.md)
44. [第四十四章　环流的正反两种大波动，可以怎样用一个矩阵一起算](44_entropy_tilted_generators_and_ring_current_rates.md)
45. [第四十五章　每次只听一条带噪估计，为什么步长过小反而会变慢](45_linear_stochastic_approximation_gain_phase_transition.md)
46. [第四十六章　把迭代轨迹平均，为什么不必把最后一步调到最优](46_polyak_ruppert_averaging_and_effective_covariance.md)
47. [第四十七章　滤波器多久能忘掉初始猜测](47_filter_forgetting_in_hilbert_metric.md)
48. [第四十八章　离读数窗口的边界越远，判断有多稳](48_smoothing_and_filter_perturbation.md)
49. [第四十九章　走得回来，多久才回来](49_countable_chain_recurrence_and_invariant_probability.md)
50. [第五十章　长时间平均和很晚时刻的分布](50_regenerative_ergodicity_and_periodicity.md)
51. [第五十一章　每一跳都要等，为什么还能在有限时间内跳完无穷次](51_countable_jump_chains_and_nonexplosion.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的《概率论与数理统计》并读。开始时需要有限条件概率和随机变量期望；进入可数状态后要用非负项换序与单调收敛。若想沿离散及连续时间的状态链读完主线，可先读第一至六章及第九至十二章，再接第四十九至五十一章。进一步学习独立更新间隔怎样产生长期频率，可转读《更新过程与更新理论》第二至四章。

第九、十章把离散转移接到连续时间的跳跃过程，处理等待时间、转移概率、可控的数值误差与平稳收敛。第十一章从杀死生成元得到首次到达、占用时间及折现出口核；第十二章推导 Dynkin 鞅、停止恒等式和平方补偿。

第十三章用有限杀死半群的主特征向量区分生存速率与条件状态比例，第十四章从远期生存条件推导 Doob 变换，并比较截止处与长轨迹内部的分布。第十五章回到离散链，以基本矩阵统一首次到达并证明 Kemeny 常数恒等式；第十六章用随机排列控制全部站的覆盖时间。

第十七章通过电势与单位流的两种极小值计算命中概率和有效电阻；第十八章相减两份到达方程，得到通勤时间恒等式、树上的方向分解和覆盖时间估计。

第十九章将隐马尔可夫记录拆成缩放前向、后向与相邻状态后验；第二十章用后验分数计数拟合模型，同时检查空行、初始零值和标签不可识别性。

第二十一章从独立连续时间开关的乘积律推出超立方体总变差的有限界与截断轮廓；第二十二章通过最晚刷新时刻计算分离，比较多速率平方偏差与一次偏差的不同尺度，并给单慢坐标失去窄窗的例子。

第二十三章用实 Fourier 特征构造分数布朗运动，验证路径连续、缩放和平稳增量，再计算记忆符号与可和性；第二十四章证明二进网格二次及绝对变差极限，说明半鞅失败的两种原因与加性观测误差的影响。

第二十五章在连续布朗观测下用参考漂移似然、Zakai 方程与逐路径正权重递推；第二十六章用 Wonham 创新区分实时滤波、后向平滑和没有后续读数时的预测。

第二十七章用集合电势和杀死 Green 矩阵求容量、平衡起点与停止前占用。第二十八章给出迹链的 Schur 补、归一容量换算和状态依赖时钟，区分顺序保持与耗时保持。

第二十九章用替换有限链的跳率证明停留比例与经验流的大偏差原理，显式处理守恒约束和零占用边界。第三十章在可逆情形消去经验流，得到平方根 Dirichlet 代价与长期报酬的倾斜谱表示。

第三十一章把连续时间有限链的状态报酬和跳权合成一个 Poisson 修正鞅，求联合极限与零方向。第三十二章对跳权倾斜矩阵求 Hessian，再证明比平方根更远、比线性更近的偏差速率，明确奇异协方差的像空间。

第三十三、三十四章对有限连续时间链建立给定端点的时变桥、严格条件统一时钟及尾截断界；由桥占用和实际跳转积分得到转移矩阵方向导数，并推导间隔状态观测的EM生成元更新和观察似然单调性。

第三十五章由对称能量与逆生成元证明非可逆有限链的长期加法方差公式、保持对称化下的减方差与严格等号条件及变分式。第三十六章在合法反对称扰动族证明强度单调公式，以环形链Fourier模式核对精确方差、低频缩放及平方混合率不变。

第三十七章证明分离是任意强平稳时间的尾下界，并从逐步平稳质量配比构造逐时达到该界的停止规则。第三十八章构造有限有序出生死亡链的截断平稳链接和吸收对偶，从原链的特征值求吸收时间生成函数，区分非负谱的独立等待分解与含负谱情形。

第三十九章把有限可逆链的相对熵衰减写成边耗散，并用熵张量化处理独立刷新。第四十章证明平方熵不等式与超收缩曲线的等价，算出均匀二值刷新及其乘积的精确常数。

第四十一章从热卷积推导布朗时间倒放的条件核、得分漂移和鞅生成元；第四十二章计算高斯及两原子先验的有限反向步，区分端点条件恢复、弱收敛和总变差。

第四十三章从平稳跳转路径密度证明熵产生的有限时段反演恒等式；第四十四章构造倾斜生成元并在均匀环上算出正反电流的大偏差代价。

第四十五章解线性随机逼近的倒数步长递推，区分高增益、对数临界和早期记忆。第四十六章用 Abel 求和给轨迹平均的噪声表示和多元有效协方差，并验证倒数边界的例外。

第四十七章从有界加权证明正转移的射影收缩、最初一步的直径界与逐路径的滤波忘却。第四十八章将收缩用于双侧窗口平滑、几何加权的模型误差以及固定模型两先验的累积似然比较。

第四十九章接续有限链的回返计数，在可数离散状态中证明常返分类和回返周期占用公式，找出平稳概率何时存在。第五十章用独立回返段处理路径时间平均，通过乘积链耦合与周期分层证明正常返链的逐时极限，再用末次回返分解处理零常返链。第五十一章回到连续时间，以状态依赖的等待时钟构造最小跳跃过程，计算纯生链的爆炸条件，并以有限集退出估计检验非爆炸。
