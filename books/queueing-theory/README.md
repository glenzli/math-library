# 排队论

本书从单服务台队列的生灭过程、Little 恒等式及平稳等待出发，逐步讨论多服务台系统、排队网络、优先规则、重交通极限、休假与批服务、随机路由及轮询队列。

当前版本为扩写中的阶段稿。

## 正文

1. [单服务台的平稳队长](01_introduction_to_queueing_theory.md)
2. [Little 恒等式与平均逗留时间](02_queue_little_identity.md)
3. [有限容量单服务台的平稳分布与有效到达率](03_birth_death_capacity.md)
4. [M/M/c 多服务台排队与 Erlang C 等待概率](04_mmc_delay_probability.md)
5. [无等待排队与阻塞率](05_blocking_loss_queue.md)
6. [Lindley 递推与平稳等待的随机游走表示](06_lindley_recursion_and_stationary_wait.md)
7. [M/G/1 等待时间的 Laplace 变换与服务矩](07_mg1_waiting_laplace_transform.md)
8. [连续时间工作量与 PASTA 性质](08_continuous_workload_and_pasta.md)
9. [非抢占式双类优先排队的平均等待](09_nonpreemptive_priority_waiting.md)
10. [开放 Jackson 网络的乘积形式](10_open_jackson_network_product_form.md)
11. [M/G/1 的平稳重交通极限](11_mg1_stationary_heavy_traffic_limit.md)
12. [单服务台工作量的反射映射与 Brownian 扩散极限](12_reflection_and_single_server_diffusion.md)
13. [平稳等待的重交通指数极限与随机游走上确界](13_stationary_heavy_traffic_via_suprema.md)
14. [M/G/1 忙期的分支过程表示与矩](14_mg1_busy_period_branching.md)
15. [工作量面积与再生周期的长期平均](15_workload_area_and_regeneration.md)
16. [GI/GI/1 的 Kingman 界与空闲余量](16_gigi1_kingman_and_idle_residual.md)
17. [等待时间的指数倾斜与越界余量](17_exponential_tilting_and_waiting_overshoot.md)
18. [正则变化服务尾与平稳等待的重尾渐近式](18_regular_variation_and_heavy_waiting_tails.md)
19. [混合标记服务与极端等待的类别归因](19_marked_service_mixture_and_rare_wait_attribution.md)
20. [闭合排队网络的 Gordon–Newell 乘积平稳律](20_closed_gordon_newell_product_form.md)
21. [闭合网络到达定理、均值分析与瓶颈站](21_closed_network_arrivals_mean_value_and_bottleneck.md)
22. [无限服务台排队的 Poisson 占用与时间相关性](22_infinite_server_poisson_geometry.md)
23. [Erlang 损失系统的服务分布不敏感性](23_erlang_loss_and_service_insensitivity.md)
24. [M/M/1 队列的时间反演与 Burke 输出定理](24_burke_output_and_time_direction.md)
25. [开放 Jackson 网络的反演与外部离开流](25_jackson_reversal_and_external_departures.md)

26. [处理器共享队列的平稳人数与剩余工时](26_processor_sharing_and_residual_work.md)
27. [抢占续做与非抢占优先规则的逗留时间](27_preemptive_and_nonpreemptive_priorities.md)
28. [多服务台排队的 QED 人员配置与平稳延迟](28_many_server_qed_staffing_and_stationary_delay.md)
29. [Halfin–Whitt 扩散极限与不变分布](29_halfin_whitt_diffusion_and_invariant_law.md)
30. [Erlang A 模型的平稳律与典型顾客放弃概率](30_erlang_a_stationarity_and_tagged_abandonment.md)
31. [Erlang A 的 QED 平稳极限与放弃概率尺度](31_erlang_a_qed_stationary_limit_and_abandonment_scale.md)
32. [Markov 调制单服务台队列的稳定性](32_markov_modulated_single_server_stability.md)
33. [Markov 调制队列的游程占用与矩阵几何尾](33_queue_excursions_and_matrix_geometric_tails.md)
34. [多次休假队列的平稳余寿与等待分解](34_repeated_vacations_and_equilibrium_residual_workload.md)
35. [单次休假队列的零点质量与等待分解](35_single_vacation_idle_atom_and_waiting_decomposition.md)
36. [批到达队列的工作量与典型顾客等待](36_batch_arrival_workload_and_typical_customer.md)
37. [相关批服务标记与批内服务顺序](37_correlated_batch_marks_and_intra_batch_order.md)
38. [最短抽样队列路由的流体极限](38_shortest_of_sampled_queues_fluid_limit.md)
39. [最短抽样队列的平稳极限与双指数尾](39_shortest_of_choices_stationary_double_exponential_tail.md)
40. [有限容量队列的特征值、谱隙与混合](40_finite_buffer_eigenvalues_and_relaxation.md)
41. [近临界有限容量队列的双端反射热核极限](41_near_critical_finite_buffer_reflected_heat_kernel.md)
42. [队列占用报酬的 Poisson 方程与长期方差](42_queue_occupation_poisson_equation_and_exact_variance.md)
43. [反射扩散的占用方差与边界调节过程](43_diffusive_occupation_variance_and_boundary_regulators.md)
44. [非平稳无限服务系统的占用与离开过程](44_nonstationary_infinite_server_occupancy_and_departures.md)
45. [Cox 输入无限服务系统与 Beta–Poisson 混合](45_cox_infinite_servers_and_telegraph_beta_poisson.md)
46. [共享多种资源的损失网络与乘积平稳律](46_multi_resource_loss_network_product_form_and_blocking.md)
47. [单资源多需求损失网络的递推与临界容量缩放](47_single_resource_loss_recursion_and_critical_scaling.md)
48. [共享到达的并行队列及工作量依赖](48_fork_join_shared_arrivals_and_workload_dependence.md)
49. [共享到达并行队列的条件尾指数与工作量极值](49_quenched_workload_tail_and_many_parallel_queues.md)
50. [先来先服务队列的分布 Little 恒等式](50_fcfs_distributional_little_and_departure_counts.md)
51. [M/G/1 队长的复合几何表示与重交通极限](51_mg1_compound_geometric_occupancy_and_heavy_traffic.md)
52. [最短剩余处理时间规则的完成数与总逗留时间最优性](52_srpt_pathwise_completion_and_flow_time.md)
53. [M/G/1 最短剩余处理时间规则的门槛工作量与条件逗留](53_mg1_srpt_threshold_workload_and_conditional_response.md)
54. [异速服务台的静态 Poisson 路由与最优容量余量](54_static_poisson_routing_and_optimal_capacity_slack.md)
55. [同速服务台的共享队列、路径占用比较与等待尾](55_pooled_queues_pathwise_domination_and_waiting_tails.md)
56. [离散时隙批服务队列的平稳生成函数与边界概率](56_slotted_bulk_service_stationary_boundary_pgf.md)
57. [离散批服务队列的调整根与几何尾](57_slotted_bulk_service_adjustment_root_and_exact_tail.md)
58. [M/M/1 忙期的 Catalan 首达路径与 Bessel 密度](58_mm1_busy_period_catalan_paths_and_bessel_tail.md)
59. [忙期的长度偏置分布与重交通时长尺度](59_length_biased_busy_period_and_heavy_traffic_duration_scale.md)
60. [双队列轮询的门控服务、穷尽服务与后代分布](60_two_queue_polling_gated_and_exhaustive_offspring.md)
61. [轮询队列的平稳嵌入链与移入生成函数](61_polling_stationary_cycle_and_immigration_product.md)
62. [时隙 Bernoulli 队列与离散 Burke 定理](62_slotted_bernoulli_queue_and_discrete_burke.md)
63. [时隙串联队列的乘积平稳律与反向路由](63_slotted_tandem_product_form_and_reversed_route.md)
64. [无限服务台队列的忙期与更新变换](64_infinite_server_busy_period_renewal_transform.md)
65. [无限服务台的剩余忙期、几何和与服务重尾](65_infinite_server_busy_residual_geometric_sum_and_service_tail.md)
66. [GI/M/1 的到达时几何队长与日历时点分布](66_gim1_geometric_arrival_root_and_calendar_law.md)
67. [GI/M/1 的到达间隔波动与重交通根渐近式](67_gim1_arrival_variability_and_heavy_traffic_roots.md)
68. [多服务台 FCFS 工作量递推与稳定性](68_multiserver_fcfs_workload_recursion_and_stability.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

从第四章的指数服务多台队列出发，读完第六章的单台工作量递推后，可以直接读第六十八章。该章逐台记下公共队列的待做工时，并从过去输入构造有界服务时的到达时刻平稳解。

第八章构造连续时间工作量，比较 Poisson 到达观察与时间观察；第九章讨论非抢占双类优先，第十章证明开放 Jackson 网络的乘积形式。第十一章从 M/G/1 的变换得到平稳重交通极限；第十二、十三章由反射映射处理一般到达的有限窗口扩散近似，再控制无限时段的最大值，证明一类一般到达的平稳指数极限。

第十四章用分枝表示证明忙期的变换和矩，第十五章对工作量的再生面积作平方账本，给出无需平稳变换的长期均值计算。第十六章分离一般到达的等待均值和闲置残差，第十七章用指数倾斜与越界余量刻画轻尾等待的真实衰减率。

第十八章从剩余服务与随机几何和证明重尾等待；第十九章比较多类到达份额、占用份额及条件越界的标签，证明各类逗留尾与共享等待尾等价。

第二十章用全局平衡建立固定任务数闭网络的乘积权重；第二十一章由到达观察与少一件网络的对应，递推平均队长、等待及瓶颈极限。

第二十二章用带标记 Poisson 区域求无限服务系统的占用边际、双点相关和年龄剩余律；第二十三章经有限 Erlang 阶段的全局平衡及路径逼近，证明损失系统的截断 Poisson 平稳律、唯一性与拒绝不敏感性。

第二十四章从队长反演证明单台的 Burke 输出定理，并区分过去与未来条件；第二十五章逐类核算 Jackson 反向路由，证明各站对外出口独立，内部反馈则可为混合 Poisson 计数。

第二十六章由分段流量和路径耦合证明等分服务的各类人数不敏感，分出剩余工时与平均逗留。第二十七章跟随抢占续做的标记任务，求出净服务时钟、逗留变换及两道分母。

第二十八章从 Erlang C、Poisson 局部概率和指数条件等待推出多台系统的平方根配员及稳态两侧。第二十九章由到达与完成时钟证明 Halfin–Whitt 扩散，再用有限系统的稳态极限验证分段密度。

第三十章建立 Erlang A 的平稳生灭权重、标记顾客的竞争时钟及等待与放弃守恒。第三十一章由精确平稳比值推出任意负载偏移下的平方根尺度密度，给延迟、等待和放弃比例的不同极限。

第三十二章用平稳流量和环境 Poisson 方程证明调制单队列的稳定判据，量化空队概率和指数矩。第三十三章按逐次穿越队长层重建平稳分布，证明矩阵二次式的最小非负解并给出单调算法。

第三十四、三十五章研究清空后暂停服务的 M/G/1：用再生工作量公式求反复休假的额外余寿，再把只休一次后的真正空闲单独计入，从而得到其零点质量、等待分解和轻负载对照。

第三十六章由批到达观测区分批首工作量与典型个体等待，求尺寸偏置、零等待质量及轻负载残余。第三十七章保留整个批的相关标记，给等待与逗留变换，并证明已知工时时批内短任务优先的逐门槛最优性。

第三十八章按有限系统的跳幅和强度建立最短抽样队的流体，统一控制各层补偿鞅并追踪总质量。第三十九章求双指数平衡、证明全局吸引，并用有限系统矩界验收平稳极限换序和大台数与深尾的区别。

第四十章用边差因子分解有限单服务队的完整谱与转移式，区分谱隙和最坏起点的混合。第四十一章在近临界容量平方时钟上逐模态证明反射热核的统一极限，得到总变差轮廓和两端平稳高度。

第四十二章用逐边 Poisson 方程算有限生灭链的平稳占用长期协方差，得满员和人数的精确式。第四十三章将近临界电导和前缀转成积分，再以反射扩散的 Itô 边界项匹配两端推力与普通人数读数的协方差。

第四十四、四十五章从非齐次标记 Poisson 几何推导瞬态占用、共同任务条件律、离开强度与到达窗口相关及周期相位；再将输入换成 Cox 随机环境，求总方差和协方差、两状态指数服务的精确 Beta–Poisson 混合及快慢环境极限。

第四十六章对Poisson到达、指数持有的多资源损失网用局部详细平衡证明截断乘积律、配分函数阻塞率、平均占用及梯度协方差。第四十七章以一维生成函数递推合并单资源占用量，从加权Poisson和的局部中心极限推导临界容量的多需求阻塞率和格点缩放。

第四十八章建立共享到达、独立服务的并行队列平稳工作量与条件依赖，给出完成时间最大值尾界。第四十九章证明固定间隔的指数服务调整指数及条件尾指数，以此求大量共享到达支路的最大工作量对数尺度，比较独立到达系统。

第五十章以FCFS未来独立、平稳层穿越及到达离开标记换位证明分布Little混合Poisson人数恒等式。第五十一章由等待变换及平衡剩余服务构造M/G/1复合几何计数、队长矩与服务矩充要关系及固定服务律重交通人数指数极限。

第五十二章用已释放任务的最小剩余工时部分和证明最短剩余工时优先逐时刻完成数占优，并使总逗留最短。第五十三章在稳定 M/G/1 中区分门槛工作量的两类跳跃，求给定工时的首服务等待与平均逗留。

第五十四章在固定随机分流约束下求异速服务器的最优派发，给出启用门槛和高负荷余量。第五十五章用共用时钟耦合证明同速服务器共享排队的占用优势，再从精确等待尾部量化改善。

第五十六章区分成批服务前后队长，用生成函数消根恢复边界概率；第五十七章从外部实根与单极点读出平稳深尾的几何首项和临界衰减率。

第五十八章由 Catalan 首达路径推导 M/M/1 忙期的 Bessel 密度与临界尾；第五十九章区分普通忙期与平稳时钟取样的长度偏置忙期，求重交通尺度和余量极限。

第六十章把门控与穷尽轮询访问写成客户替代和切换移入，区分整轮生成函数的顺序。第六十一章用总工作量收缩构造开门稳态及其均值，并从工作守恒推出平均轮长。

第六十二章用先服务后到达的带标记链证明离散 Burke 独立输出，核对槽初槽末边界。第六十三章将一步独立性逐站传递，得到时隙串联的乘积形、逆向路由和平均逗留时间。

第六十四章用空系统概率的更新式反求无限服务台忙期的变换和均值。第六十五章把平稳忙时的剩余长度写成几何随机和，证明二阶矩与幂律服务尾部如何传到忙期。

第六十六章推导 GI/M/1 的内根、到达几何队长和日历时点的奖励分布。第六十七章比较到达间隔的 Laplace 排序，证明有限二阶矩与 Pareto 间隔的两个重流量尺度。
