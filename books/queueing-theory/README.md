# 排队论

本书从具体例子进入排队论，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [单服务台的平稳队长](01_introduction_to_queueing_theory.md)
2. [在队人数怎样累计成等待时间](02_queue_little_identity.md)
3. [满员即拒绝会怎样改变队长与有效到达率](03_birth_death_capacity.md)
4. [多开一个窗口为什么不只是把服务速度加一](04_mmc_delay_probability.md)
5. [无等待排队与阻塞率](05_blocking_loss_queue.md)
6. [把等待时间写成过去净工作量的最大值](06_lindley_recursion_and_stationary_wait.md)
7. [平均服务时间相同，为什么有的队要等更久](07_mg1_waiting_laplace_transform.md)
8. [服务台在任意时刻还欠多少工时](08_continuous_workload_and_pasta.md)
9. [让一类工单先做，另外一类会等多久](09_nonpreemptive_priority_waiting.md)
10. [开放 Jackson 网络的乘积形式](10_open_jackson_network_product_form.md)
11. [M/G/1 的平稳重交通极限](11_mg1_stationary_heavy_traffic_limit.md)
12. [等待路径怎样反射成 Brownian 扩散](12_reflection_and_single_server_diffusion.md)
13. [让观察窗走到无穷：平稳等待的指数极限](13_stationary_heavy_traffic_via_suprema.md)
14. [一个订单开忙，为什么可能忙完一整串](14_mg1_busy_period_branching.md)
15. [忙期下方的面积，怎样给出长期平均工作量](15_workload_area_and_regeneration.md)
16. [少一点空闲或多一点波动，要多等多久](16_gigi1_kingman_and_idle_residual.md)
17. [极长等待的罕见程度由哪一段越界决定](17_exponential_tilting_and_waiting_overshoot.md)
18. [极长等待有时来自一件很慢的事](18_regular_variation_and_heavy_waiting_tails.md)
19. [少数到达的任务，何时会占据大部分漫长等待](19_marked_service_mixture_and_rare_wait_attribution.md)
20. [有限箱子不断循环，各工位还能写成乘积形式吗](20_closed_gordon_newell_product_form.md)
21. [到达者看到少一个任务的网络，怎样迭代求等待](21_closed_network_arrivals_mean_value_and_bottleneck.md)
22. [不用排队时，占用数为什么还有记忆](22_infinite_server_poisson_geometry.md)
23. [没有等待区的服务台，挡回比例取决于什么](23_erlang_loss_and_service_insensitivity.md)
24. [把排队录像倒放，为什么离开时刻成了 Poisson 流](24_burke_output_and_time_direction.md)
25. [开放网络的出口为什么还能各自随机](25_jackson_reversal_and_external_departures.md)

26. [所有人平分处理器，为什么人数只看平均工时](26_processor_sharing_and_residual_work.md)
27. [可以暂停再做时，谁真正挡在前面](27_preemptive_and_nonpreemptive_priorities.md)
28. [服务台多起来，留多少备用才不浪费](28_many_server_qed_staffing_and_stationary_delay.md)
29. [忙时像一段平路，空闲时才有拉回的漂移](29_halfin_whitt_diffusion_and_invariant_law.md)
30. [排队的人会放弃，怎样算眼前这一位等不等得及](30_erlang_a_stationarity_and_tagged_abandonment.md)
31. [大排队系统有了放弃，为什么排队常见却很少退出](31_erlang_a_qed_stationary_limit_and_abandonment_scale.md)
32. [排队速率随环境切换时，怎样判断系统还能清空](32_markov_modulated_single_server_stability.md)
33. [一层一层记停留时间，求随机环境队列的矩阵几何尾](33_queue_excursions_and_matrix_geometric_tails.md)
34. [清空后反复休假，等待为什么多一个余寿](34_repeated_vacations_and_equilibrium_residual_workload.md)
35. [每次只休一次，额外等待为何有零点质量](35_single_vacation_idle_atom_and_waiting_decomposition.md)
36. [一批同时来到，排得最长的是谁](36_batch_arrival_workload_and_typical_customer.md)
37. [同批工时彼此关联，批内怎样排序更快](37_correlated_batch_marks_and_intra_batch_order.md)
38. [每个新任务只看几条队伍，怎样写出整个系统的变化](38_shortest_of_sampled_queues_fluid_limit.md)
39. [多看一条队为何压低长尾，平稳极限又能不能直接读出来](39_shortest_of_choices_stationary_double_exponential_tail.md)
40. [有限候位的队列，多久才忘掉最初的人数](40_finite_buffer_eigenvalues_and_relaxation.md)
41. [接近满负载时，有限队列怎样变成两端反射](41_near_critical_finite_buffer_reflected_heat_kernel.md)
42. [队列停留时间的误差，怎样沿着每条边累加](42_queue_occupation_poisson_equation_and_exact_variance.md)
43. [人数波动和边界推力，可以用同一条积分来算](43_diffusive_occupation_variance_and_boundary_regulators.md)
44. [到达率不断变化时，无限服务系统会在什么时候达到最忙](44_nonstationary_infinite_server_occupancy_and_departures.md)
45. [随机环境不断切换，到达波动为什么不再只是 Poisson 噪声](45_cox_infinite_servers_and_telegraph_beta_poisson.md)
46. [共享多种资源的损失网络与乘积平稳律](46_multi_resource_loss_network_product_form_and_blocking.md)
47. [单资源多需求损失网络的递推与临界容量缩放](47_single_resource_loss_recursion_and_critical_scaling.md)
48. [并行队列共享到达时，为什么各条支路的等待不是独立的](48_fork_join_shared_arrivals_and_workload_dependence.md)
49. [共享到达的许多支路，最大工作量到底按什么尺度增长](49_quenched_workload_tail_and_many_parallel_queues.md)
50. [先来先服务队列的分布 Little 恒等式](50_fcfs_distributional_little_and_departure_counts.md)
51. [M/G/1 队长的复合几何表示与重交通极限](51_mg1_compound_geometric_occupancy_and_heavy_traffic.md)
52. [第五十二章　已知每份工时，为什么总是先做剩得最少的任务](52_srpt_pathwise_completion_and_flow_time.md)
53. [第五十三章　同一条队里，短任务要等多少剩余工时](53_mg1_srpt_threshold_workload_and_conditional_response.md)
54. [第五十四章　不能看队长时，异速服务器的任务该怎么分](54_static_poisson_routing_and_optimal_capacity_slack.md)
55. [第五十五章　相同的服务器放进一个队里，为什么等待会变短](55_pooled_queues_pathwise_domination_and_waiting_tails.md)
56. [第五十六章　每个时隙一起处理一批任务，空出来的名额要怎么算](56_slotted_bulk_service_stationary_boundary_pgf.md)
57. [第五十七章　偶尔积出一条很长的队，尾部由哪一个根决定](57_slotted_bulk_service_adjustment_root_and_exact_tail.md)
58. [第五十八章　忙期何时才结束：从首达路径算到精确尾部](58_mm1_busy_period_catalan_paths_and_bessel_tail.md)
59. [第五十九章　随机挑一个繁忙时刻，看到的忙期为什么长得多](59_length_biased_busy_period_and_heavy_traffic_duration_scale.md)
60. [第六十章　同一位服务员轮流看两队，关门服务和清空服务差在哪里](60_two_queue_polling_gated_and_exhaustive_offspring.md)
61. [第六十一章　轮询队列的稳态如何由过去各轮的移入拼成](61_polling_stationary_cycle_and_immigration_product.md)
62. [时隙里的服务先做、到达后记，何时输出仍是独立的](62_slotted_bernoulli_queue_and_discrete_burke.md)
63. [把时隙队列接成串，为什么各站在同一时刻仍可独立](63_slotted_tandem_product_form_and_reversed_route.md)
64. [第六十四章　无限服务台也有忙期：从空系统的概率反求忙期分布](64_infinite_server_busy_period_renewal_transform.md)
65. [第六十五章　在繁忙时刻望向未来：剩余忙期的几何和与长尾](65_infinite_server_busy_residual_geometric_sum_and_service_tail.md)
66. [第六十六章　不是泊松到达，为什么到达前的队长仍有几何分布](66_gim1_geometric_arrival_root_and_calendar_law.md)
67. [第六十七章　平均到达速度不变，间隔波动能让拥堵增长多少](67_gim1_arrival_variability_and_heavy_traffic_roots.md)
68. [第六十八章　共用一条队时，下一位要等多久](68_multiserver_fcfs_workload_recursion_and_stability.md)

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
