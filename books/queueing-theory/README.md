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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第八章构造连续时间工作量，比较 Poisson 到达观察与时间观察；第九章讨论非抢占双类优先，第十章证明开放 Jackson 网络的乘积形式。第十一章从 M/G/1 的变换得到平稳重交通极限；第十二、十三章由反射映射处理一般到达的有限窗口扩散近似，再控制无限时段的最大值，证明一类一般到达的平稳指数极限。

第十四章用分枝表示证明忙期的变换和矩，第十五章对工作量的再生面积作平方账本，给出无需平稳变换的长期均值计算。第十六章分离一般到达的等待均值和闲置残差，第十七章用指数倾斜与越界余量刻画轻尾等待的真实衰减率。

第十八章从剩余服务与随机几何和证明重尾等待；第十九章比较多类到达份额、占用份额及条件越界的标签，证明各类逗留尾与共享等待尾等价。

第二十章用全局平衡建立固定任务数闭网络的乘积权重；第二十一章由到达观察与少一件网络的对应，递推平均队长、等待及瓶颈极限。

第二十二章用带标记 Poisson 区域求无限服务系统的占用边际、双点相关和年龄剩余律；第二十三章经有限 Erlang 阶段的全局平衡及路径逼近，证明损失系统的截断 Poisson 平稳律、唯一性与拒绝不敏感性。

第二十四章从队长反演证明单台的 Burke 输出定理，并区分过去与未来条件；第二十五章逐类核算 Jackson 反向路由，证明各站对外出口独立，内部反馈则可为混合 Poisson 计数。

第二十六章由分段流量和路径耦合证明等分服务的各类人数不敏感，分出剩余工时与平均逗留。第二十七章跟随抢占续做的标记任务，求出净服务时钟、逗留变换及两道分母。

第二十八章从 Erlang C、Poisson 局部概率和指数条件等待推出多台系统的平方根配员及稳态两侧。第二十九章由到达与完成时钟证明 Halfin–Whitt 扩散，再用有限系统的稳态极限验证分段密度。
