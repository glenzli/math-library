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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第八章构造连续时间工作量，比较 Poisson 到达观察与时间观察；第九章讨论非抢占双类优先，第十章证明开放 Jackson 网络的乘积形式。第十一章从 M/G/1 的变换得到平稳重交通极限；第十二、十三章由反射映射处理一般到达的有限窗口扩散近似，再控制无限时段的最大值，证明一类一般到达的平稳指数极限。

第十四章用分枝表示证明忙期的变换和矩，第十五章对工作量的再生面积作平方账本，给出无需平稳变换的长期均值计算。
