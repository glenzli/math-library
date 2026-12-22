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

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第九、十章把离散转移接到连续时间的跳跃过程，处理等待时间、转移概率、可控的数值误差与平稳收敛。第十一章从杀死生成元得到首次到达、占用时间及折现出口核；第十二章推导 Dynkin 鞅、停止恒等式和平方补偿。

第十三章用有限杀死半群的主特征向量区分生存速率与条件状态比例，第十四章从远期生存条件推导 Doob 变换，并比较截止处与长轨迹内部的分布。
