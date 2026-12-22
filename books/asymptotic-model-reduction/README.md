# 渐近模型降阶

本书从具体例子进入渐近模型降阶，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [小参数前的导数能直接删掉吗](01_introduction_to_asymptotic_model_reduction.md)
2. [内层和外层近似怎样在同一方程接合](02_matched_layer_model.md)
3. [周期振荡什么时候能用平均效应代替](03_averaging_periodic_forcing.md)
4. [快变量在追慢变量，慢变量也会被它推走](04_coupled_fast_relaxation.md)
5. [给慢图加一阶补偿，能省下一阶误差吗](05_first_order_slow_graph_correction.md)
6. [快变化不止一个方向，怎样保证它们都跟得上](06_vector_fast_relaxation_and_lyapunov_metrics.md)
7. [初始层怎样挪动慢运动的起点](07_initial_layer_shift_and_composite_error.md)
8. [折叠分支：慢跟踪何时失去统一尺度](08_fold_branches_and_critical_tracking.md)
9. [动态折叠：平衡消失之后还要等多久](09_dynamic_fold_riccati_delay.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章用共同正定度量给出多维快变量的跟踪界；第七章把初始层的推动量写进修正慢初值。

第八章在静态折叠找出恢复率与临界尺度，第九章由 Riccati 方程刻画动态离开延迟。后续可研究含高阶项的通用折叠、匹配误差和多快变量的临界情形。
