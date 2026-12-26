# 有限状态搜索与启发式规划

一个只能沿走廊移动的小车要到指定房间。每一步可能花不同的时间，同一地点也可能经由几条路线抵达。怎样保存已知路线，才能在找到目标时知道手上的方案已经最省？如果先在简化地图上估计剩余距离，又怎样保证这个估计足够可靠？

本册以有限有向图表示给定的确定性动作和非负实数代价。读者需要了解有限集合、函数和数学归纳法。正文从零步路线、回路和不可达目标开始，随后证明 A\* 的终止性与最优性，最后用忘掉部分状态的方式构造启发函数。每章有五道习题，题解给出完整计算或证明。

1. [计划是一条带代价的路径](01_finite_state_paths_and_termination.md)
2. [什么时候可以取出目标并停机](02_astar_optimality_and_reopening.md)
3. [怎样从简化状态算出可靠的下界](03_abstraction_and_combining_lower_bounds.md)

[习题解答](SOLUTIONS.md)

## 进一步的搜索规则

4. [沿一条路线向下找，并逐轮放宽阈值](04_iterative_deepening_and_thresholds.md)
5. [把余下的估计加权后，计划最多贵多少](05_weighted_astar_and_quality_bounds.md)
