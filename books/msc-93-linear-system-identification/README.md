# 怎样从有限数据辨识线性系统

一组记录能确定怎样的系统，要先问两件事。若每次更新的状态都能读到，记录是否张满了未知更新规则的定义域？若只看得见输入和输出，有限次脉冲读数又能确定多少个内部状态方向？

本书使用实有限维、离散时间、时不变线性模型。第一章在精确状态数据上证明秩判据，再分别检查过程残差和状态测量误差。第二章从无噪、零初态的脉冲读数求出一组确定的状态空间矩阵，并指出哪些坐标只确定到相似变换。读者需要线性映射、矩阵秩、正交投影和基本平方误差计算。

1. [看得见每次状态，记录要有多丰富才够](01_measured_state_data_and_rank.md) 从记录列的线性关系判断兼容性、唯一性和可见的扰动误差。
2. [看不见状态时，怎样从脉冲读数重建模型](02_impulse_data_and_shifted_hankel_realization.md) 用两张有限 Hankel 表恢复原状态矩阵的一个相似实现。

可达与可观测的入门、连续时间已知模型的 Hankel 算子，分别见《控制理论的数学基础》的[第一章](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/mathematical-control/01_linear_state_models_and_reachability.md)、[第二章](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/mathematical-control/02_output_and_finite_observation.md)和[第十三章](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/mathematical-control/13_input_output_hankel_and_balanced_realizations.md)。有限读数重建相近的代数结构，也见[加权自动机的 Hankel 实现](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/mathematical-computer-science/36_hankel_rank_and_minimal_weighted_realizations.md)。完整[习题解答](SOLUTIONS.md)与正文双向对应。
