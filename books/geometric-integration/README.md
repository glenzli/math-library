# 几何数值积分

先处理一个可完全计算的例子，再建立几何数值积分的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [单摆线性化中的辛 Euler 方法](01_geometric_integration_foundations.md)
2. [蛙跳法的相位误差与可逆性](02_verlet_harmonic_oscillator.md)
3. [精确子流分裂与 Strang 二阶法](03_exact_flow_splitting_and_order.md)
4. [有限阶修正 Hamilton 量与长时能量误差](04_modified_hamiltonians_and_energy_drift.md)
5. [为什么四阶对称组合要有一段往回走](05_fourth_order_symmetric_composition.md)
6. [每步精确保能量，为什么仍可能不辛](06_discrete_gradient_energy_preservation.md)
7. [离散作用量、辛映射与离散动量](07_discrete_variational_integrators_and_momentum.md)
8. [完整约束与 RATTLE：同时修正位置和动量](08_holonomic_constraints_and_rattle.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第 3 章由子流拼接推导一阶、二阶及辛性；第 4 章通过有限阶修正量给出速度 Verlet 的条件性长时能量估计，并区分能量与相位误差。第 5 章给出二阶对称步的四阶三段组合，第 6 章用离散梯度得到另一种精确保能量而通常不辛的方法。第 7 章由离散作用量推出辛形式与动量守恒，第 8 章把它用到正则完整约束及 RATTLE。下一步可研究解析条件下的后向误差分析，或多阶段约束变分方法。
