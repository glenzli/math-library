# 在线凸优化

本书从具体例子进入在线凸优化，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [逐轮选择中的投影更新与后悔界](01_introduction_to_online_convex_optimization.md)
2. [多个预测意见怎样用乘法重分权重](02_regret_multiplicative_weights.md)
3. [每轮损失有曲率时后悔量为何只按对数增长](03_logarithmic_regret_strong_convex.md)
4. [为什么预测概率的对数损失能给常数级比较界](04_expert_mixability_log_loss.md)
5. [不用对数损失，专家集成还能只付一笔初始代价吗](05_brier_loss_exp_concave_aggregation.md)
6. [镜像下降：不必总拿欧氏距离量一步](06_bregman_mirror_descent.md)
7. [让每个坐标按自己的梯度历史走](07_adaptive_diagonal_gradient_bounds.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章用 Bregman 散度统一欧氏投影与负熵更新，允许一般凸损失；第七章把步幅交给逐坐标梯度平方和，区分实际损失与证明上界。后续可研究未知轮数的参数选择、动态比较点及乐观更新。
