# 外推与收敛加速

用不同步长计算同一个导数或积分，往往能看见误差以近似固定的比例缩小。独立产生的迭代序列也可能有这种规律。知道这种比例从哪里来，才能判断几个近似值能否组成一个更准确的结果，以及需要保留多少输入精度。

这三章从一个具体的误差展开出发。第一章用两个步长消去一项误差，第二章把这个构造放进插值表并推导 Romberg 积分，第三章处理只有观测序列而没有预设误差比率的情形。阅读需要实数极限、初等微积分及多项式的基本性质。各章的误差界写明采用的算术和输入误差模型。

1. [用两个步长消去主误差](01_richardson_and_error_expansions.md)
2. [从节点权重到 Romberg 表](02_extrapolation_tables_and_romberg.md)
3. [用三个序列项估计误差比率](03_aitken_delta_squared_and_degeneracy.md)

[习题解答](SOLUTIONS.md)

## 级数尾和

4. [正项和交错项的尾巴怎样估计](04_positive_and_alternating_series_tails.md)
5. [用端点导数与积分认证反幂尾和](05_euler_maclaurin_tail_certificates.md)
