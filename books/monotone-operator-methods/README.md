# 单调算子与分裂方法

本书从具体例子进入单调算子与分裂方法，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [旋转型单调场中的外梯度校正](01_introduction_to_monotone_operator_methods.md)
2. [单调方程怎样改写成一次隐式更新](02_proximal_point_resolvents.md)
3. [近端一步究竟减少了多少凸目标](03_proximal_descent_convex.md)
4. [极大单调与 Minty 满射定理](04_minty_surjectivity.md)
5. [前向一步，后向一步](05_forward_backward_splitting.md)
6. [两个预解算子怎样合成一次分裂](06_douglas_rachford_splitting.md)
7. [子空间夹角决定分裂收敛速度](07_subspace_angles_and_relaxation.md)
8. [怎样把一个尖点磨平而不移动最小点](08_moreau_envelope_and_yosida_gradient.md)
9. [走完近端一步，剩下的那一段去了哪里](09_moreau_duality_and_polar_projections.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第二章把 Minty 满射用作经典输入，第四章给出完整证明并用它处理投影。第五章将显式梯度步和隐式预解步合在一起，证明固定步长下的收敛。第六章从两个预解构造 Douglas–Rachford 分裂，第七章计算子空间问题的精确收敛因子。第八章证明近端最低总价的光滑性，第九章算出共轭函数的互补近端点及极锥投影。
