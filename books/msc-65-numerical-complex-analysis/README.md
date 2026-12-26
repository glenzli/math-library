# 数值复分析

在圆周上计算几次函数值，可以近似一个复积分。有时还要从近似值确定一个整数，例如某个圆盘中有几个零点。这要求把样本误差与点之间的变化都算进去。前两章分别处理积分的截断误差和绕数的离散认证，第三章用对数导数把两个方法接到同一个零点问题上。

阅读需要复数的模、指数与辐角、实变量微积分和收敛的幂级数。书中以“局部可展开成收敛复幂级数”定义复解析性，使用幂级数在收敛圆盘内部的代数运算与逐项求导。本书给出实际使用的圆环系数公式、绕数公式和圆盘内的辐角原理，不要求预先掌握 Laurent 展开或留数定理。

1. [圆周积分怎样变成有限个复数的平均](01_annular_contour_quadrature.md)
2. [有限个样本何时能认证整个绕数](02_certified_sampled_winding.md)
3. [从围道上的读数得到零点数与位置](03_logarithmic_derivative_and_zero_localization.md)

[习题解答](SOLUTIONS.md)

## 局部认证与边值取样

4. [在小圆盘里认证复 Newton 迭代](04_certified_complex_newton_disks.md)
5. [从圆周样本认证圆盘内的调和值](05_certified_poisson_disk_sampling.md)

6. [用圆周样本计算导数时，采样半径该取多大](06_cauchy_differentiation_and_sample_radius.md)
