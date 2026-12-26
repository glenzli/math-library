# 一维应变梯度弹性的数学

普通的一维弹性杆以位移导数作为应变。如果能量还惩罚应变的空间变化，同样大小的拉伸集中在短区间时，就会产生不同的代价。增加这一项带来一个内部长度，也使端部的位移与应变各需要自己的条件。

本册在标量线弹性模型中推导弱形式和端部广义力，再用 Fourier 系数区分高低频响应，最后显式解一个夹住端部应变的杆，计算边界层与刚度。先修为实变积分、分部积分、Sobolev 空间初步与 Fourier 级数。

1. [应变梯度怎样改变变分方程和端部条件](01_variation_and_end_conditions.md)
2. [周期杆的高频响应和经典极限](02_periodic_fourier_response_and_limit.md)
3. [夹持端的边界层和轴向刚度](03_clamped_end_boundary_layers.md)

[习题解答](SOLUTIONS.md)

## 延伸阅读

本册是 MSC2020 74A30 非简单材料的一个一维数学例子。 [MSC2020 分类表，第 183 页](https://msc2020.org/MSC_2020.pdf#page=183)

三维线弹性中的第一应变梯度理论可参见 Mindlin 与 Eshel 的论文。 [On First Strain-Gradient Theories in Linear Elasticity](https://doi.org/10.1016/0020-7683(68)90036-X)
