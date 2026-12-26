# Mikusiński 运算微积分

半轴卷积把积分写成乘法。当卷积能够消去非零因子时，就可以构造分式，给积分算子一个乘法逆元。初值会以标量项进入这个代数，常系数微分方程于是可用分式求解，再把分式还原为函数。

## 正文

1. [卷积什么时候允许作分母](01_convolution_domain_and_quotients.md)。在指数阶连续函数上证明卷积消去律，构造卷积分式和普通函数的嵌入。
2. [积分的逆怎样带出微分初值](02_initial_values_and_operational_solutions.md)。从卷积分式推出导数的初值公式，解一阶问题以及带重根和共振右端的二阶问题。

每章有五道配对习题，见[习题解答](SOLUTIONS.md)。

## 先修与出处

读者需要绝对收敛积分、卷积、等价关系和简单常系数微分方程。第一章把 Weierstrass 多项式逼近定理作为外部输入，并证明这里所需的 Laplace 唯一性。[MIT 18.100A 讲义，定理 282](https://ocw.mit.edu/courses/18-100a-real-analysis-fall-2020/mit18_100af20_lec_full.pdf#page=88)

经典 Mikusiński 演算从更广的连续函数卷积环出发，用 Titchmarsh 卷积定理得到消去律。本册采用指数阶连续函数，在这个范围内给出独立证明。[Encyclopedia of Mathematics 的运算微积分条目](https://encyclopediaofmath.org/wiki/Operational_calculus)

本册主题属于 MSC2020 的 44A40。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=115)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
