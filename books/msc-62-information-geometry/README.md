# 有限统计模型的信息几何

给一个罕见读数增加同样多的概率，比给一个常见读数增加概率更容易改变相对似然。费舍尔信息把这种区别写成随概率律变化的内积。本册先在有限正概率模型中计算由这个内积决定的距离，再用指数族的对数配分函数处理矩匹配与相对熵投影。

先修为有限概率、内积、微分和凸函数。关于似然斜率的统计含义，可先读[似然、费舍尔信息与估计下界](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/12_likelihood_fisher_information_and_estimation.md)。本册对应 [MSC2020 62B11](https://journals.imist.ma/images/mjpaa/MSC2020.pdf#page=164)。

## 正文

1. [概率开平方以后，距离怎样计算](01_fisher_metric_and_square_root_sphere.md)。由似然和局部相对熵得到内积，证明正概率单纯形的精确 Fisher 距离。
2. [怎样把一份概率律投影到指数族](02_exponential_family_and_moment_projection.md)。推导指数族中的信息矩阵与两点相对熵，给出有限矩空间内投影存在及唯一性的条件。

[习题解答](SOLUTIONS.md)

## 阅读路线

首两章分别建立距离与投影。后续可比较混合坐标和自然坐标下的两类曲线，研究统计模型的子流形，再讨论概率逼近边界或参数失去可识别性时，局部二次近似还能控制哪些量。
