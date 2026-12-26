# 平面流的 Lagrange 变形

跟踪一对相邻的流体质点，可以测出它们在哪个方向被拉开。流映射的微分把这类局部测量写成一个矩阵，并能同时给出面积变化和被动标量的梯度变化。本书在平面光滑速度场中建立这些公式，再用可手算的剪切流比较不同时间尺度上的伸长。

先修为常微分方程、多元微积分、矩阵特征值和奇异值。模型的时间、坐标均采用无量纲变量。

## 正文

1. [流映射的变分与有限时间伸长](01_flow_variation_and_finite_time_stretching.md)构造变形梯度，证明不可压流保持面积，并精确计算单剪切的最大伸长。
2. [被动标量的梯度与周期剪切](02_passive_gradients_and_periodic_shears.md)推导随流梯度公式，通过交替剪切计算长期速率和有界振荡的例子。

[习题解答](SOLUTIONS.md)

分类入口为 37N10。术语和更广的流体变形背景可参见 [Haller《Lagrangian Coherent Structures》](https://doi.org/10.1146/annurev-fluid-010313-141322)。[MSC 2020 分类](https://msc2020.de/MSC_2020.pdf#page=106)
