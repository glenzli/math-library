# 群上的概率与随机游走

一个读数可以是刻度盘的角度、物体的姿态，也可以是把几件物品重新排序的操作。重复试验把读数逐次相乘，独立性由此变成一个可计算的运算。有限群上的和与圆周上的积分给出两种可以从头算清的模型。

先修为[有限概率空间](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/01_finite_probability_and_conditioning.md)、[有限马尔可夫链](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/stochastic-processes/01_stochastic_processes_foundations.md)和有限群的乘法。圆周章使用复指数、Lebesgue 积分的换元和有界收敛，以及[依分布收敛](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/08_distribution_functions_and_weak_convergence.md)中的连续测试函数观点，在圆周上重新写出所需定义。

## 正文

1. [有限群的卷积与不变概率](01_finite_convolution_and_invariance.md)
2. [圆周卷积的频率如何消失](02_circle_convolution_and_weak_limits.md)

[习题解答](SOLUTIONS.md)

## 阅读路线

卷积首先把独立增量、转移算子和不变概率接在一起。圆周章用连续函数的逼近把逐频率衰减提升为弱收敛，再用原子步长说明弱收敛与总变差的距离可以不同。由这两章出发，可依次学习有限交换群上的正交频率与混合速度、有限非交换群上的矩阵系数、紧群上的不变测度与连续表象，以及连续时间卷积半群。离开紧性后，不变概率是否存在和轨迹是否逃向远处是两个需要分别处理的问题。

本册给 MSC 60B 的代数结构上概率与卷积支线提供教材入口。Hilbert 空间值的随机量可接上[无限维概率](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/infinite-dimensional-probability/01_infinite_dimensional_probability_foundations.md)。
