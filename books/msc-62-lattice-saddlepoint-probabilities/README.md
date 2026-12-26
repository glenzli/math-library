# 格点样本和的鞍点近似

对有限格点支撑的独立样本，指数倾斜把罕见的样本和搬到新分布的中心。第一章证明可在有限样本使用的均匀局部误差界，第二章用它计算整个格点尾的精确前因子，解释阈值取整引起的周期性变化。

第一章的非渐近分布近似对应 MSC2020 的 62E17。第二章的精确渐近与大偏差对应 62E20、60F10。预备知识包括矩母函数、复指数、基本积分和独立随机变量的方差。可先看从 Bernoulli 频数得到指数速率、以及条件树计数中使用的具体 Fourier 方法。[《信息论》第 4 章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/information-theory/04_relative_entropy_and_empirical_deviations.md)、[《分枝过程》第 37 章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/branching-processes/37_conditioned_tree_degree_count_gaussian_projection.md)

## 正文

1. [第一章　把罕见的格点搬到新分布的中心](01_tilted_lattice_local_normal_bound.md)
2. [第二章　右尾是一串带几何权重的格点](02_exact_lattice_tails_and_threshold_rounding.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 后续阅读路线

3. 更高阶的局部误差。比较偏度项与格点修正的数量级。
4. 阈值靠近原均值时的过渡。其中倾斜趋于零，尾和的有效长度随样本量变化。
5. 具有矩母函数的无界支撑。用矩控制替换有限直径的估计。
6. 非格点版本。追踪窗口概率与连续尾概率中不同的前因子。
7. 多维格点和。研究协方差、格点基本体积以及多个阈值方向。

样本均值的精确大偏差可参阅 Bahadur 与 Ranga Rao 的原文。本书前两章在有限格点支撑内逐步证明局部误差和精确尾式。[Bahadur 与 Ranga Rao（1960）](https://doi.org/10.1214/aoms/1177705674)
