# 局部平稳时间序列

一台设备白天和夜间可能有不同的波动水平，前一刻对后一刻的影响也会缓慢改变。全日使用一个协方差会抹去这些差异。本册从系数随时间平滑变化的一阶自回归出发，证明怎样在短窗口内使用一条平稳序列，再算出窗口估计需要承担的偏差与方差。

本册对应时间序列及自相关的 MSC2020 62M10，模型限于统一稳定的一阶高斯自回归。[MSC2020，第 166 页](https://msc2020.org/MSC_2020.pdf#page=166)

## 正文

1. [在一个时刻固定递推系数](01_frozen_time_autoregression.md)。构造时变因果解及其平稳近似，证明均方误差界，计算局部协方差和谱。
2. [窗口多宽才能估计局部协方差](02_local_covariance_and_window_width.md)。分开估计的偏差和方差，分析窗口宽度，并从两个滞后量估计局部自回归系数。

[习题解答](SOLUTIONS.md)收录每章五道题的完整解答。

## 先修与接续

需要平稳一阶自回归、平方可积随机变量和有限维联合高斯。第一章重算平稳近似所需的协方差。[《时间序列分析》第三章](https://github.com/glenzli/math-library/blob/c22a115de4294790ab21ad77ef3615edcf21698b/books/time-series-analysis/03_ar1_covariance_impulse.md)

更一般的模型允许高阶自回归、时变谱和非线性递推，也可就窗口内的似然估计建立渐近分布。[Dahlhaus，《Locally Stationary Processes》](https://arxiv.org/abs/1109.4174)
