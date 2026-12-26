# Sobolev 容量与准连续代表

要求一个函数在某集合的开邻域上保持至少一单位高度，要付出的最小 Sobolev 能量定义该集合的容量。点的 Lebesgue 测度总为零，它的容量却会随可积指数改变。这个容量尺度还能控制一个 Sobolev 函数在哪里有连续的点值代表。

## 正文

1. [把一个集合托到高度一需要多少能量](01_sobolev_capacity_and_point_threshold.md)。证明非齐次 Sobolev 容量的外测度性质，并用径向截断及点值估计算出点容量的临界指数。
2. [去掉小容量的开集以后恢复连续性](02_quasicontinuity_and_representatives.md)。用光滑逼近构造准连续代表，证明其准处处唯一性，并建立容量控制的收敛。

[习题解答](SOLUTIONS.md)包括球的上下界、平面临界截断、一维点容量的精确值及逼近序列的容量尾界。

## 先修与范围

需要弱导数、$L^p$ 空间及 Lebesgue 积分。本册统一采用 $1<p<\infty$，并在整个 Euclidean 空间取非齐次 $W^{1,p}$ 能量，属于 MSC2020 31C40 的细性质入口。关于这一定义及其更广的性质，可参见 Kinnunen 讲义第四章。[MSC2020](https://msc2020.org/MSC_2020.pdf) · [Kinnunen 的 Sobolev 空间讲义](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
