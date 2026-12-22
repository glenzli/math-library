# 有限体积法的数学

从一维通量守恒与局部黎曼题入手，建立单调格式的误差、总变差和离散熵估计。

当前版本为扩写中的阶段稿。

## 正文

1. [一维守恒流量与迎风单元更新](01_introduction_to_finite_volume_mathematics.md)
2. [有激波时怎样从小黎曼题取通量](02_godunov_scalar_flux.md)
3. [两组单元初值之间的误差为何不会放大](03_monotone_scalar_flux_contraction.md)
4. [为什么总变差不会因单调推进而增大](04_finite_volume_tv_and_translates.md)
5. [单调通量如何传递离散熵](05_discrete_entropy_inequality.md)
6. [从单元平均到周期熵解](06_compactness_and_entropy_convergence.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第六章把变差、时间估计与熵条件接起来，证明周期问题上的收敛。有限区间上的流入边界与高分辨率重构需另行讨论。
