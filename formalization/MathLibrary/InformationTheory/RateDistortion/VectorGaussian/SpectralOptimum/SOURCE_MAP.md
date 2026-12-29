# 任意高斯协方差的反向注水

来源固定于 Git `37c3c1b29ead8fc126872ee508b73188422f7a03` 的《信息论》第十六章定理 16.1 和习题 16.2 的配答。

[SpectralGaussian](SpectralGaussian.lean) 使用 Mathlib 的多元高斯和半正定矩阵谱定理建立正交变换，并把已核验的独立高斯曲线传回原坐标。[BackwardRealization](BackwardRealization.lean) 显式给出达到该曲线的联合律，核对旋转后残差与重建的乘积律。[CovarianceExample](CovarianceExample.lean) 实现习题指定的两个协方差和实际最优重建。

- [教材原文](../../../../../../books/information-theory/16_vector_gaussian_reverse_water_filling_and_operational_coding.md)
- [配对题解](../../../../../../books/information-theory/SOLUTIONS.md#第十六章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../../source-anchors/book-information-theory/40-vector-gaussian-spectral-optimum.md)
