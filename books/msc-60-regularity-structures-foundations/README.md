# 正则结构基础

描述一个点附近的函数，可以先列局部符号，再说明这些符号在实空间里代表什么。换一个基点时，符号系数必须按一定规则变换。正则结构把这些条件写成分次空间、结构群和模型。以热方程常见的时间与空间尺度为例，局部展开的次数应由缩放决定。这样选出的次数既约束基点变换，也约束最后能拼出怎样的分布。

本书对应 MSC2020 的 60L30（正则结构）。阅读前两章需要多元 Taylor 公式与实分析基础。测试函数、分布及平滑的一般背景可见《泛函分析》的[第七十五章](https://github.com/glenzli/math-library/blob/63d98ff430ece275884dfeb1864a32fa397cccb0/books/functional-analysis/75_distributions_test_functions_and_jump_derivatives.md)和[第七十六章](https://github.com/glenzli/math-library/blob/63d98ff430ece275884dfeb1864a32fa397cccb0/books/functional-analysis/76_distribution_mollification_and_point_support.md)。

## 正文

1. [第一章　局部展开怎样换基点](01_polynomial_models_and_scaling.md)
2. [第二章　怎样从相容的局部模型读出分布](02_modelled_distributions_and_reconstruction.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 后续阅读路线

3. 负同质符号。用缩放测试辨认负正则性的分布，并构造带负次数的具体模型。
4. 一般模型的重构。将局部模型在尺度之间比较，用多尺度分解完成存在性与稳定性估计。
5. 乘积与光滑复合。说明抽象乘积的代数相容性及重构乘积成立的正则性条件。
6. 核平滑与抽象积分。加入积分符号和换基点时的多项式修正，建立局部 Schauder 估计。
7. 随机模型与重整化。区分平滑噪声给出的模型、发散的乘积和修正后模型的收敛。
8. 一个奇异随机方程。明确模型收敛、局部不动点和解收敛各自需要的假设。

## 参考阅读

前两章在书内证明多项式模型的估计、多项式情形的重构存在性和正指数下的唯一性。一般模型的重构存在性可对照原论文的定理 3.10。本书当前的证明只用上面明示的局部条件。[Martin Hairer, A theory of regularity structures, Inventiones Mathematicae 198 (2014), 269–504](https://doi.org/10.1007/s00222-014-0505-4)

入门讲义的第 2 节介绍模型与重构，第 3 节接着给出多项式结构等实例。[Martin Hairer, Introduction to Regularity Structures](https://arxiv.org/abs/1401.3014)
