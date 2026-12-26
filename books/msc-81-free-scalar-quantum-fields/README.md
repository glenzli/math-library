# 自由标量量子场的数学

如果只知道一个欧氏时间高斯场的相关函数，怎样从中读出量子态的内积、能量和场算子？本书固定有限个严格正频率的实空间模态，从跨零时间的相关性开始，完整给出反射正性、Hilbert 空间重建以及与玻色 Fock 表示的等价。

读者需要实对称矩阵的谱分解、有限维高斯分布与初等 Hilbert 空间知识。空间模态数固定，欧氏时间连续，粒子占据数不设上界。书中证明的匹配覆盖固定模态数的有序多项式相关函数。将空间截断移除并恢复相对论时空性质，属于后续连续场论的问题。

## 正文

1. [什么样的高斯场能跨过时间反射面](01_euclidean_covariance_and_reflection_positivity.md)。由二次算子得到时间协方差，用零时间条件平均证明反射正性，并构造普通协方差正性成立却违反反射正性的例子。
2. [怎样从正时间观测得到状态和能量](02_reconstruction_and_euclidean_time_translations.md)。对零长度观测取商，构造自伴收缩半群，由线性观测读出一粒子频率。
3. [多项式里的次数怎样变成粒子数](03_boson_fock_space_and_field_operators.md)。用 Hermite 多项式匹配占据数基，构造场与正规序，核对全部有限有序时刻的多项式相关函数。

[习题解答](SOLUTIONS.md)

## 延伸阅读

- 正时间测试函数、反射正性与重建问题的原始公理框架，见第 3–4 节。[Osterwalder 与 Schrader，1973](https://doi.org/10.1007/BF01645738)
- 连续时空的重建所需的增长条件和修订定理，见第 IV 节。[Osterwalder 与 Schrader，1975](https://doi.org/10.1007/BF01608978)
- 自由标量场与欧氏高斯场之间的关系，以及协方差改变后对反射正性的重新检验，见第 II 节和定理 III.1。[Jaffe，2015，作者预印本 v3](https://arxiv.org/abs/1411.2964v3)

书稿采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可。
