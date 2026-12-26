# 列联表的对应分析

对应分析把一行里的计数变成轮廓，再用列质量来衡量轮廓差异。本书从这个 $\chi^2$ 距离出发，推导行列坐标、双向重心及逐格重构，说明少量坐标能保存哪些量，以及负格和低质量类别何时会影响解读。

本书对应 MSC2020 的 62H25。预备知识为列联表的边际与独立性、欧氏内积、正交投影和有限维谱定理。[《概率论与数理统计》第 16 章　列联表独立性](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/16_contingency_table_independence.md)、[《多元统计》第 3 章　样本主成分](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/multivariate-statistics/03_principal_components_sample.md)

## 正文

1. [第一章　把列联表的行轮廓画到同一个空间](01_profiles_chi_square_distance_and_inertia.md)
2. [第二章　用重心坐标还原格子里的关联](02_barycentric_coordinates_and_reconstruction.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 后续阅读路线

3. 补充行列与分析权重。把未参加定轴的新轮廓投影进去。
4. 低频格子与合并类别。通过质量和轮廓检验图形对分类变动的敏感性。
5. 抽样误差。区分总惯量的检验与坐标轴的不确定性。
6. 多重对应分析。把多变量的分类数据写入指示矩阵。
7. 受约束的表近似。比较平方误差截断与保持非负的拟合。

不同的坐标尺度、惯量和图形解读可以参阅 Greenacre 的原文。两章中的表均为人工构造，距离、重心与近似误差在书内证明。[Greenacre, Tying up the loose ends in simple correspondence analysis](https://repositori.upf.edu/bitstream/10230/1144/1/940.pdf)
