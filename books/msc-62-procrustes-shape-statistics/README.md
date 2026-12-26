# 标志点形状的 Procrustes 统计

两次拍摄同一组三个标志点，整体位置、尺度和朝向都可能改变。若要比较几何形状，应先把这些改动从比较中消去，再决定一批形状的代表可以怎样计算。本册使用成对标记的有限点集，证明保向 Procrustes 对齐以及形状均值的估计。

对应 MSC2020 的 62R30。这里的形状是一组匹配标志点在平移、正比例缩放与旋转下的等价类。[MSC2020，第 168 页](https://msc2020.org/MSC_2020.pdf#page=168)

## 正文

1. [对齐两组标志点以后，怎样量它们的形状差](01_centering_and_proper_procrustes_alignment.md)。构造中心化的单位代表，证明形状距离的度量性质并计算最优旋转。
2. [先对齐再平均，可以得到什么样的代表](02_aligned_shape_means_and_descent.md)。把形状均值写成联合对齐问题，推导交替下降并给出均值不唯一的例子。

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 先修与接续

需要实矩阵的内积与奇异值分解、正交矩阵和紧集上的极值。可先从已有的样本主成分与度量空间均值复习矩阵和均值的两方面知识。[样本主成分](https://github.com/glenzli/math-library/blob/dbd3fc24d3539ad6d4e606b4d6ed185117169103/books/multivariate-statistics/03_principal_components_sample.md) · [度量空间的 Fréchet 均值](https://github.com/glenzli/math-library/blob/dbd3fc24d3539ad6d4e606b4d6ed185117169103/books/msc-62-statistics-in-metric-spaces/01_frechet_means_and_examples.md)

后续可以研究形状空间的局部坐标、不同度量下的均值和主方向，以及缺失标志点时的统计模型。经典形状统计的模型及对齐方法可参阅 Goodall 的论文。[Goodall（1991），Procrustes Methods in the Statistical Analysis of Shape](https://doi.org/10.1111/j.2517-6161.1991.tb01825.x)
