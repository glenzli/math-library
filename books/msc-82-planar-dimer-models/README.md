# 方格二聚体的精确计数与概率

用相邻成对的格点覆盖一个矩形，每个格点恰好属于一对。所有覆盖的数目可以写成一个行列式，但普通邻接矩阵的展开式会把一些铺法彼此抵消。给垂直边加入适当的相位以后，每种铺法在展开中获得相同的整体相位。这提供了一个同时适用于计数和概率的有限模型。

本册从交替回路证明行列式公式，用矩形上的离散正弦基求乘积，再通过改变指定边的权重推导占据概率。先修为有限图、行列式、复数与初等概率。

1. [怎样让行列式数出二聚体铺法](01_weighted_matching_determinant.md)
2. [矩形方格的正弦乘积公式](02_rectangular_sine_count.md)
3. [一条边被占据的概率怎样计算](03_inverse_matrix_edge_probabilities.md)

[习题解答](SOLUTIONS.md)

## 延伸阅读

本册是 MSC2020 82B20 的方格二聚体入口，也给出 82B23 所涉及的可精确求解平衡模型。 [MSC2020 分类表，第 201 页](https://msc2020.org/MSC_2020.pdf#page=201)

经典的方格二聚体计数可参阅 Kasteleyn 的论文。 [The Number of Dimer Arrangements on a Quadratic Lattice](https://doi.org/10.1016/0031-8914(61)90063-5)
