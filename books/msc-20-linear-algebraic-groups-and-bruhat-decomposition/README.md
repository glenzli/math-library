# 线性代数群与 Bruhat 分解

矩阵群的一条零格条件可以同时说明乘法、方程与不变子空间。本书从上三角矩阵出发，证明代数闭域上的连通可解线性代数群都能同时上三角化。接着用整数的相交维数表，判断两条完整旗在同一个向量空间中处于何种相对位置。

先修是矩阵乘法、行列式、特征空间、商向量空间，以及群的陪集、正规子群和可解性初步。第一章从多项式零点介绍 Zariski 拓扑。前两章处理代数闭域上由 Zariski 闭矩阵子群给出的 $k$ 点，第三章的消元、相对旗和坐标先在任意域上证明，再取代数闭域讨论开稠密格。

## 正文

1. [Zariski 闭矩阵群与上三角群](01_zariski_closed_matrix_groups.md)
2. [Lie–Kolchin 定理与 Borel 子群](02_lie_kolchin_and_borel_subgroups.md)
3. [Bruhat 分解与两条旗的相对位置](03_bruhat_decomposition_and_relative_flags.md)

[习题解答](SOLUTIONS.md)

本册属于 MSC2020 的 20G15，选取一般线性群及其子群的入门部分。[MSC2020 分类原表](https://msc2020.org/MSC_2020.pdf#page=60)

## 参考阅读

- Milne 的《Algebraic Groups》（2022 校订本）定理 16.30 给出群概形框架下的 Lie–Kolchin 定理，可对照第二章的共同特征空间论证。[定理 16.30](https://www.jmilne.org/math/Books/iAG2022.pdf#page=346)
- 同书第 21 章 h 节研究分裂约化群的 Bruhat 分解，例 21.83 讨论 $GL_n$ 双旗的相对位置。[例 21.83](https://www.jmilne.org/math/Books/iAG2022.pdf#page=462)
