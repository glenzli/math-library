# 算子值矩阵求和

当数列的每项都是一个向量，矩阵的系数也可以是算子。要判断这种求和是否传递原来的极限，需要分别看固定输入位置、常值输入以及整行对小扰动的放大。Hilbert 空间中的正交方向还提供一种现象，逐项范数的和可以很大，而整行作用仍有统一界。

## 正文

1. [怎样判断算子矩阵传递极限](01_row_group_norms_and_regularity.md)。用行范数和一致有界定理，证明有界算子矩阵在 $c(X)$ 上的保极限判据。
2. [正交方向怎样改变行范数与收敛](02_orthogonal_rows_and_weak_limits.md)。构造范数和无界但仍正则的行，区分收敛输入、任意有界输入以及弱输出极限。

每章五道配对习题，见[习题解答](SOLUTIONS.md)。

## 先修与出处

读者需要 Banach 空间、强算子收敛、完备性与一致有界定理。第一章使用一致有界定理，其证法可参阅同库《泛函分析》的相应章节。标量矩阵判据是 Silverman–Toeplitz 定理。本册证明有界算子情形，可与 Robinson 型更一般的算子矩阵定理对照。[Leonetti，Regular matrices of unbounded linear operators，定理 2.2](https://doi.org/10.1017/prm.2024.1)

本册属于 MSC2020 的抽象结构求和 40J05，同时使用矩阵求和 40C05。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=110)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
