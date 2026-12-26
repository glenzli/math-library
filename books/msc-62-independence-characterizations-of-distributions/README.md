# 由独立性刻画正态与 Gamma 分布

有些分布经过变量变换后，原本看似相关的两个量会变成独立的。本册反过来问哪些输入分布允许这样的独立性，分别证明有限二阶矩下的和差刻画，以及处处为正的光滑密度下的和与比例刻画。

## 正文

1. [第一章　和与差同时独立时，原变量是什么分布](01_independent_sum_and_difference.md)。从特征函数的乘积等式得出局部二次对数，再用倍增把它延拓到整条实轴。
2. [第二章　总和与份额独立时，原密度是什么形状](02_independent_sum_and_proportion.md)。用换元、连续的乘积恒等式和微分方程刻画同速率 Gamma 密度。

[习题解答](SOLUTIONS.md)

## 先修与接续

第一章需要支配收敛、特征函数和正态分布的特征函数。第二章需要二维密度换元、Fubini 定理及 Gamma 函数积分。[《概率论与数理统计》第九章](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/probability-and-statistics/09_characteristic_functions_and_moments.md) · [特征函数唯一性](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/probability-and-statistics/10_de_moivre_laplace_from_characteristic_functions.md#L18)

本册属于 MSC 62E10 的统计分布刻画。第二章的正向分解也可作为独立 Gamma 变量归一化的先修。[MSC2020 分类表](https://files.sciengine.com/gridfs/1628689295520825344/MSC2020-MathematicalReviewsandzbMATH.pdf#page=112) · [Kac（1939），On a Characterization of the Normal Distribution](https://doi.org/10.2307/2371328) · [Lukacs（1955），A Characterization of the Gamma Distribution](https://doi.org/10.1214/aoms/1177728549)
