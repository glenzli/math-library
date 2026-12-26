# 全正矩阵与变号递减

当矩阵的行、列都有固定顺序时，要求所有子式非负会把这种顺序一路传到矩阵乘法和向量的符号。本书从有序子式出发，构造全正矩阵，再证明全非负矩阵不能增加向量的变号次数。MSC2020 入口为 15B48。

先修：行列式的多线性、矩阵的秩与列空间，以及一元实函数的 Rolle 定理。

1. [有序子式与全非负矩阵的乘积](01_ordered_minors_and_products.md)。用 Cauchy–Binet 公式把乘积中的一个子式拆成同号项。
2. [广义 Vandermonde 矩阵与严格子式](02_generalized_vandermonde_and_smoothing.md)。从正根的个数推出子式的符号，并构造趋于单位阵的全正矩阵。
3. [从列的符号块证明变号递减](03_variation_diminution.md)。用带符号的余子式排除输出中的长交错序列，并处理矩阵秩亏和输出零项。

[习题解答](SOLUTIONS.md)

## 延伸阅读

- Fomin 与 Zelevinsky 的导论介绍全正判别和参数化，并在开头说明与变号递减的联系。[Total Positivity: Tests and Parametrizations](https://arxiv.org/abs/math/9912128)
- Fallat 与 Johnson 第三章讨论判别切入点，第四章系统讨论符号变差和全非负线性变换。[Totally Nonnegative Matrices](https://academic.oup.com/princeton-scholarship-online/book/37322)
