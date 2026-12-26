# Banach 空间上的全纯映射与切片检验

一个映射的输入可以是一整列变量，输出也可以是一整列函数值。沿每条复直线分别得到一个全纯函数，还不够自动保证所有小扰动有统一的线性近似。本册先让输出为 Banach 空间、输入只有一个复变量，说明连续线性泛函的读数就能恢复范数意义的 Cauchy 展开；再允许输入也是 Banach 空间，说明局部范数有界怎样把逐条直线的展开拼成同一套连续多项式。

1. [标量读数何时决定范数意义的 Cauchy 展开](01_scalar_probes_and_banach_valued_cauchy.md)
2. [逐条直线全纯，何时能得到整个球上的 Taylor 展开](02_holomorphic_slices_and_norm_taylor_series.md)

[习题解答](SOLUTIONS.md)

先修知识为单复变 Cauchy 公式、复 Hahn–Banach 范数公式与[一致有界原理](https://github.com/glenzli/math-library/blob/d6a6ffaca01b40de390cdb77c45badd0a67a81fa/books/functional-analysis/07_baire_category_and_uniform_boundedness.md)。相较于 [实 Banach 空间的 Fréchet 微分](https://github.com/glenzli/math-library/blob/d6a6ffaca01b40de390cdb77c45badd0a67a81fa/books/msc-58-banach-manifolds/01_frechet_calculus_and_tangents.md)，本册讨论的是复切片条件、任意阶 Taylor 多项式，以及局部有界性不能省去的情形。对应 [MSC 2020 的 32K12](https://msc2020.org/MSC_2020.pdf#page=78)。

书稿采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可。
