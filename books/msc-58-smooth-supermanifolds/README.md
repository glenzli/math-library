# 光滑超流形

在光滑超坐标中，普通实数给出底点，奇变量的乘积还能给偶坐标带来幂零位移。本书从 Grassmann 外代数出发，说明如何在局部结构层中计算这些位移、把光滑函数代入幂零参数，并在有限 Grassmann 代数的测试点上验证一个超坐标变换。

先修包括实向量空间、张量积、光滑函数与多元 Taylor 公式、层及茎的基本定义。关于楔积可参看《外微分学》的[第一章](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/exterior-calculus/01_exterior_calculus_foundations.md)。

## 目录

1. [奇变量与光滑函数怎样同处一层](01_grassmann_algebras_and_smooth_superdomains.md)构造实 Grassmann 代数与局部光滑超域，证明增广、茎中的单位判据及有限 Taylor 代入。
2. [在 Grassmann 测试点上换超坐标](02_grassmann_points_and_coordinate_changes.md)定义有限测试点与代入的自然性，构造局部坐标数据的拉回，验证含奇双线性偶位移的双向坐标变换。

[习题解答](SOLUTIONS.md)

## 后续阅读

首单元集中在实光滑局部模型，以及明确给出的坐标数据如何作用于有限 Grassmann 代数。随后可以研究局部模型如何在重叠处粘合，以及哪些测试点上的自然变换能恢复全局超流形态射。一般超流形的局部态射与函数点用语可对照 Deligne 与 Morgan 的 *Notes on Supersymmetry (following Joseph Bernstein)*，收于 *Quantum Fields and Strings: A Course for Mathematicians* 第 1 卷（AMS，1999），§§1–2。[文献目录](https://publications.ias.edu/deligne/paper/2498) · [章节全文](https://ncatlab.org/nlab/files/DeligneMorgan-NotesOnSusy.pdf)

本册对应 MSC2020 的 58A50（超流形与分次流形）。[MSC2020 分类表，第 155 页](https://msc2020.org/MSC_2020.pdf#page=155)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
