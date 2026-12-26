# 代数 de Rham 上同调

有理微分形式在有限个给定点处可以有任意阶的极点。对穿孔直线而言，逐项求原函数会消去多项式项和高阶极点项，留下每个穿孔处的简单极点系数。把射影直线拆成两张仿射图时，同样的系数还能测出一个二次上同调类。本书从 Kähler 微分开始，把这两次计算连起来。

先修包括多项式环、局部化、仿射概形、层以及上链复形。射影直线两张标准图与普通 Čech 上同调的计算见《层论》第十章。仿射空间的代数 Poincaré 引理和单个穿孔的基本算例见《同调代数》第二十五章。 [《层论》第十章](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/sheaf-theory/10_affines_and_projective_line.md) · [《同调代数》第二十五章](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/homological-algebra/25_negative_periodic_cyclic_and_de_rham.md)

## 正文

1. [从万有导子到穿孔直线的留数](01_kahler_differentials_and_affine_residues.md)构造局部化上的微分，计算多个有理穿孔的留数及其与无穷远留数的关系。
2. [射影直线的二次类为何来自重叠处](02_projective_line_cech_de_rham.md)写出两张图的 Čech–de Rham 总复形，计算各次上同调，并追踪生成类在坐标交换和幂映射下的变化。

[习题解答](SOLUTIONS.md)

## 后续阅读

这两章提供 MSC2020 14F40 中的显式代数计算。计算主线采用特征零底域与在底域上分裂的穿孔，另有一题展示正特征现象。非有理穿孔、一般光滑曲线、高维 Hodge–de Rham 谱序列的退化及与解析 de Rham 上同调的比较属于后续专题。 [MSC2020 第 35 页](https://msc2020.org/MSC_2020.pdf#page=35) · [Stacks Project，第 50 章](https://stacks.math.columbia.edu/tag/0FK4)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
