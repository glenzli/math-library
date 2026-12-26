# 仿射环面簇的正规化

整数指数先用有限多个生成元相加，才得到坐标环中实际出现的单项式。把系数放宽为非负实数后，得到一个锥，其中可能有本来缺失的格点。本书证明哪些格点能够补进来、为什么只需有限组模生成元，以及为何任意满足首一方程的分式都由补齐后的单项式组成。

先修为有限维线性代数、整数格、分式域、多项式环与仿射概形。《双有理几何》的尖点与循环商曲面给出两个具体入口。 [曲线的正规化与半群缺口](https://github.com/glenzli/math-library/blob/fe4e5ff4866d03bacbcb7680db1eba3b1a9b16ca/books/birational-geometry/12_curve_normalization_conductor_and_semigroup_gaps.md) · [循环商曲面的对偶格与锥](https://github.com/glenzli/math-library/blob/fe4e5ff4866d03bacbcb7680db1eba3b1a9b16ca/books/birational-geometry/26_cyclic_surface_quotients_and_hirzebruch_jung_fans.md)

## 正文

1. [从指数半群到锥中的格点](01_semigroup_saturation_and_lattice_cones.md)证明饱和等于在生成格内取锥的格点，用半开有界集合得到有限余项。
2. [正规化如何补齐单项式](02_integral_closure_and_weight_separation.md)识别公共分式域，用最小权重逐项排除锥外指数，并计算一个有内点缺口的二维例子。

[习题解答](SOLUTIONS.md)

## 后续阅读

本单元处理任意域上的有限生成仿射单项式环。进一步可考察正规仿射环面图的局部化怎样随锥的面变化，以及这些图如何沿共同的开集拼成扇对应的簇。本册对应 MSC2020 14M25。 [MSC2020 第 38 页](https://msc2020.org/MSC_2020.pdf#page=38) · [Cox–Little–Schenck，§1.3，命题 1.3.8](https://pi.math.cornell.edu/~tsh/cornell-only/cox-little-schenck-toric.pdf#page=61)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
