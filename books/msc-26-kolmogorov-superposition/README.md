# Kolmogorov–Arnold 连续叠加定理

连续的多变量函数可以通过有限个一元连续函数及加法来精确表示。证明先用错位的盒覆盖区分输入，再用一元外函数逐次修正余差。区分输入的内函数预先固定，对不同的目标函数只需要更换外函数。

## 正文

1. [怎样让固定的一元内函数分开细盒](01_shifted_box_covers_and_fixed_inner_functions.md)。构造每点有足够多覆盖组的格子，用有限线性扰动为盒分配不同读数，再用 Baire 方法选择在任意细尺度可用的固定内函数。
2. [用一元外函数逐次消去余差](02_residual_contraction_and_exact_superposition.md)。把盒中心的值放到分离的读数区间，估计余差并证明外函数在全实线一致收敛，得到准确的叠加表示。

[习题解答](SOLUTIONS.md)包括边界点覆盖、读数分离的稳定性、一元插值及固定求和通道的限制。

## 先修与出处

需要有限维 Euclidean 空间、紧集上一致连续性和连续函数列的一致收敛。第一章给出所需的 Baire 论证。本册对应 MSC2020 26B40。Kolmogorov 于 1957 年发表多元连续函数叠加定理，现代的详细证明可参见 Dzhenzher 与 Skopenkov。[MSC2020](https://msc2020.org/MSC_2020.pdf) · [Kolmogorov 原论文](https://www.mathnet.ru/eng/dan22050) · [Dzhenzher 与 Skopenkov](https://arxiv.org/abs/2105.00408)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
