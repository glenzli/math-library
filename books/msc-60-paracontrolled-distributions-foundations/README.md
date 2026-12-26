# 副受控分布基础

两条频率很高的波相乘，结果可能含有常数。若两个输入各自在相应的分布空间里趋向零，这个常数仍可能留下来。副受控方法先按频率区分哪些乘积已有定义，再把缺失的那部分作为附加数据。本书用圆周上的 Fourier 系数做出这一拆分，并计算带有限频带控制系数的增强乘积。

本书对应 MSC2020 的 60L40。读者需要 Fourier 级数、分布配对和绝对收敛级数的基础。《傅里叶与调和分析》可供对照的先修是[第十三章的副乘积](https://github.com/glenzli/math-library/blob/392a8a31f92d84cba8a68a8c55b1b769615bc5d6/books/fourier-and-harmonic-analysis/13_paraproducts_and_tame_sobolev_estimates.md)、[第三十二章的频带与 Besov 范数](https://github.com/glenzli/math-library/blob/392a8a31f92d84cba8a68a8c55b1b769615bc5d6/books/fourier-and-harmonic-analysis/32_besov_frequency_bands_and_first_difference_norms.md)和[第三十三章的临界乘积](https://github.com/glenzli/math-library/blob/392a8a31f92d84cba8a68a8c55b1b769615bc5d6/books/fourier-and-harmonic-analysis/33_besov_critical_embeddings_and_product_bounds.md)。《正则结构基础》用局部模型和重构处理相关问题。[《正则结构基础》第二章](https://github.com/glenzli/math-library/blob/392a8a31f92d84cba8a68a8c55b1b769615bc5d6/books/msc-60-regularity-structures-foundations/02_modelled_distributions_and_reconstruction.md)

## 正文

1. [第一章　低频怎样调制高频，共振怎样落回常数](01_frequency_pairs_and_resonance.md)
2. [第二章　带增强数据的受控乘积](02_enhanced_resonance_and_controlled_products.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 后续阅读路线

3. 光滑 Littlewood–Paley 投影。由 Fourier 绝对和转向通常的 Hölder–Besov 估计。
4. 一般控制系数。证明粗糙系数时所需的交换子估计，明确控制余项的正则性。
5. 平滑核和副线性化。建立与线性解算子相容的估计，并处理非线性系数。
6. 随机增强。说明何种平滑逼近需要减去常数，分别证明随机数据的收敛与解映射的连续性。
7. 方程中的不动点。给出函数空间、初值、局部解与延拓所需的条件。

## 参考阅读

原论文的第 2 节发展副受控演算，第 5 节处理抛物 Anderson 型方程。本书的证明采用逐带 Fourier 绝对和，并将控制系数限定为固定有限频带。一般粗糙系数或随机偏微分方程的结论在本册首两章之后另行处理。[Massimiliano Gubinelli、Peter Imkeller 与 Nicolas Perkowski, Paracontrolled distributions and singular PDEs, 2015](https://doi.org/10.1017/fmp.2015.2)
