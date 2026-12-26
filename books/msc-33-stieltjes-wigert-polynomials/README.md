# Stieltjes–Wigert 多项式与对数正态矩

对数正态测度的矩会把正交条件变成一组几何排列的零点。借此可以直接算出首一 Stieltjes–Wigert 多项式、范数和三项递推。随后以连续振荡和离散格点构造两类具有相同矩的概率，辨认这些多项式保留了测度的哪些信息。

## 正文

1. [对数正态矩怎样变成一串几何零点](01_lognormal_moments_and_monic_polynomials.md)。从高斯配方出发求矩、正交多项式、首一归一化、范数与零点。
2. [为什么全部矩也可能认不出原来的测度](02_distinct_measures_with_the_same_moments.md)。构造连续同矩族和几何格点上的同矩概率，证明多项式张成空间的不稠密性。

每章五道配对题，见[习题解答](SOLUTIONS.md)。

## 先修与出处

读者需要正态积分、实多项式与有限维内积。正文使用的正态权重采用方差 $\log(1/q)$ 的中心口径，第一章给出与 NIST 常用 $S_n(x;q)$ 之间的变量缩放及首一因子。[NIST DLMF Stieltjes–Wigert 多项式](https://dlmf.nist.gov/18.27.vi)

主题属于 MSC2020 的基本正交多项式 33D45。第二章给出矩不确定性的具体实例。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=82)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
