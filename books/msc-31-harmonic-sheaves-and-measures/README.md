# 调和层与公理势论

给一个区域的边界指定温度，在区域内部取一点，这个点的温度可能是边界温度的一份概率平均。若在内部放进一条新边界，能否先从新边界读取概率，再由这条边界读到原来的边界？只要局部调和性、正延拓与常数条件成立，这个合成规则就可以精确陈述。有限度量图则提供了一个能逐项验证这些条件的模型。

## 正文

1. [边界值的正延拓怎样给出概率核](01_regular_sets_and_harmonic_kernels.md)。定义调和层与正则开集，用 Riesz–Markov 表示构造调和测度，再证明嵌套正则开集的 Borel 概率核合成。
2. [在度量图上怎样验证调和公理](02_harmonic_sheaf_on_metric_graphs.md)。用边上的仿射函数和顶点通量平衡构造模型，证明正则开集基及连通域上的 Harnack 收敛。

[习题解答](SOLUTIONS.md)包含区间概率核、嵌套域、边界正则性、星形与有限网络的例子。

## 先修与出处

需要局部紧度量空间、相对拓扑及有限 Borel 测度。第一章调用紧度量空间上的 Riesz–Markov 表示，即每个实连续函数空间上的正线性泛函对应唯一有限非负 Radon 测度，可查《测度与积分》定理 13.6 `13_radon_measures_and_riesz_markov.md`。核的可测性使用同册引理 7.5 的 $\pi$–$\lambda$ 定理 `07_product_measures_and_tonelli.md`。第二章需要有限维二次型与边上的仿射函数。

本册取 MSC2020 31D05 的 Brelot 型公理势论入门范围。关于调和层、正则开集及单调收敛公理，参见 Constantinescu 与 Cornea, *On the axiomatic of harmonic functions I*, *Annales de l’Institut Fourier* 13 (1963), 373–388，开头的公理设置。[原论文](https://aif.centre-mersenne.org/articles/10.5802/aif.150/)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
