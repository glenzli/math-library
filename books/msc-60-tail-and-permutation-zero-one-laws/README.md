# 尾事件与对称事件的零一律

删掉开头若干轮读数，有些关于无限序列的判断保持原样。另一些判断对调换有限个位置不变，却会随其中某个读数的取值改变。两种不变性各有自己的零一律，证明也分别用到尾部独立和把有限窗口复制到不相交的位置。

本册讨论 MSC2020 的 60F20，比较 Kolmogorov 尾部零一律与 Hewitt–Savage 零一律。[MSC2020，第 160 页](https://msc2020.org/MSC_2020.pdf#page=160)

## 正文

1. [尾部还记得开头的读数吗](01_tail_sigma_fields_and_kolmogorov_law.md)。用有限窗口近似证明独立序列的尾事件概率为零或一，并刻画尾可测随机量。
2. [有限置换不改变哪些长期判断](02_permutation_invariance_and_hewitt_savage.md)。把有限窗口搬到独立位置，证明对有限置换不变的事件的零一律，并给出两种不变性的区分例。

[习题解答](SOLUTIONS.md)与两章各五题配对。

## 先修与接续

读者需要 $\sigma$-代数、独立性、单调极限和实数数列的上下极限。可先读事件无限多次发生的基础章节，再接读无限可交换序列的反向鞅。[Borel–Cantelli 引理](https://github.com/glenzli/math-library/blob/c6a2c1aed2c8bf5097b044be455a2c4dc91a7abb/books/probability-and-statistics/45_borel_cantelli_and_second_moment_recurrence.md) · [反向鞅与可交换频率](https://github.com/glenzli/math-library/blob/c6a2c1aed2c8bf5097b044be455a2c4dc91a7abb/books/martingale-theory/15_reverse_martingales_and_exchangeable_frequencies.md)

进一步可研究独立配置的平移不变事件、可交换模型中的非平凡不变信息，以及条件独立模型上的条件零一结论。第二种零一律的原始来源可参阅 Hewitt 与 Savage 对乘积空间对称测度的研究。[Hewitt 与 Savage，1955](https://doi.org/10.2307/1992999)
