# 第二章　什么条件下能唯一找回薄层，什么条件下会有等效源

如果薄层深度已经给定，每一个外部 Fourier 系数都可以除以一个非零数，得到源的系数。但这个数随波数指数衰减，低振幅的观测误差也可能对应很大的密度误差。如果深度也未知，困难更进一步：两个不同的埋藏深度可以有完全相同的外部场。本章把定深反算的稳定性与变深源的唯一性分别用具体模式检验。

## 2.1　定深单层的逆只在指定的数据空间上有定义

沿用[第一章](01_periodic_mass_sheet_and_upward_continuation.md)的零平均 Fourier 空间与归一化数据，记 $y=y(0)$。对固定 $d>0$，正向方程是 $y=A_d\sigma$。

**命题 2.1（定深单层的像空间与反算）。** 映射 $A_d:L^2_0\to L^2_0$ 单射，并且

$$
y\in\operatorname{Ran}(A_d)
\quad\Longleftrightarrow\quad
\sum_{k\ne0} e^{2dq_k}|\widehat y(k)|^2<\infty.
\tag{2.1}
$$

在像空间上，唯一的原像满足 $\widehat\sigma(k)=e^{dq_k}\widehat y(k)$。这个逆以通常的 $L^2$ 数据范数计，在零点不连续。

**证明。** 乘子 $e^{-dq_k}$ 均非零，故单射。对每个波数解出 $\widehat\sigma(k)$，其平方可和条件恰是 (2.1)；由 Parseval，这一条件也保证构成的原像属于 $L^2_0$。令

$$
\varphi_n(x)=\sqrt2\cos(nx_1),\qquad n=1,2,\ldots .
$$

这些实模态的范数是 $1$，但数据 $A_d\varphi_n=e^{-dn}\varphi_n$ 的范数趋于零。因此零点任意小的数据邻域仍含原像范数为 $1$ 的精确数据。$\square$

有限 Fourier 和总在像空间中，故可以逼近任意 $L^2_0$ 数据。有些极限数据却不再属于像空间。比如 $y=\sum_{n\ge1}e^{-dn}\varphi_n$ 在 $L^2$ 中收敛，而形式原像的每个 $\varphi_n$ 系数都是 $1$，无法平方求和。

## 2.2　一张更浅的等效薄层

令 $0<d_1<d_2$。任给深层密度 $\sigma_2\in L^2_0$，在浅层放置

$$
\sigma_1=A_{d_2-d_1}\sigma_2.
\tag{2.2}
$$

由延拓半群律，对每个 $z\ge0$，$A_{z+d_1}\sigma_1=A_{z+d_2}\sigma_2$。它们的外部位势也相同，因为在上方每个非零模态的位势系数是数据系数除以 $-2q_k$。这是完全无噪声的等效关系。它要求按 (2.2) 改变浅层的密度图，而不只是把同一张图垂直平移。[Blakely，Fourier-Domain Modeling](https://www.cambridge.org/core/books/abs/potential-theory-in-gravity-and-magnetic-applications/fourierdomain-modeling/20531FA1E71170D86F0452118FB28C9B)

例如在深度 $2$ 放 $\sigma_2=e^2\cos x_1$，在深度 $1$ 放 $\sigma_1=e\cos x_1$，二者上方的数据都为 $e^{-z}\cos x_1$。更一般地，若目标数据在 $z=0$ 只含有限个非零波数，在每个 $d>0$ 都可逐模求出一张产生它的有限模态密度图。

## 2.3　给定两个深度，仍可能没有唯一的分层归因

假定两张薄层同时存在，且深度 $0<d_1<d_2$ 都已知。由 Poisson 方程的线性性，它们的合成数据为

$$
y=A_{d_1}\sigma_1+A_{d_2}\sigma_2
=A_{d_1}\bigl(\sigma_1+A_{d_2-d_1}\sigma_2\bigr).
\tag{2.3}
$$

由于 $A_{d_1}$ 单射，精确数据确定括号中的浅层等效密度。原来的两张图会怎样变仍给出同一数据？取任意 $w\in L^2_0$，同时作

$$
(\sigma_1,\sigma_2)\longmapsto
(\sigma_1-A_{d_2-d_1}w,\ \sigma_2+w),
\tag{2.4}
$$

括号保持不变。反过来，若两组密度的数据相等，以其深层差为 $w$，由单射性知浅层差必为 $-A_{d_2-d_1}w$。因此 (2.4) 完整地描述了这一模型的非唯一性。

同侧高处的数据总由 $A_z y$ 给出，所以增加这类理想平面没有产生新的独立方程。练习 2.5 会改看两个薄层的不同侧，得到一个由不同指数系数组成的二元方程。[第三章](03_truncated_inversion_and_logarithmic_rate.md)则把深度固定为单层模型，研究噪声下能达到的恢复精度。

## 习题

<div data-mb-exercise="exponential-data-range-criterion">

**2.1　哪些指数衰减的数据真在像里。** 给定 $\beta>0$ 和 $y_\beta=\sum_{n\ge1}e^{-\beta n}\varphi_n$。判定它什么时候属于 $\operatorname{Ran}(A_d)$。并说明为什么任意 $d>0$ 时该像空间都不是闭集。

</div>

<div data-mb-exercise="exact-inverse-norm-on-finite-modes">

**2.2　有限波数上的反算范数。** 对正整数 $N$，只看 $0<q_k\le N$ 的模式。证明定深逆在这一子空间的算子范数为 $e^{dN}$。在 $d=\log2$ 时给出达到该范数的实数据。

</div>

<div data-mb-exercise="same-exterior-field-at-two-sheet-depths">

**2.3　一个条纹在两个深度的等效振幅。** 深度 $1$ 的密度是 $\cos(2x_1)$。深度 $2$ 的哪一个同波数密度给相同的全部 $z\ge0$ 数据？写出公共数据和公共位势。

</div>

<div data-mb-exercise="two-layer-silent-pair">

**2.4　构造一个外部看不见的两层源。** 令 $d_1=1,d_2=1+\log2$，在深层取 $w=\cos x_1-\sin(2x_2)$。求一个浅层密度，使合成上方场在各高度为零。

</div>

<div data-mb-exercise="two-sided-data-independence">

**2.5　从两侧读出两张定深薄层。** 在两个已知深度 $d_1<d_2$ 的上方取 $2U_z(\cdot,0)$，在下方 $z=-H$（$H>d_2$）取 $-2U_z(\cdot,-H)$。对每个非零波数写出两式的系数矩阵，计算行列式，判断两张密度图是否由这组精确数据确定。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
