# 第六十三章　Skeel 条件数与分量扰动

传统范数条件数由矩阵及其逆的范数乘积定义，改变矩阵某一行的尺度可显著改变该条件数。相对分量扰动模型在非奇异对角行缩放下保持不变，因而可考虑相应的不变条件数。本章引入相对分量扰动模型的 Skeel 条件数，推导有限扰动下的前向误差界，并以对角权重描述解的各分量相对误差。最后比较该条件数与传统范数条件数。

## 63.1　分量扰动的比较矩阵

设 $n\ge1$，$A\in\mathbb K^{n\times n}$ 可逆，$b=Ax$，$\widetilde x$ 满足扰动后的系统

$$
(A+\Delta A)\widetilde x=b+\Delta b.
$$

假设 $\eta\ge0$，$|\Delta A|\le\eta |A|$、$|\Delta b|\le\eta |b|$，所有绝对值和不等号均逐分量理解。记 $e=\widetilde x-x$。整理扰动方程，

$$
Ae=\Delta b-\Delta A x-\Delta A e.
$$

由于对矩阵乘积及矩阵向量积，绝对值满足 $|CD|\le|C||D|$、$|Cv|\le|C||v|$，左乘 $A^{-1}$ 并取分量绝对值得

$$
|e|\le\eta |A^{-1}|(|b|+|A||x|)+\eta |A^{-1}||A||e|.
$$

令非负矩阵 $C=|A^{-1}||A|$，称 $\kappa_S(A)=\|C\|_\infty$ 为 Skeel 条件数（这里用无穷范数及其诱导矩阵范数）。由于 $|b|\le|A||x|$，比较不等式可化为

$$
|e|\le2\eta C|x|+\eta C|e|.
$$

比较矩阵 $C$ 描述输入分量扰动经逆矩阵传递至解误差的上界。

## 63.2　有限扰动的前向误差界

若 $\eta\kappa_S(A)<1$，则一方面 $A+\Delta A$ 必可逆：因为 $\|A^{-1}\Delta A\|_\infty\le\eta\kappa_S(A)<1$，由 Neumann 级数可知 $I+A^{-1}\Delta A$ 可逆。另一方面 $I-\eta C$ 的逆存在且逐分量非负，等于 $\sum_{k\ge0}(\eta C)^k$。因此在分量不等式两边乘以该逆，得到

$$
|e|\le2\eta(I-\eta C)^{-1}C|x|.
$$

亦可保留较精细的项 $|A^{-1}|(|b|+|A||x|)$ 作为右端的常数项。对简化界取无穷范数，

$$
\|e\|_\infty\le
\frac{2\eta\kappa_S(A)}{1-\eta\kappa_S(A)}\|x\|_\infty.
$$

该界对满足条件的有限扰动成立，不限于一阶近似。如果只扰动矩阵且 $\Delta b=0$，前面的因子二可以换成一，因为右端常数项只剩 $\eta C|x|$。同样，如果固定 $A$ 只扰动右端，则不需要 Neumann 约束，直接用 $|e|\le|A^{-1}||\Delta b|$ 即可。

传统无穷范数条件数为 $\kappa_\infty(A)=\|A^{-1}\|_\infty\|A\|_\infty$；由于 $\||A|\|_\infty=\|A\|_\infty$（对逆矩阵亦然），故 $\kappa_S(A)\le\kappa_\infty(A)$。此外 $|A^{-1}A|=I\le|A^{-1}||A|=C$，所以 $\kappa_S(A)\ge1$。局部相对扰动的允许形状由 $|A|$ 决定，使得某些矩阵虽然传统条件数很大，却有较小的分量条件数。

## 63.3　行缩放不变性与解分量权重

若 $D$ 为非奇异对角矩阵，将方程改写为 $DAx=Db$，则

$$
|(DA)^{-1}||DA|=|A^{-1}D^{-1}||DA|
=|A^{-1}||D|^{-1}|D||A|=C.
$$

于是 Skeel 条件数在行缩放下完全不变。该性质与第61章相对分量后向误差的行尺度不变性一致。

若真实解的每个坐标均非零，令 $W=\operatorname{diag}(|x_1|,\ldots,|x_n|)$，则以对应真解分量的绝对值归一化各分量误差，可定义更精细的条件数

$$
\kappa_S(A,x)=\|W^{-1} C W\|_\infty
=\max_i\frac{(C|x|)_i}{|x_i|}.
$$

令 $v=W^{-1}|e|$，则上一节的不等式给

$$
v\le2\eta(W^{-1}CW)\mathbf{1}+\eta(W^{-1}CW)v.
$$

如果 $\eta\kappa_S(A,x)<1$，取无穷范数并移项得到

$$
\max_i\frac{|e_i|}{|x_i|}
\le\frac{2\eta\kappa_S(A,x)}{1-\eta\kappa_S(A,x)}.
$$

由于真实解 $x$ 通常未知，该条件数可用于描述问题的敏感性，或在已知可靠分量包围时估计，不能直接以近似解代入作为严格误差界。若真解某个分量为零，相对分量误差通常没有意义，需要改用给定非零的尺度或使用前一节的绝对向量界。

## 63.4　对角系统与右端扰动极值

取 $A=\operatorname{diag}(1,\varepsilon)$、$0<\varepsilon<1$。则 $\kappa_\infty(A)=1/\varepsilon$，而 $C=I$，$\kappa_S(A)=1$。若每个对角元素以及右端各分量仅受相对 $\eta<1$ 的扰动，则解的各个非零分量的相对误差都至多 $2\eta/(1-\eta)$，与两个原系数的量级差异无关。

若只允许同数域的右端扰动 $|\Delta b|\le\eta f$（$\eta\ge0$，非负权重向量 $f$），有如下精确极值公式

$$
\sup_{|\Delta b|\le\eta f}\|A^{-1}\Delta b\|_\infty
=\eta\||A^{-1}|f\|_\infty.
$$

上界来自逐分量三角不等式。反向，选使 $\sum_j |(A^{-1})_{ij}|f_j$ 最大的行 $i$，对每个 $(A^{-1})_{ij}\ne0$，取

$$
\Delta b_j=\eta f_j\,\frac{\overline{(A^{-1})_{ij}}}{|(A^{-1})_{ij}|}
$$

（零元素处取零）。每个非零乘积均为非负实数，故该行的绝对值为 $\eta\sum_j|(A^{-1})_{ij}|f_j$，达到所需上界（所有权重为零时取零扰动即可）。该结论表明，在矩阵固定时，分量输入扰动引起的绝对输出误差有一个精确可计算的最坏值；对同时扰动矩阵的情形，上述有限扰动界一般仅为上界。

## 63.5　习题

<div data-mb-exercise="ch63-ex01">

**习题 63.1（分量比较及扰动可逆性）。** 由扰动系统推导逐分量比较不等式，并证明当 $\eta\kappa_S(A)<1$ 时扰动后矩阵仍然可逆。

</div>

<div data-mb-exercise="ch63-ex02">

**习题 63.2（条件数的大小与行缩放）。** 证明 Skeel 条件数满足 $1\le\kappa_S(A)\le\kappa_\infty(A)$ 且在非奇异对角行缩放下不变。

</div>

<div data-mb-exercise="ch63-ex03">

**习题 63.3（矩阵及解的分量条件数）。** 取实矩阵 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$ 与真解 $x=(1,2)^\top$。计算 $C,\kappa_S(A),\kappa_S(A,x)$，以及 $\eta=1/100$ 时两种前向误差上界。

</div>

<div data-mb-exercise="ch63-ex04">

**习题 63.4（对角系统的锐误差界）。** 对 $A=\operatorname{diag}(1,\varepsilon)$（$0<\varepsilon<1$）且 $x=(1,1)^\top$，若系数和右端允许相对 $\eta\in(0,1)$ 扰动，构造一个达到 $2\eta/(1-\eta)$ 的相对解误差的例子，并比较两种条件数。

</div>

<div data-mb-exercise="ch63-ex05">

**习题 63.5（固定矩阵的最坏右端扰动）。** 证明固定矩阵、给定右端扰动权重时的锐范数公式；对 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$、$f=(1,3)^\top$、$\eta=1/100$，计算该最坏误差，并构造达到它的实扰动向量。

</div>

[本章习题解答](SOLUTIONS.md#第六十三章)
