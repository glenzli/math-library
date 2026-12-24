# 第二十五章　循环阶乘矩与稳定 Kronecker 重数

两个特征多项式相乘，就得到张量积的特征标。但若要读出某个不可约表示出现几次，还得把三个特征标的乘积在整个对称群上平均。好在只要每次标记的循环总长度不超过 $n$，这类平均数就不再依赖 $n$。逐个数完标记循环后，稳定重数可以在有限个变量的一张二项式表上算出，而不必枚举越来越大的群。

## 25.1　均匀排列上标记若干循环

对 $g\in S_n$，仍记 $X_i(g)$ 为 $i$ 长循环数。取只有有限项非零的非负整数列 $\mathbf a=(a_1,a_2,\ldots)$。记
$$
w(\mathbf a)=\sum_{i\ge1}i a_i,\qquad
B_{\mathbf a}(X)=\prod_{i\ge1}\binom{X_i}{a_i}.
$$
$B_{\mathbf a}(X(g))$ 即在 $g$ 的每个长度上标记 $a_i$ 个不同循环的方式数，同长度的标记不排序。

**定理 25.1（精确阶乘矩）。** 若 $g$ 在 $S_n$ 均匀，则
$$
\mathbb E_{S_n} B_{\mathbf a}(X(g))
=\begin{cases}
\displaystyle\prod_{i\ge1}\frac1{i^{a_i}a_i!}, & n\ge w(\mathbf a),\\
0, & n<w(\mathbf a).
\end{cases}
\tag{25.1}
$$

**证明。** 若 $w(\mathbf a)>n$，没有足够的字母支持标记。否则令 $w=w(\mathbf a)$，从 $n$ 个字母挑有序的 $w$ 个不同字母，共 $n!/(n-w)!$ 种。将它们依次分成指定长度的块，并把每块读成循环；旋转每个块的起点不改变该循环，贡献因子 $i^{a_i}$；在每种长度内部交换 $a_i$ 个块也不改变这份标记，贡献因子 $a_i!$。恰除掉这些对称后就是一个标记循环系。其余 $n-w$ 个字母上的排列任意，共 $(n-w)!$ 种；这和第一步的分母抵消。对得到的总数除以 $n!$ 即 (25.1)。

例如 $n\ge4$ 时，$\mathbb E[X_1X_3]=1/3$；$n=3$ 时同一乘积恒为零。稳定发生在某种长度预算内，不是说有限排列的循环数已经完全独立。

## 25.2　多项式平均可以换成独立 Poisson 变量

给 $X_i$ 权重 $i$。在加权次数至多 $D$ 的多项式空间中，$B_{\mathbf a}$（$w(\mathbf a)\le D$）是一组基。确实每个 $\binom{X_i}{a_i}$ 的首项为 $X_i^{a_i}/a_i!$，其余项在该变量次数更小；相乘后最高加权次项是对应单项式的非零倍。由有限的三角消元即可推出基结论。

**命题 25.2（在次数预算内的 Poisson 平均）。** 令 $Y_i$ 为相互独立、均值 $1/i$ 的 Poisson 变量。若 $P$ 加权次数不超过 $D$，那么
$$
\mathbb E_{S_n}P(X)=\mathbb E P(Y)\qquad(n\ge D).
\tag{25.2}
$$
只涉及 $P$ 所用的有限多个 $Y_i$。

**证明。** 对均值为 $\theta$ 的 Poisson 变量 $Y$，由质量函数直接求和，
$$
\mathbb E\binom{Y}{a}
= \sum_{j\ge a}\frac{j!}{a!(j-a)!}\,e^{-\theta}\frac{\theta^j}{j!}
=\frac{\theta^a}{a!}.
$$
故 $\mathbb E B_{\mathbf a}(Y)$ 由独立性化成 (25.1) 的第一行。当 $n\ge D$ 时，对用于展开 $P$ 的每个 $B_{\mathbf a}$ 都已达到该阈值，两种期望相同，线性求和即得 (25.2)。这个等式是对一定次数的检验函数精确成立，不能将它读成整个有限循环向量与 Poisson 向量同分布。

## 25.3　稳定的张量系数及其有限支集

沿用[上一章](24_padded_specht_character_polynomials_and_pieri.md)的 $\lambda[n]$ 与 $P_\lambda$。对三个 $n$ 的分割 $\alpha,\beta,\gamma$，记 $g_{\alpha,\beta}^{\gamma}$ 为 $S^\gamma$ 在 $S^\alpha\otimes S^\beta$ 中的重数；这与把两个小对称群诱导到大群的外部乘法不同。

**定理 25.3（填行重数的稳定）。** 给定 $\lambda,\mu,\nu$，置 $w=|\lambda|+|\mu|+|\nu|$。若
$$
n\ge \max\bigl(w,\ |\lambda|+\lambda_1,\ |\mu|+\mu_1,\ |\nu|+\nu_1\bigr),
$$
则
$$
g_{\lambda[n],\mu[n]}^{\nu[n]}
=\mathbb E\bigl[P_\lambda(Y)P_\mu(Y)P_\nu(Y)\bigr].
\tag{25.3}
$$
所以它在这个充分范围内等于一个固定非负整数，记为 $\overline g_{\lambda,\mu}^{\nu}$。

**证明。** 在 $S_n$ 上，元素与其逆具有同一循环型，因此特征标等于其共轭复数，是实值类函数。张量积特征为两个特征标的逐点乘积，再和 $\chi^{\nu[n]}$ 取特征标内积，便得三项乘积的均匀平均。由界的后三项可全部换成上一章的多项式。其乘积的加权次数至多 $w$，由 (25.2) 换成 Poisson 平均，与 $n$ 无关。非负整数性来自原来的表示重数；这里的充分条件不主张是最早的稳定点。

**推论 25.4（特征多项式基的乘法）。** 对任意 $D\ge0$，$P_\nu$（$|\nu|\le D$）是加权次数至多 $D$ 的多项式基。在 Poisson 的实内积 $\langle P,Q\rangle=\mathbb E[P(Y)Q(Y)]$ 下它正交归一，并且
$$
P_\lambda P_\mu=\sum_{|\nu|\le|\lambda|+|\mu|}
                         \overline g_{\lambda,\mu}^{\nu}P_\nu.
\tag{25.4}
$$
因此稳定重数若非零，必有 $|\nu|\le|\lambda|+|\mu|$。

**证明。** 给定两项 $P_\nu,P_\eta$，选 $n$ 足够大，使二者都可按 (24.5) 取值且 $n\ge|\nu|+|\eta|$。此时 $\nu[n]=\eta[n]$ 当且仅当 $\nu=\eta$（删去第一部件就读回尾部）。由不可约特征正交和 (25.2)，它们的 Poisson 内积为 Kronecker 的 $0,1$。故给定预算内的这些 $P_\nu$ 线性无关；它们的个数恰等于单项式基的计数，因为单项式 $\prod X_i^{a_i}$ 以 $a_i$ 为分割中部分 $i$ 的重数。于是它们是一组基，乘积所在的空间次数至多 $|\lambda|+|\mu|$，在这组基上读取系数就得 (25.3) 的内积，即 (25.4)。超过该次数的 $P_\nu$ 与这个空间正交，故相应稳定重数为零。这里还可取 $n\ge2(|\lambda|+|\mu|)$ 将整式同时评估为 $S_n$ 的张量分解：右边所有尾部的填行特征标都已生效，有限和之外没有隐含的其他不可约项。

## 习题

<div data-mb-exercise="ch25-ex01">

用标记循环的计数求 $\mathbb E_{S_n}\bigl[\binom{X_1}{2}X_2\bigr]$ 对所有 $n$ 的值。为何仅知道 $\mathbb E X_1,\mathbb E X_2$ 不够？

</div>

<div data-mb-exercise="ch25-ex02">

利用上一章的三个小特征多项式，分解 $S^{(n-1,1)}\otimes S^{(n-1,1)}$（$n\ge4$），不用从头计算 $S_n$ 的特征标表。

</div>

<div data-mb-exercise="ch25-ex03">

求 $\overline g_{(2),(2)}^{(1)}$。可先对均值一的 Poisson 变量 $Y_1$ 证明 $\mathbb E[(Y_1-1)f(Y_1)]=\mathbb E[f(Y_1+1)-f(Y_1)]$，再令 $f$ 含固定的 $Y_2$ 参数。

</div>

<div data-mb-exercise="ch25-ex04">

直接用 Poisson 矩核对 $\mathbb E[P_{(2)}(Y)P_{(1,1)}(Y)]=0$。避免以两个不同不可约表示正交作为这道题的唯一理由。

</div>

<div data-mb-exercise="ch25-ex05">

设 $k\ge0$、$n\ge\max(k,2)$。证明平凡表示在 $(S^{(n-1,1)})^{\otimes k}$ 中的重数等于 $[k]$ 的没有单点块的集合分割数，并求 $k=4,5$ 时的值。

</div>

[查看本章题解](SOLUTIONS.md#第二十五章)

## 延伸阅读

[Briand、Orellana 与 Rosas 对 Kronecker 稳定区间的研究](https://doi.org/10.1016/j.jalgebra.2010.12.026) 给出比这里更精细的稳定界；[Orellana 与 Zabrocki 的对称群特征标基](https://arxiv.org/abs/1605.06672) 从对称函数的角度编码同一套稳定乘法。
