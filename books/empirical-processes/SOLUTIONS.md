# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 由例题 1.3，同一份样本在 $1/4$ 与 $1/2$ 上的放大波动，方差分别为 $3/16$ 与 $1/4$，协方差为 $1/8$。所以
$$
\operatorname{Var}\bigl(Z_n^U(1/2)-Z_n^U(1/4)\bigr)
=\frac14+\frac{3}{16}-2\cdot\frac18
=\frac{3}{16}.
$$
而 $Z_n^V(1/2)$ 和 $Z_n^U(1/4)$ 分别由两组独立变量决定，因而独立。各自的方差不变，但协方差项消失，得到
$$
\operatorname{Var}\bigl(Z_n^V(1/2)-Z_n^U(1/4)\bigr)
=\frac14+\frac{3}{16}
=\frac{7}{16}.
$$
共用样本时，两份波动的正协方差使它们相减时抵消了一部分；另取样本时没有这部分抵消。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 记 $p=b-a$、$q=d-c$，交集长度为
$$
r=\max\{0,\min(b,d)-\max(a,c)\}.
$$
由定义 1.1，$H_n(a,b)$ 是 $J_i=\mathbf{1}_{\{a<U_i\le b\}}$ 的样本平均，$H_n(c,d)$ 是 $L_i=\mathbf{1}_{\{c<U_i\le d\}}$ 的样本平均。均匀分布给出 $\mathbb E[J_i]=p$、$\mathbb E[L_i]=q$。乘积 $J_iL_i$ 是样本点落在交集中的指标，所以 $\mathbb E[J_iL_i]=r$。

按命题 1.2 的双重求和方法，不同下标的协方差为零，相同下标的协方差为 $r-pq$。因此
$$
\operatorname{Cov}(H_n(a,b),H_n(c,d))=\frac{r-pq}{n}.
$$
若两区间不相交且 $p,q>0$，则 $r=0$，协方差严格为负。同一个点不能同时落入这两个区间；这与左端相同的累计计数不同，后者计入较小范围，也就计入了较大范围。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 由例题 1.3，
$$
\operatorname{Cov}(R_n,D_n)=\frac18-\lambda\frac14.
$$
令其为零，唯一得到 $\lambda=1/2$。于是
$$
\operatorname{Var}(R_n)
=\frac{3}{16}+\frac14\cdot\frac14-2\cdot\frac12\cdot\frac18
=\frac18.
$$

由定理 1.6，$(A_n,D_n)^\top$ 的极限是协方差为 $\Sigma_*$ 的中心高斯向量。映射 $(x,y)\mapsto(x-y/2,y)$ 连续，把任意有界连续检验函数与这一映射复合，仍得到有界连续函数。因此变换后的向量也依分布收敛，极限是对原极限作同一变换的结果。由定义 1.5，线性变换保留中心高斯性；按上面的协方差计算，新的极限为
$$
\mathcal N_2\left(0,\begin{pmatrix}1/8&0\\0&1/4\end{pmatrix}\right).
$$
取两个独立的中心正态变量，方差分别为 $1/8$ 与 $1/4$，就得到同一协方差矩阵的中心高斯向量。由定理 1.6 前说明的分布唯一性，极限的两个坐标独立。

但在 $n=1$ 时，
$$
R_1=I_1(1/4)-\tfrac12 I_1(1/2),
\qquad
D_1=I_1(1/2)-\tfrac12.
$$
事件 $\{R_1=0\}$ 恰是 $\{U_1>1/2\}$，而 $\{D_1=1/2\}$ 恰是 $\{U_1\le 1/2\}$。两事件的概率都是 $1/2$，交集却为空，故 $R_1$ 与 $D_1$ 不独立。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 由命题 1.2，端点对应的行全为零；重复阈值对应的两行相同。两种情形都会使矩阵不可逆。

反过来，设阈值都在内部且两两不同。调整它们的顺序只会同时置换矩阵的行和列，不改变可逆性，故可设 $0<t_1<\cdots<t_k<1$。对任意列向量 $a=(a_1,\ldots,a_k)^\top$，令
$$
S=\sum_{j=1}^k a_jI_1(t_j).
$$
命题 1.2 在 $n=1$ 时给出 $\operatorname{Var}(S)=a^\top\Sigma a$。令 $t_0=0$、$t_{k+1}=1$。对 $1\le r\le k+1$，在事件 $\{t_{r-1}<U_1\le t_r\}$ 上，$S$ 取常值 $\sum_{j=r}^k a_j$，其中 $r=k+1$ 时的空和为零。这些事件的概率 $t_r-t_{r-1}$ 都为正。

若 $a^\top\Sigma a=0$，则 $S$ 几乎必然为常数。因此上述各个区间上的取值必须相等。把相邻两个取值相减，依次得到 $a_r=0$，$1\le r\le k$。所以每个非零 $a$ 都有 $a^\top\Sigma a>0$。特别地，$\Sigma a=0$ 不可能有非零解，故 $\Sigma$ 可逆。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 对每个整数 $n\ge 1$，取
$$
f_n(t)=\max\{0,\,1-|2nt-1|\},\qquad 0\le t\le 1.
$$
它是连续函数，取值在 $[0,1]$ 内，在 $t=0$ 和 $t\ge 1/n$ 时为零。峰值恰在 $t=1/(2n)$，此处 $f_n(t)=1$，所以每个 $n$ 的全区间最大值都是 $1$。

若固定阈值 $t=0$，则从一开始取值就是零；若固定 $t>0$，则当 $n\ge 1/t$ 时取值为零。对有限组阈值，只须等到所有正阈值都满足这一条件，整个取值向量就为零。因此，“每组固定有限坐标都收敛到零”并不能推出“全区间的最大值收敛到零”。峰值可以随 $n$ 移动，最终避开任何一组预先选定的刻度。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 设 $B$ 是样本中零的个数。对 $t<0$ 及 $t\ge1$，两个分布函数相同；对 $0\le t<1$，它们分别等于 $B/n$ 与 $1/2$，故 $D_n=|B/n-1/2|$。当 $n=4$，只有 $B=2$ 时误差严格小于 $1/4$。由于 $B$ 服从 $\operatorname{Bin}(4,1/2)$，所求概率为 $1-6/16=5/8$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 在 $t<U$ 且 $0\le t\le1$ 时，经验函数为零，误差的上确界为 $U$；在 $U\le t\le1$ 时，经验函数为一，误差最大为 $1-U$。所以 $D_1=\max(U,1-U)$。若 $d<1/2$，事件 $D_1\le d$ 为空；若 $1/2\le d\le1$，事件等价于 $1-d\le U\le d$，概率为 $2d-1$；若 $d>1$，概率为一。最接近均匀分布函数的单跳位置是正中间，那时误差仍有 $1/2$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 当 $t<-1$ 时 $F(t)=0$；当 $-1\le t<0$ 时 $F(t)=1/3$；当 $0\le t<1$ 时 $F(t)=1/3+2t/3$；当 $t\ge1$ 时 $F(t)=1$。由定义，$0<u\le1/3$ 时 $Q(u)=-1$；$1/3<u<1$ 时 $Q(u)=(3u-1)/2$。没有任何 $t$ 使 $F(t)$ 严格介于 $0$ 与 $1/3$ 之间，所以正刻度 $(0,1/3)$ 从未被送进 $G_n$。但刻度 $1/3$ 会被使用，正好记录落在原子上的样本。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 设 $e_n=e_{n,\lceil\sqrt n\rceil,n^{-2}}$。由定理 2.4，$\mathbb P(D_n>e_n)\le n^{-2}$；任意 $N$ 之后出现超界的概率上界为 $\sum_{n\ge N}n^{-2}\to0$，所以几乎必然最终不再超界。$1/\lceil\sqrt n\rceil\le n^{-1/2}$，且对 $n\ge2$ 有 $2(\lceil\sqrt n\rceil+1)n^2\le 6 n^{5/2}$，故 $e_n=O(\sqrt{\log n/n})$。乘上 $\sqrt n$ 后只得到一个 $O(\sqrt{\log n})$ 的上界，并未趋向零。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 记两组的经验分布函数为 $F_n,H_k$。分别以失败概率 $\delta/2$ 应用定理 2.4，网格数可任取 $m_1,m_2\ge1$。令 $e_1=e_{n,m_1,\delta/2}$、$e_2=e_{k,m_2,\delta/2}$。以至少 $1-\delta$ 的概率，两组的全区间误差同时不超过对应的 $e_i$，因此对每个 $t$，
$$
|(F(t)-H(t))-(F_n(t)-H_k(t))|\le e_1+e_2.
$$
把以 $F_n(t)-H_k(t)$ 为中点、半宽 $e_1+e_2$ 的区间截到 $[-1,1]$ 即可。合并失败概率只用了并集界，所以不需要两组相互独立；各组内部的抽样条件仍须成立。

</div>
