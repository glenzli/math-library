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

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 写 $N-nh=\sum_{i=1}^n V_i$，其中 $V_i=Y_i-h$、$Y_i$ 独立且为伯努利变量。记 $w=h(1-h)$，则 $\mathbb E V_i^2=w$，而
$$
\mathbb E V_i^4=h(1-h)^4+(1-h)h^4=w(1-3w).
$$
对四次方展开，凡有某个下标只出现一次的项，因独立、均值零而消失。全为一个下标的项有 $n$ 个，取两个下标各两次的项有 $6\binom n2=3n(n-1)$ 个。于是
$$
n^{-2}\mathbb E(N-nh)^4=\frac{w(1-3w)}n+3(1-1/n)w^2
\le h/n+3h^2.
$$
当 $h\ge1/n$，第一项至多为 $h^2$，从而得到 $4h^2$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 第一格共有两点，所以 $A_4(0)=0$、$A_4(1/4)=2(1/2-1/4)=1/2$，格内的 $T_4(u)=2u$。在 $u=1/16,1/8,3/16$ 三处，计数依次为 $1,1,2$；把计数除以四再减去 $u$，乘以 $2$，得到 $A_4$ 的值 $3/8,1/4,5/8$。相应的插值是 $1/8,1/4,3/8$，差值为 $1/4,0,1/4$。格的中点虽与插值恰好相交，前后仍可能有明显偏差，故必须控制格内的最大可能误差，而不是仅检查中点。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 一层有 $2^j$ 个相邻对，每个增量的四阶矩至多 $C2^{-2j}$。用新阈值取并集，
$$
\mathbb P(M_j(Z_n)>a2^{-\beta j})\le Ca^{-4}2^{-(1-4\beta)j}.
$$
这个几何级数要求 $\beta<1/4$；另一方面，想使望远镜上界本身随尺度趋零，要求 $\beta>0$。故取 $0<\beta<1/4$。在所有网格界同时成立时，
$$
\omega_f(2^{-m})
\le a\left(1+\frac{2\,2^{-\beta}}{1-2^{-\beta}}\right)2^{-\beta m}.
$$
超出这个范围时，这组阈值的证明失效，并不等于已经证明那些指数的连续模一定不成立。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 可访问刻度只有 $0,1/4,3/4,1$；两端的桥值为零。故极限是 $\max(|B(1/4)|,|B(3/4)|)$。按桥的协方差公式，两个方差都是 $3/16$，交叉协方差为 $(1/4)(1-3/4)=1/16$。于是和的方差为 $3/16+3/16+2/16=1/2$，差的方差为 $3/16+3/16-2/16=1/4$。和与差的协方差等于两个边际方差之差，为零。两者联合高斯，零协方差在此处确实推出独立。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 函数 $f_n$ 的非零区间为 $(1/(2n),3/(2n))$。对任何固定 $t>0$，最终 $t$ 落在区间外；$t=0$ 从来都在区间外。因此任意有限个固定评价都趋向零。若整列在 $C[0,1]$ 中弱收敛，由稠密评价的唯一性，极限分布只能是零函数的点质量。然而有界连续泛函 $f\mapsto \min(1,\|f\|_\infty)$ 在每个 $f_n$ 上都取 $1$，在零函数上取 $0$，矛盾。另外，$f_n(1/n)=1$、$f_n(1/(2n))=0$，表明 $\omega_{f_n}(1/(2n))\ge1$，违反了紧集所需的一致等度连续。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 均匀分布的两个分位数是 $1/4,3/4$，局部导数均为 $1$。式（4.4）给出以这两个真实值为中心、乘上 $\sqrt n$ 的向量极限为
$$
\mathcal N\left(0,\frac1{16}\begin{pmatrix}3&1\\1&3\end{pmatrix}\right).
$$
真实四分位距是 $1/2$。估计误差的极限取上述向量的第二坐标减第一坐标，故方差为 $(3+3-2)/16=1/4$。若误认为两个分位数独立，会得到更大的方差 $3/8$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 两点的导数分别为 $\lambda/2,\lambda/4$。因此，中位数和第三四分位数的根号尺度方差分别为 $1/\lambda^2$ 和 $3/\lambda^2$，协方差为
$$
\frac{(1/2)(1-3/4)}{(\lambda/2)(\lambda/4)}=\frac1{\lambda^2}.
$$
相关系数是 $1/\sqrt3$。取第三四分位数减中位数，真实差为 $(\log 2)/\lambda$；根号尺度下，估计误差的极限方差是 $(3+1-2)/\lambda^2=2/\lambda^2$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 连续性给 $F(q)=1/2$，样本恰等于 $q$ 的事件概率为零。因此不超过 $q$ 的数目 $N$ 服从 $\operatorname{Bin}(9,1/2)$，覆盖恰为 $2\le N\le7$。不覆盖的四个计数为 $0,1,8,9$，各对应权数 $1,9,9,1$，故
$$
\mathbb P(X_{(2)}\le q\le X_{(8)})=1-\frac{20}{512}=\frac{123}{128}.
$$
这个概率只用到独立同分布、中位数水平 $p=1/2$ 和该点的连续性，既不必知道总体尺度，也不必知道分布在那里的斜率。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 两个水平的总体下分位数都是 $0$。令 $N_n$ 为零值数目，$\widehat q_n=0$ 恰当 $N_n\ge\lceil np\rceil$。若 $p=1/4<1/3$，大数定律给出成功的概率趋于 $1$，所以相合。若 $p=1/3$，令 $Z_n=(N_n-n/3)/\sqrt{2n/9}$。由中心极限定理 $Z_n\Rightarrow\mathcal N(0,1)$。门槛 $(\lceil n/3\rceil-n/3)/\sqrt{2n/9}$ 趋于零，且正态分布在零处连续，故成功概率趋于 $1/2$。估计量其余时候为 $1$，即无法在概率意义下趋于总体分位数 $0$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 分位数变换为 $Q(u)=\sqrt[5]{2u-1}$，它严格单调，故经验中位数与由均匀经验中位数 $\widehat u_n$ 变换所得的 $Q(\widehat u_n)$ 同分布。式（4.3）给出 $2\sqrt n(\widehat u_n-1/2)\Rightarrow Z\sim\mathcal N(0,1)$。因此
$$
n^{1/10}\widehat q_n\Rightarrow\sqrt[5]{Z}
$$
是非退化极限。对任意固定 $M>0$，事件 $|\sqrt n\,\widehat q_n|\le M$ 等价于 $|n^{1/10}\widehat q_n|\le Mn^{-2/5}$。对任意 $\delta>0$，此事件最终包含在 $|n^{1/10}\widehat q_n|\le\delta$ 内，上极限至多为 $\mathbb P(|\sqrt[5]{Z}|\le\delta)$。令 $\delta$ 趋零，因极限在零处无原子，概率上极限为零，说明根号尺度序列不紧。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 两次均匀抽取两个位置，四个有序结果 $(1,1),(1,5),(5,1),(5,5)$ 等概率。均值 $1,3,5$ 的条件概率依次为 $1/4,1/2,1/4$。条件期望为 $3$，以 $3$ 为中心算方差得 $4/4+4/4=2$。原经验分布的方差为 $[(1-3)^2+(5-3)^2]/2=4$，按式（5.1）再除以抽取次数 $2$ 正得 $2$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 将两个零的位置分开，记值 $6$ 被抽到的次数为 $N$。每次选中其位置的概率为 $1/3$，故 $N\sim\operatorname{Bin}(3,1/3)$，重抽样均值是 $2N$。于是
$$
\mathbb P^\ast(P_3^\ast X=0)=(2/3)^3=8/27,\qquad
\mathbb P^\ast(P_3^\ast X=2)=3(1/3)(2/3)^2=4/9,
$$
其中 $P_3^\ast X$ 表示对恒等函数的重抽样均值。三个位置均出现恰在各出现一次时发生，概率为 $3!/3^3=2/9$。均值等于 $2$ 只要求 $6$ 的位置出现一次；其余两次可以抽到同一个零的位置，所以不等于三个位置均出现的概率。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 两个指标的总体方差都是 $3/16$；同一读数同时满足两条件的概率是 $1/4$，因此协方差为 $1/4-(1/4)(3/4)=1/16$。定理 5.3 给出的条件极限协方差矩阵是
$$
\begin{pmatrix}3/16&1/16\\1/16&3/16\end{pmatrix}.
$$
取第二坐标减第一坐标，其方差为 $3/16+3/16-2/16=1/4$，与概率为 $1/2$ 的区间指标方差一致。若两个阈值分别独立重抽，给定原样本时协方差为零，两边际仍分别有 $3/16$ 的极限方差，因此做差得到的是 $3/8$，多出的 $1/8$ 正来自丢失的交叉项。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 取 $h(x)=(x,x^2)^{\mathsf T}$、$g(u,v)=v-u^2$。总体均值向量为 $(0,2/3)^{\mathsf T}$，$Dg(0,2/3)=(0,1)$。第四矩是 $2/3$，故 $X^2$ 的方差为 $2/3-(2/3)^2=2/9$；命题 5.5 给出条件极限 $\mathcal N(0,2/9)$。精确计算时，重抽样二阶矩的条件均值为 $P_n(X^2)$，而均值的平方的条件期望为 $(P_nX)^2+\operatorname{Var}^\ast(P_n^\ast X)=(P_nX)^2+V_n/n$。相减即
$$
\mathbb E^\ast V_n^\ast=V_n-\frac{V_n}{n}.
$$
自助方差估计量的条件偏差不为零，但因 $X$ 有界，$\sqrt n$ 倍的偏差趋零。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 每一次所抽值的边际平均值为 $\bar x$、方差为 $s_n^2$。不放回时，任意两个抽取位置对应的原记录索引在 $n(n-1)$ 个有序异位置对上均匀。两值的协方差为
$$
\frac{\sum_{j\ne k}(x_j-\bar x)(x_k-\bar x)}{n(n-1)}
=-\frac{s_n^2}{n-1},
$$
因为包含对角项的总和是中心化和的平方，等于零。所抽平均值的方差为
$$
\frac{ms_n^2-m(m-1)s_n^2/(n-1)}{m^2}
=\frac{s_n^2}{m}\frac{n-m}{n-1}.
$$
有放回时交叉项为零，方差为 $s_n^2/m$。当 $m=n$，随机排列只改变顺序，均值恒等于 $\bar x$；除非 $s_n^2=0$，这与有放回重抽的波动不同。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 原中位数为 $1$。每次重抽样有 $2/3$ 的概率取到 $1$（这是两个不同位置的总概率）。新中位数为 $1$ 当且仅当至少有两次取到 $1$，故
$$
\mathbb P^\ast(\widehat q_3^\ast=1)=3(2/3)^2(1/3)+(2/3)^3=20/27.
$$
其余概率 $7/27$ 取到 $4$，所以所求中心化变量在 $0$ 与 $3\sqrt3$ 两点的质量分别为 $20/27$ 与 $7/27$。若先去重再均匀抽数值，会把 $2/3$ 错改为 $1/2$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 两总体分位数是 $1,4$，斜率同为 $1/5$。式（6.4）给两个方差 $(1/5)(4/5)/(1/5)^2=4$，交叉项 $(1/5)(1-4/5)/(1/5)^2=1$。条件极限为中心高斯，矩阵为
$$
\begin{pmatrix}4&1\\1&4\end{pmatrix}.
$$
取第二分位数减第一分位数，原估计的目标为 $3$，而自助误差用原样本的两分位数之差定中心。做差后的条件高斯极限方差是 $4+4-2=6$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 原中位数为 $4$，新中位数是第三个顺序统计量。将样本中第 $j$ 小的读数代入（6.1），令 $F_n(x)=j/5$，所得条件分布函数前四个值为
$$
\left(\frac{181}{3125},\frac{992}{3125},\frac{2133}{3125},\frac{2944}{3125}\right).
$$
例如第一项为 $[10\cdot1^3\cdot4^2+5\cdot1^4\cdot4+1^5]/5^5$；第二项把 $1,4$ 替换成 $2,3$；末两项分别为 $1$ 减第二项及第一项。下 $10\%$ 分位数对应原读数 $2$，下 $90\%$ 分位数对应 $6$。中心化并乘根号尺度后，$b_{5,0.1}=-2\sqrt5$、$b_{5,0.9}=2\sqrt5$。代回（6.5），得到 $[2,6]$。这些概率描述的是给定这一组原数据的重抽样秩，不直接等于总体分位数被区间覆盖的概率。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 取 $\delta>0$，使 $F(a-)\le p-2\delta<p+2\delta\le F(a)$。由大数定律，$F_n(a-)\le p-\delta$ 且 $F_n(a)\ge p+\delta$ 的事件概率趋于 $1$；在该事件上，原下分位数恰为 $a$。条件于原数据，$F_n^\ast(a-)$ 和 $F_n^\ast(a)$ 是两个伯努利样本均值，分别以 $F_n(a-)$ 和 $F_n(a)$ 为条件均值，条件方差至多 $1/(4n)$。在上述好事件上，Chebyshev 不等式和并集界表明
$$
\mathbb P^\ast\bigl(F_n^\ast(a-)\ge p\ \text{或}\ F_n^\ast(a)\le p\bigr)
\le \frac{1}{2n\delta^2}.
$$
若两侧比例分居 $p$ 的两边，第 $\lceil np\rceil$ 个重抽样顺序统计量就等于 $a$。从而给定原样本后，两分位数同时等于 $a$ 的概率趋于 $1$（于原样本概率）。此时中心化增量为零；对任一有界连续函数，条件期望与其在零的值之差至多为函数上界的两倍乘上增量非零的条件概率，故根号尺度条件弱极限为点质量 $\delta_0$。这是跳跃内部的退化律，不是正斜率正态公式。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 对固定 $t\ge0$、足够大的 $n$，由独立性
$$
\mathbb P(nm_n>t)=\left(1-\frac{t}{nL}\right)^n\longrightarrow e^{-t/L},
$$
即极限为速率 $1/L$ 的指数分布。重抽样的最小值不可能小于 $m_n$，且几乎必然只有一个原位置实现 $m_n$。故给定原样本，$n(m_n^\ast-m_n)$ 的分布函数在 $0$ 处等于 $1-(1-1/n)^n$，趋于 $1-e^{-1}$，而指数分布函数在 $0$ 连续且取值零，条件弱极限不可能相同。最小值是水平 $p_n=1/n$ 的经验下分位数；水平移向边界，不能当作定理 6.3 的固定 $p\in(0,1)$。对偶地，取固定 $p$ 在内部才有两侧约为 $np$ 和 $n(1-p)$ 的观测数一起增大。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** 固定 $f$ 后每个 $f(X_i)$ 的范围宽度至多 $1$，所以 $\mathbb E e^{s(f(X_i)-Pf)}\le e^{s^2/8}$。独立性给 $\mathbb E e^{s(P_nf-Pf)}\le e^{s^2/(8n)}$。分别对正、负方向采用指数 Markov 不等式，取 $s=4nt$，得到一个函数的双侧概率至多 $2e^{-2nt^2}$。对 $m$ 个函数用并集上界，不用要求它们的偏差相互独立。对题设的数值，取 $t=\sqrt{\log(800)/400}\approx0.1293$，右侧就是 $0.05$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** 两个内积分别为 $\varepsilon_1$ 与 $\varepsilon_1+\varepsilon_2$。符号组合 $(1,1),(1,-1),(-1,1),(-1,-1)$ 下最大绝对内积依次为 $2,1,1,2$，平均为 $3/2$。再除以 $n=2$，故 $\widehat{\mathcal R}_2=3/4$。增加查询却没有增加样本上的不同向量，逐个符号组合下的最大值也不变，故复杂度不变。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 两个常值函数的经验均值与总体均值恒相等，故 $D_n=0$。当 $n=3$，三个符号全同的概率为 $2/8$，其和的绝对值为 $3$；否则绝对值为 $1$，概率 $6/8$。所以 $\widehat{\mathcal R}_3=[3(2/8)+1(6/8)]/3=1/2$。符号平均可以为正，即使原来的经验偏差完全没有波动，因此对称化只是一侧上界。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 替换第一组任一个数，只能将第一组均值改动至多 $1/r$，最大值也改动至多 $1/r$。第二组相应为 $1/s$。故 $\sum_i c_i^2=r/r^2+s/s^2=1/r+1/s$，由 (7.4)
$$
\Pr(G-\mathbb EG>t)\le
\exp\!\left(-\frac{2t^2}{1/r+1/s}\right).
$$
小组均值中每个数的权重更大，单条输入的误差可能产生更大影响。这一结论不用知道哪组的均值通常更高。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 固定一组符号，只换第 $i$ 个样本时，每个符号平均的变化绝对值都不超过 $1/n$，取绝对值、上确界、再取符号期望也不放大这个界。因此对 $-\widehat{\mathcal R}_n$ 使用 (7.4)，以概率至少 $1-\delta/2$ 有 $\mathbb E\widehat{\mathcal R}_n\le\widehat{\mathcal R}_n+a$，其中 $a=\sqrt{\log(2/\delta)/(2n)}$。另一方面，(7.5) 以概率至少 $1-\delta/2$ 给 $D_n\le 2\mathbb E\widehat{\mathcal R}_n+a$。两条不等式同时成立的概率至少 $1-\delta$，相接得 $D_n\le 2\widehat{\mathcal R}_n+3a$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 取标准基向量 $e_1,\ldots,e_q$ 为所给点。想选第 $i$ 点时置 $t_i=1$，不想选时置 $t_i=1/2$。每个 $e_i$ 除第 $i$ 坐标外都为 $0$，故入选当且仅当其对应阈值为 $1$，所以能打散 $q$ 点。反过来，若打散了 $m$ 个不同点，那么对于每一个点 $p$，可找阈值包含其他所有 $m-1$ 个点而排除 $p$。排除必是在某一个坐标上 $p$ 超过阈值，但其他点的此坐标又都不超过它，于是 $p$ 是该坐标的严格唯一最大者。一个坐标只能供一个点如此使用，故 $m\le q$。两方向给 VC 维恰为 $q$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 排序后非空迹是整段 $\{x_i,\ldots,x_j\}$，$1\le i\le j\le n$。给定这段，只要把两个有理端点放到所在段两侧的空档即可；如果某侧已经到了最外点，则选外侧任意合适的有理数。不同的 $(i,j)$ 给不同的迹，共 $n(n+1)/2$ 种，加空迹得 $1+n(n+1)/2=1+n+\binom n2$。这正等于 $d=2$ 时的 (8.2)，小于两点时约定多余二项系数为零。对重复位置，每种在 $r$ 个位置上的迹唯一决定重复样本上的指示向量，反之也一样，所以只需把 $n$ 换成 $r$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 将任意 $2k$ 个不同点按顺序排列。任一选法的连续选中块若有 $b$ 个，至少需要 $b$ 个被选点和 $b-1$ 个隔开的未选点，故 $2b-1\le2k$，即 $b\le k$。用一个区间实现每块，就能得到任一选法。反之在任意 $2k+1$ 个有序点中，只选奇数位置便要求 $k+1$ 个选中块。单个区间内若包含两个不相邻的块，也会包含中间未选点；因此至多 $k$ 个区间不能实现这个迹。所求 VC 维为 $2k$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 在给定样本上，对任何 $f\in\mathcal F$ 都有 $|P_nf-Pf|\le D_n$，因此特别可用在数据挑出的 $\widehat f$ 上。按定义及所给近似最优条件，
$$
P\widehat f\le P_n\widehat f+D_n
\le\inf_{f\in\mathcal F}P_nf+\eta+D_n
\le\inf_{f\in\mathcal F}Pf+2D_n+\eta .
$$
最后一步是因为对每个候选 $f$ 都有 $P_nf\le Pf+D_n$，可直接两边取下确界；或者用一列总体风险逼近下确界的候选取极限，不需要有总体风险最小的函数。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 任取有限互异点，对任意想选的子集，可在每个被选点周围用足够小的有理端点开区间，避开其他点，再取有限并；端点 $0,1$ 也可以由实线上的开区间截入。故这个类打散任意多个不同点。现在给定任意有限样本和 $\epsilon>0$，用一组有限区间覆盖所有不同的样本值，总长度可做得小于 $\epsilon$。其并集 $A$ 满足 $P_n(A)=1,\ P(A)<\epsilon$，故 $D_n\ge1-\epsilon$。因 $\epsilon$ 可任意小且 $D_n\le1$，所以 $D_n=1$。这个构造只用上确界，不要求它由某个集合取得。每个非空的相对开区间都有正的均匀概率，因此不能用一个质量为零的此类集合覆盖样本。某些样本却能从反方向达到绝对偏差 $1$：若所有样本值都是有理数，用有限个有理端点开区间覆盖它们的补集，便有 $P(A)=1$、$P_n(A)=0$。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 对符号 $(+,+),(+,-),(-,+),(-,-)$，在原集合中未除以 $2$ 的最大符号和分别为 $2,0,1,1$；所以 $r(T)=(2+0+1+1)/8=1/2$。变换后两点是 $(1,0),(1,1)$，未除以 $2$ 的最大符号和分别为 $2,1,0,-1$。平均后得 $r(\Phi(T))=(2+1+0-1)/8=1/4$。注意最大值在某次符号下可以为负；在这个版本的复杂度里并没有先取绝对值。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 取 $T=\{0\}$、$\phi(u)=u+1$，它是 $1$-Lipschitz。变换前的绝对复杂度为零，变换后是 $\mathbb E|\varepsilon|=1$，所以没有任何有限因子能以原绝对复杂度控制它。相反，不取绝对值时两侧都为零，因为 $\mathbb E\varepsilon=0$；这正是第一条不需要 $\phi(0)=0$ 的原因。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** $\sum_i\varepsilon_iX_i=(\varepsilon_1,2\varepsilon_2)^\top$ 的范数不随符号变化，恒为 $\sqrt5$。故条件复杂度为 $(3/2)\sqrt5$，与 $(3/2)(\|X_1\|^2+\|X_2\|^2)^{1/2}$ 相同。这里取平方根再平均没有任何丢失，因为范数本来就是常量。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 每个 $t\in T$ 有 $-t\in T$，故对任何固定符号，符号和在 $T$ 上的取值也成对相反。于是“不取绝对值的最大值”已经等于“绝对值的最大值”，即 $r_\pm(T)=r(T)$。奇函数逐坐标作用仍保留这个对称性，所以 $r_\pm(\Phi(T))=r(\Phi(T))\le Lr(T)=Lr_\pm(T)$。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 线性类的条件复杂度不超过 $WR/\sqrt n\le1/20$；对样本再取期望，仍不超过此数。故以至少 $0.95$ 的概率，其总体超额风险不超过
$$
2\left(\frac4{20}+\sqrt{\frac{2\log20}{400}}\right)\approx 0.645.
$$
它是保守的充分界，不是实测误差。参考损失在 $\widehat f$ 与 $f_*$ 的总体比较中、以及在训练损失比较中都相同，已经消掉，不必为了这项超额风险另估它。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** $d_n(s,t)=1$，差值是四个等概率符号的均值，指数矩为 $\cosh(\lambda/4)^4$，并不恰是高斯的指数矩。符号和取 $-4,-2,0,2,4$，次数分别为 $1,4,6,4,1$（总次数 $16$），所以绝对值均值为 $(4+8+0+8+4)/(16\cdot4)=3/8$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 此时 $D=a+\eta$，$D/2\ge\eta$，每簇各用一个中心即可覆盖。但两簇间最小距离 $a-\eta>D/2$，其中任一簇内的中心都碰不到另一簇，所以 $N(D/2)=2$。当 $0<u<\eta$，点与点之间的最短距离就是 $\eta$，而中心必须在 $T$ 内，所以每个球只覆盖自身，$N(u)=4$。粗尺度只数两簇，细尺度才为簇内不同个体付费。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 写新向量为 $t'=b(t+a)$，新锚 $t'_0=b(t_0+a)$，则 $Z(t')-Z(t'_0)=b(Z(t)-Z(t_0))$。新直径为 $bD$，而半径 $u$ 的覆盖数为 $N(u/b)$。对新积分换元 $v=u/b$ 得
$$
\int_0^{bD}\sqrt{\log(2N(u/b))}\,du
=b\int_0^D\sqrt{\log(2N(v))}\,dv.
$$
平移完全抵消，缩放在实际随机增量和上界中都乘了同一个因子。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 令 $s=u/D$，于是 $\log(2N(u))\le \log 2+v\log(A/D)+v\log(1/s)$。对非负数有 $\sqrt{x+y}\le\sqrt x+\sqrt y$，从而所求积分不超过
$$
D\left[\sqrt{\log 2+v\log(A/D)}+\frac{\sqrt\pi}{2}\sqrt v\right].
$$
最后一常数由 $\int_0^1\sqrt{\log(1/s)}ds$ 代 $s=e^{-t}$ 得到 $\Gamma(3/2)=\sqrt\pi/2$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 非零向量 $t_i=\varepsilon_i$ 与各符号完全对齐，故 $Z(t)-Z(0)=n^{-1}\sum_i\varepsilon_i^2=1$，上确界恒为 $1$。虽然距离 $d_n(t,0)=1$，增量的指数矩是 $e^\lambda$，例如在 $\lambda=1$ 时超过了固定增量的上界 $e^{1/(2n)}$。给定该集合后，它的非零元素已经暴露了所有符号，不能再按独立公平符号计算条件指数矩。

</div>

<div data-mb-solution="ch10-ex06-answer" data-mb-for="ch10-ex06">

**练习 10.6 解。** $t_j,t_k$ 恰在 $|j-k|$ 个坐标上不同，所以 $d_n(t_j,t_k)=\sqrt{|j-k|/n}$。令 $s=\lfloor nu^2\rfloor+1$，取前缀长度为 $0,s,2s,\ldots,\lfloor n/s\rfloor s$ 的迹作中心。对每个 $j\in\{0,\ldots,n\}$，最近的左侧中心长度与 $j$ 相差至多 $s-1\le nu^2$，对应距离至多 $u$。这是一个大小为 $\lfloor n/s\rfloor+1$ 的内部网。由 $s>nu^2$，其大小不超过 $1+u^{-2}$。当 $u<n^{-1/2}$ 时，$s=1$，构造保留了所有前缀。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 前三对的第二列秩是 $2,4,1$，其中两对不超过 $3$，故 $\widehat C_4(3/4,3/4)=2/4=1/2$。另一项第一列只收进 $\lfloor4(0.70)\rfloor=2$ 个名次，第二列全部收进，故也是 $1/2$。有限秩分布的第一边缘是阶梯函数，不是连续的均匀分布。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 联合事件是任一单列事件的子事件，所以至多为 $\min(u,v)$；它又是两个事件的交，概率至少为 $u+v-1$，并且当然非负。取 $U$ 均匀、$V=U$，得到上界。取 $V=1-U$，所求事件是 $1-v\le U\le u$，长度 $\max(0,u+v-1)$，得到下界。两个例子都具有连续均匀边缘，却都没有平面联合密度。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 以最大并列秩计数，三个秩为 $2,2,3$，没有秩不超过 $1$ 的观测，故在 $u=1/3$ 的边缘值为 $0$，不是 $1/3$。若试图用第一个顺序统计量 $Q_n(1/3)=0$ 作分界，原分布的样本经验值 $F_n(0)=2/3$，并不等于 $\lfloor n/3\rfloor/n$；于是式 (11.2) 的逆向计数等式以及把秩矩形直接换成两个经验分位数的做法都可能失败。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 设 $0<\alpha<1$，取 $t=\sqrt{\log(2(n+1)^2/\alpha)/(2n)}$，右端恰等于 $\alpha$。因此半径 $3t+8/n$ 有至少 $1-\alpha$ 的同时覆盖率。同一目标是所有矩形概率，估计值和真值都在 $[0,1]$，所以也可把此半径截在 $1$ 并把区间端点截在 $[0,1]$；过大的原始半径只说明这个上界在小样本下没有筛选能力。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 严格逆序使第二列的秩为 $n+1-R_i$。若 $a=\lfloor nu\rfloor,b=\lfloor nv\rfloor$，合格的第一列秩正落在从 $n+1-b$ 到 $a$ 的整数区间，所以 $\widehat C_n(u,v)=\max(0,a+b-n)/n$。总体在边缘均匀化后满足 $V=1-U$ 几乎处处：条件于连续的 $X$，严格递减时 $\Pr(Y'\le Y\mid X)=\Pr(X'\ge X\mid X)=1-F_X(X)$。故 $C(u,v)=\max(0,u+v-1)$。两个下取整使括号内至多少 $2/n$，而正部函数的 Lipschitz 常数为一，所以 $0\le C-\widehat C_n\le2/n$，不需概率事件。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 真百分位的固定矩形概率为 $uv=1/12$，故根号尺度方差为 $(1/12)(11/12)=11/144$。秩法在一阶中减去 $v(A-u)$ 和 $u(B-v)$，只留下 $(A-u)(B-v)$，故方差为 $(1/3)(2/3)(1/4)(3/4)=1/24$。在独立情形，原联合误差可以拆成这两个居中边缘项与乘积项，三者两两不相关；两次扣除确实少掉了两个正的噪声来源。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 第一列的相关因子为 $1/4-(1/4)(3/4)=1/16$，第二列的因子为 $1/2-(1/2)^2=1/4$，相乘得协方差 $1/64$。每点的方差都是 $(1/4)(3/4)(1/2)(1/2)=3/64$，故相关系数为 $1/3$。两列独立只使计算分块，格点间仍共享同一份配对样本，二元高斯极限在这两个点并不独立。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 两列秩完全相同，所以估计等于 $\min(\lfloor nu\rfloor,\lfloor nv\rfloor)/n$，即 $\lfloor n\min(u,v)\rfloor/n$。总体 copula 是 $\min(u,v)$，因而任一点的误差绝对值至多 $1/n$，乘 $\sqrt n$ 后仍趋零。折角破坏的是通常微分公式的适用条件，并不保证另一个非退化随机分布必然出现：这里秩正好消掉了共同的一列波动。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** $D$ 的方差为 $2(1-1/2)(1/2)(1/2)=1/4$，故 $\mathbb E|D|=(1/2)\sqrt{2/\pi}$。由于 $H$ 中心，极限 $H-\theta|D|/2$ 的均值是 $-\sqrt{2/\pi}/8$。它不仅不是中心的，由例中的独立性与三阶中心矩可知甚至不是偏移后的正态；只用一个常规高斯误差条无法反映这种朝一侧叠入的随机偏差。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 主要 Bernstein 项为 $O(\sqrt{(h_n+2/n)\log(n+1)})$，余下两项分别为 $O(\log(n+1)/\sqrt n)$ 与 $4/\sqrt n$。若 $h_n=1/(\log(n+1))^2$，首项是 $O(1/\sqrt{\log(n+1)})$，因此仍趋零；失败概率没有变化。若 $h_n=1/\sqrt{\log(n+1)}$，首项的上界反而是 $(\log(n+1))^{1/4}$ 量级，同一论证不够；这只说明所用网格并集界太粗，不能反过来说真实的增量上确界必不趋零。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解。** 经验均值为二，中心化读数为 $(-2,0,2)$，乘子和是 $2(\xi_3-\xi_1)/\sqrt3$。若为标准高斯，条件分布是 $N(0,8/3)$。若乘子是公平符号，和取 $-4/\sqrt3,0,4/\sqrt3$，概率依次为 $1/4,1/2,1/4$，平方平均仍为 $8/3$。所以条件协方差相同不意味着有限样本的尾部或分位数相同。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解。** 两个指示的乘积等于较小阈值的指示。故经验协方差为
$$
\begin{pmatrix}3/16&1/16\\1/16&3/16\end{pmatrix}.
$$
求两项之差时，条件方差是 $3/16+3/16-2(1/16)=1/4$，也就是经验区间比例为 $1/2$ 时伯努利变量的方差。分别用两套独立乘子会丢掉协方差，结果变为 $3/8$，高估了这里的差值误差。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解。** 中心化后每项为 $c-P_nh=0$，所以条件方差为零。不中心化会得到 $c\,n^{-1/2}\sum_i\xi_i$，其条件方差是 $c^2$。而原样本均值始终等于常数 $c$，没有抽样误差，只有中心化版本符合这一点。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解。** 去掉经验均值后，第二指标等于第一指标中心化值的两倍，协方差矩阵为
$$
v_n\begin{pmatrix}1&2\\2&4\end{pmatrix}.
$$
方向 $(-2,1)^\top$ 的内积每次都恰为零，方差也为零。它是秩一协方差；高斯条件分布可直接在一条直线上表示，不必求这个奇异矩阵的逆。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解。** 每个已观测位置的指示都为一，所以 $P_nh_n=1$；给定任一份有限样本，总体连续分布给该有限集合的质量为零，所以 $Ph_n=0$。于是原经验差的根号尺度是 $\sqrt n$。乘子却只看到所有中心化值 $1-1=0$，故永远为零。定理 13.2 的函数是预先固定的；这里每次都用同一批数据决定新的指标，不能从固定函数的联合极限得到它的有效性。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解。** 阈值从小到大，只访问 $0,2/3,1$，因为第一个跳跃同时遇到两个一。布朗桥在 $0,1$ 处固定为零，所以条件最大值的分布是 $|B(2/3)|\stackrel d=|N(0,2/9)|$。若三点互异，还要访问时刻 $1/3$，最大值变成对 $B(1/3),B(2/3)$ 的绝对值两者取大，而不是只用一个位置。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解。** 经验比例可达到的只有 $0,\widehat p,1$（允许重复），故条件分布为 $|N(0,\widehat p(1-\widehat p))|$。由大数律，极限是 $|N(0,p(1-p))|$，当 $p=0$ 或 $1$ 时退化成零。此时所有样本一致且经验分布恰等于总体分布，临界值为零的带也必然覆盖。若名义水平小于一，实际覆盖为一，不能由有原子的极限分布强求名义水平恰好取到。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解。** 有连续原分布时，$n=2$ 的经验时刻是 $0,1/2,1$，所以乘子最大值是 $|N(0,1/4)|$。其 $0.95$ 分位数为 $z_{0.975}/2$，带的半宽为 $w=z_{0.975}/(2\sqrt2)\approx0.693$。设样本顺序统计量为 $U_{(1)}\le U_{(2)}$。经验分布对均匀总体的最大偏差是
$$
\max\{U_{(1)},\,1/2-U_{(1)},\,U_{(2)}-1/2,\,1-U_{(2)}\}.
$$
由于 $w>1/2$，中间两项自动不超过 $w$，覆盖等价于 $U_{(1)}\le w$ 且 $U_{(2)}\ge1-w$。失败事件是两点都超过 $w$ 或两点都小于 $1-w$，两事件互斥且各有概率 $(1-w)^2$。实际覆盖率为 $1-2(1-w)^2\approx0.811$，不是名义的 $0.95$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解。** 若变换为严格递增的 $\varphi$，则 $\mathbf1_{\{\varphi(X_i)\le\varphi(t)\}}=\mathbf1_{\{X_i\le t\}}$。所以在对应门槛上，每个中心化指标和每次乘子和都原样保留；扫描所有新门槛时也只可能访问原样本排序中的同样累计组，故最大值不变。但新坐标里的数字 $t$ 若不是原门槛的像值，就未必筛中同一批记录。例如施加 $\varphi(x)=2x$ 后，新坐标的门槛一对应旧坐标的 $1/2$，它不一定给旧门槛一的比例。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解。** 累计概率为 $0,1/5,1/2,1$，所以 $S_F=\max(|B(1/5)|,|B(1/2)|)$，协方差矩阵为
$$
\begin{pmatrix}4/25&1/10\\1/10&1/4\end{pmatrix}.
$$
独立替代会删掉 $1/10$，矩阵行列式由 $3/100$ 改为 $4/100$，使原点处的联合密度改变。小阈值 $t$ 时最大值不超过 $t$ 的概率就是方块 $[-t,t]^2$ 上的联合积分，除以 $4t^2$ 趋于原点密度；因此两种最大值分布确实不同，不能靠边缘方差相同来校准共同置信带。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** $A=\{1,2\}$，第三坐标的间隙为 $1$，所以 $\Delta=1$。第一个扰动给向量 $(2.1,1.8,1.3)$，最大值增量和 $g_A(h)$ 都是 $0.1$。第二个扰动给 $(2.1,1.8,2.3)$，实际增量为 $0.3$，而 $g_A(h)$ 仍为 $0.1$。这次 $\|h\|_\infty=1.3>1/2$，第三坐标已足以越过原有最高均值，命题的邻域条件不适用。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** 在 $(0,-1)$ 处只有第一个坐标活动，极限为 $Z_1$，分布函数 $\Phi(x)$，零处为 $1/2$。在 $(0,0)$ 处二者并列，极限是 $\max(Z_1,Z_2)$。由于两坐标独立，分布函数是 $\Pr(Z_1\le x,Z_2\le x)=\Phi(x)^2$，零处为 $1/4$。即使向量误差的分布不变，最大值映射的局部行为也会换掉整个误差律。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** 两分量之和的期望为零，而 $Z_1-Z_2$ 是 $N(0,2)$，其绝对值的期望为 $2/\sqrt\pi$。因此最高坐标的期望为 $1/\sqrt\pi$。固定取某条线、或用两个坐标的固定线性组合，其中心高斯误差的期望都为零，遗漏了“每次挑较大的一个”带来的正的极限位置偏移。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** 三个概率分别为 $\tfrac12\Phi(0)=1/4$、$\tfrac12\Phi(1)$、$\tfrac12\Phi(2)$，第三个并不使用负数 $-2$，因为计算条件时要交换领先的坐标。当领先量的绝对值变大，概率单调升向 $1/2$：落后的一条线更难超过基准，条件事件渐渐只取决于领先坐标的增量是否为负。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 样本均值及任何经验重抽均值的两坐标都完全相同，故最大值就是第一坐标，不论是否重抽。单坐标的条件自助极限定理给正确的均值误差律。函数在整个平面上仍有折角；改变的是扰动只落在对角线 $(h,h)$，而方向导数对这种扰动就是线性映射 $h$。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 只有 $n^{-1/4}$ 同时趋零且乘 $\sqrt n$ 后发散。$n^{-1/2}$ 乘 $\sqrt n$ 恒为一，$n^{-2/3}$ 乘后趋零；固定 $0.1$ 虽比抽样尺度大，却不趋零。例取 $\mu=(0,-0.05)$，真实只有第一坐标最高；第二坐标的样本间隙以趋于一的概率落在 $0.1$ 内，于是固定阈值会选中它。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** 在两轴并列时，总是选中样本最大值所在的轴，因为它与自己的间隙为零。两轴都选中的条件是 $|\sqrt n(\widehat\mu_{n,1}-\widehat\mu_{n,2})|\le\sqrt n a_n$。差值趋于 $N(0,2)$。第一个阈值的极限是 $2\Phi(1/\sqrt2)-1$；第二个的右端缩到零且极限连续，所以概率趋于零。即使后一种很少同时留下两轴，集合也不会为空。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** $\lfloor n^{1/2}\rfloor$ 与 $\lfloor\log n\rfloor$ 都趋于无穷，且与 $n$ 的比趋零。$\lfloor n/2\rfloor$ 的比不趋零；$25$ 不趋于无穷，这两种都不满足所证条件。符合时，重抽中用 $\sqrt{k_n}$ 得的是拟模拟的极限尺度，换算**原**样本估计的差值须除以 $\sqrt n$，而不是重抽的尺寸。否则把较小重抽样本的人为波动带进了原估计的误差条。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 真实局部极限为 $\max(Z_1,Z_2-1)$，分布函数 $\Phi(x)\Phi(x+1)$；宽阈值模拟的是 $\max(Z_1,Z_2)$，分布函数 $\Phi(x)^2$。前一条曲线对每个有限 $x$ 都严格更高，所以真实极限的中位数严格更小。后者的中位数可写成 $\Phi^{-1}(1/\sqrt2)$；前者是使 $\Phi(x)\Phi(x+1)=1/2$ 的唯一实数。比较分布函数即可，不需要数值求根。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 当 $\mu$ 各坐标全相等时，令 $h=(\widehat\mu_n-\mu)/b_n$，由常数平移与正齐次性，$T_{\mathrm{diff},n}^*=m(h+W_n^*)-m(h)$，这次不需任何邻域事件。由 Lipschitz 性与 $m(0)=0$，它与 $m(W_n^*)$ 之差的绝对值至多 $2\|h\|_\infty=2\|\widehat\mu_n-\mu\|_\infty/b_n$。若 $\sqrt n b_n=1$，只知道这个量依概率有界，不能保证趋零；实际上用普通重抽向量时正好复现第十五章的移动中心增量。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

两指数相等，所以 $F_\beta-m=\log(2)/\beta$；两个 $\omega_j$ 都是 $1/2$，梯度即 $(1/2,1/2)$。Hessian 为 $\frac{\beta}{4}\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$，坐标绝对和等于 $\beta$。一般维数下若所有 $x_j=m$，间距恰是 $\log(p)/\beta$，因此不能在同一个函数形式和同一个 $\beta$ 下给所有输入去掉这一维数项。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

独立时最大值的分布函数为 $\Phi(x)^p$，求导为 $p\phi(x)\Phi(x)^{p-1}$，所以 $G(x)=p\Phi(x)^{p-1}$ 单调不减，且 $G(0)=p\,2^{1-p}$。完全同向时最大值等于那一个标准正态，密度仅是 $\phi(x)$。两个例子边际相同，但联合事件的概率分别是乘积和单次概率，故不能按边际把它们当成一样。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

最大值是 $|W|$，所以 $P(0<|W|\le d)=2\Phi(d)-1=2\phi(0)d+o(d)$。单个标准正态的正窄窗概率为 $\Phi(d)-1/2=\phi(0)d+o(d)$。绝对值把两边的密度都折到正半轴，常数变为两倍但仍是线性窗长，引理允许这个常数，并不要求协方差满秩。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

乘积阶为 $n^{-1/6}n^{2a/3}=n^{2a/3-1/6}$。当 $a<1/4$ 时趋零；$a=1/4$ 时只有常数阶的上界，再大时只能依靠概率差不超过一。这个上界在后两种情况下没有提供收敛信息，却没有给一个非零下界，因此不能反推出真实分布不相近。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

用 $H_{t,\epsilon}$，有 $P(M_X\le t)\le \mathbb EH_{t,\epsilon}(X)\le\mathbb EH_{t,\epsilon}(Z)+D\le P(M_Z\le t+2\epsilon)+D$。用 $H_{t-2\epsilon,\epsilon}$，有 $P(M_X\le t)\ge \mathbb EH_{t-2\epsilon,\epsilon}(X)\ge\mathbb EH_{t-2\epsilon,\epsilon}(Z)-D\ge P(M_Z\le t-2\epsilon)-D$。两个固定宽度区间只对参考向量计概率，各至多 $A$，取两边即得幅度 $D+A$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

把待替换的一项记为 $D/\sqrt n$。条件于 $W$，展开为
$$
H(W)+n^{-1/2}\sum_j \partial_jH(W)D_j
+\frac1{2n}\sum_{j,k}\partial_{jk}H(W)D_jD_k+\mathrm{Rem}.
$$
$D$ 与 $W$ 独立，故条件均值仍是零，线性项消失；二次项由 $D$ 的二阶矩决定，协方差相同且均值都是零使两边二次项相减为零。若协方差有差，条件差还有 $\frac1{2n}\sum_{j,k}\partial_{jk}H(W)(\Sigma_X-\Sigma_Y)_{jk}$，不能归入三阶余项。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

若 $K\sim\operatorname{Binomial}(n,1/2)$ 表示正号个数，每个坐标、因而最大值，都等于 $(2K-n)/\sqrt n$。参考高斯的协方差全为一，所有坐标可取同一个标准正态，最大值为该正态。$n=4$ 时样本最大值不超过零的概率为 $(1+4+6)/16=11/16$，参考概率为 $1/2$，差为 $3/16$。增加完全相同的坐标不会增加实际的比较数，只会使通用上界中用到的名义维数变大。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

均值为 $(1/3,0)$；原始二阶矩阵的对角是 $1,2/3$，非对角抵消为零。中心化协方差从原始读数减去外积 $\overline V\overline V^\top=\operatorname{diag}(1/9,0)$，因此乘子协方差为 $\operatorname{diag}(8/9,2/3)$。不中心化则第一项误用为 $1$。两份条件协方差用的都是 $1/3$ 乘二阶和，并没有改用 $1/(3-1)$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

好数据事件上临界值被夹在参考分位数 $q_Z(0.94)$ 和 $q_Z(0.96)$ 之间。最坏地计入真实最大值与高斯分布的差 $0.02$ 和坏事件 $0.01$，得区间 $[0.94-0.02-0.01,0.96+0.02+0.01]=[0.91,0.99]$。在好数据事件上，两个确定阈值与随机阈值的包含关系逐样本成立，即便临界值与样本最大值完全相关，也不破坏这一夹逼。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

$\kappa>0$ 时 $\ell,\Lambda\asymp n^\kappa$。以 $B$ 有界代入，(18.1) 的四次根内为 $O(n^{5\kappa-1/2})$，故 $\kappa<1/10$ 足够。若 $\kappa<1$，$D_\delta=O(n^{(\kappa-1)/2})$，所以 (18.2) 的界为 $O(n^{(5\kappa-1)/6})$，在 $\kappa<1/5$ 时趋零。要求两环都通过时，初等逐项替换的 $1/10$ 较严格；不是协方差估计先成为瓶颈。

</div>

## 第十九章

[返回本章](19_indexed_hoeffding_projection_and_degenerate_tails.md)

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

$\theta_h=\mu^2$，$p_h(x)=\mu(x-\mu)$，退化核是 $(x-\mu)(y-\mu)$。由独立性与 $E X^2=1$，
$$
 \operatorname{Var}(U_n(h))
   =\frac{4\mu^2(1-\mu^2)}n+
     \frac{2(1-\mu^2)^2}{n(n-1)}.
$$
$\mu=0$ 时首项为零，故乘 $\sqrt n$ 后方差趋零，非平凡波动在 $n$ 尺度。此时 $(\sum_i X_i)^2=n+2\sum_{i<j}X_iX_j$，所以 $nU_n=( (\sum_i X_i/\sqrt n)^2-1)/(1-1/n)$，趋向 $Z^2-1$，而不是正态。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

令 $z=x-\mu$，第一种的总体平均为 $2\mu$，投影为 $z$；第二种的条件平均是 $z^2+m_2$，总体平均 $2m_2$，故投影为 $z^2-m_2$。交叉协方差是 $E[z(z^2-m_2)]=m_3$；两个方差分别为 $m_2,m_4-m_2^2$。联合极限协方差因（19.1）的系数为
$$
 4\begin{pmatrix}m_2&m_3\\m_3&m_4-m_2^2\end{pmatrix}.
$$
有限方差的退化部分在这个尺度上趋零。中心分布若对称便有 $m_3=0$，从而极限里的两个坐标独立（可能有退化坐标）；这不是声称有限样本的两个量独立。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

有 $\binom52=10$ 个前块。对给定点对，要恰有一端被选，可先选哪一端（两种），再从其余三个点选另一个前块点（三种）。成功概率 $6/10=3/5$。跨块共有六对，故随机跨块平均再取期望时，每对权重是 $(3/5)/6=1/10$，得到全对平均。若固定划分，不跨块的对权重变成零：例如给五个点标不同编号，令对称核只在同一块的某一特定对上为一，固定跨块平均为零，全对平均是 $1/10$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

$a=1000$、$b=1001$，而 $\tfrac12\log(200000)$ 大于六且小于七，故 $j=7$。所求界为 $56e/\sqrt{1000\cdot1001}$，约 $0.152$。若 $m_n=n^4$、失败率固定，则 $j=O(\log n)$ 且 $\sqrt{ab}$ 与 $n$ 同阶，所以界为 $O((\log n)/n)$，除以 $n^{-1/2}$ 后趋零。这说明许多个退化余项可一并忽略，但还未给出各自一阶投影最大值的分布。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

未符号化的跨块和恒等于 $ab$，其 $L^2$ 范数也是 $ab$。乘双符号后，跨块和成为 $(\sum_i\epsilon_i)(\sum_\ell\eta_\ell)$，两括号独立且二阶矩分别为 $a,b$，故范数只有 $\sqrt{ab}$。当两块都很大，这两者不能由一个与样本量无关的因子连接。再取 $h(x,y)=x+y$ 且 $E X=0$、$E X^2=1$。它总体中心，但条件于后块时每行的条件均值为后块样本之和，通常不为零。无符号的跨块和方差是 $b^2a+a^2b$，符号化后因不同符号对正交而是 $2ab$；平方根比随 $n$ 增长，仍不能直接对称化。

</div>

## 第二十章

[返回本章](20_u_quantile_inversion_and_degenerate_limits.md)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

$g=1/(2a)$ 在长度 $2a$ 的区间上，$\int g^2=1/(2a)$；（20.3）给 $a^2/3$。样本均值由中心极限定理也有方差 $a^2/3$。普通中位数由单样本反演给 $1/[4g(\mu)^2]=a^2$。相同的渐近方差并不意味着有限样本等同。例如三个不同样本的配对中位数是两端的平均，将样本线性缩放到 $[0,1]$ 后，两端 $u<v$ 的联合密度为 $6(v-u)$：三个样本中有六种端点的安排，中间一个落在 $(u,v)$ 的概率是 $v-u$。两端平均的均值由对称性为 $1/2$，二阶矩为
$
 \frac{6}{4}\int_0^1\int_0^v(u+v)^2(v-u)\,du\,dv=\frac{11}{40}.
$
归回原尺度后方差为 $4a^2(11/40-1/4)=a^2/10$。而此时样本平均的方差为 $a^2/9$，所以两者的有限样本分布不同。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

正态下 $\int g^2=1/(2\sqrt\pi\,\sigma)$，可由 $\int e^{-z^2}\,dz=\sqrt\pi$ 算出，故配对中位数的渐近方差为 $\pi\sigma^2/3$。Laplace 情形由对称性，$\int g^2=2(4b^2)^{-1}\int_0^\infty e^{-2x/b}\,dx=1/(4b)$，给配对中位数方差 $4b^2/3$。普通均值的渐近方差是原分布的方差 $2b^2$，普通中位数的渐近方差是 $1/[4g(\mu)^2]=b^2$。在这个例子里配对中位数介于两者之间；它并不在每种模型里都同时胜过两者。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

$h_\mu$ 是均值 $1/2$ 的指示量，单对方差 $1/4$。每输入的投影方差都是 $1/12$，由单对正交分解得退化方差 $1/4-2/12=1/12$。于是（19.2）给
$$
 \operatorname{Var}F_n(\mu)=\frac1{3n}+\frac1{6n(n-1)}.
$$
假装 $\binom n2$ 次独立会得到 $1/[2n(n-1)]$，实际与假想之比为 $(2n-1)/3$。$n=2$ 时只有一对，比值是一；随着 $n$ 增长，独立的假设漏掉的是数倍于配对自身误差的共享记录效应。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

$q=1/4$，所以 $c_1=1/\pi$、$c_2=0$、$c_3=-1/(3\pi)$。中心核平方积分是 $\operatorname{Var}(h_q)=1/4$，其正交展开每个 $k$ 有两项，故 $2\sum_k c_k^2=1/4$。每个括号的方差是 $2+2=4$，而共同的 $-1/2$ 在方差中贡献 $1/4$，于是极限方差为 $\sum_k c_k^2=1/8$。这是极限随机变量的方差，不需要额外断言 $n(q_n-q)$ 的二阶矩收敛。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

配对读数为零当且仅当两观察均为零，其概率恰好 $1/4$，故总体分位数 $q=0$。若零值样本数为 $K$，则 $F_n(0)=K(K-1)/[n(n-1)]$，且它与 $(K/n)^2$ 的差绝对值不超过 $1/(n-1)$。由二项中心极限定理，
$$
 \sqrt n(F_n(0)-1/4)
 =\sqrt n(K/n-1/2)(K/n+1/2)+o_p(1)
 \Rightarrow N(0,1/4).
$$
因极限在零无原子，$F_n(0)\ge1/4$ 的概率趋向一半。此事件上 $q_n=0$，否则 $q_n=1$，不能依概率趋于零。若 $p=1/5$，大数律使 $F_n(0)$ 以趋一的概率超过 $1/5$；因此 $q_n$ 依概率趋于零，仍没有正导数下的连续正态波动。区别在分位点所处的台阶位置。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

分布函数之差在 $[-1,0),[0,2),[2,3)$ 上依次为 $1/3,-1/3,1/3$，其他地方为零。面积给 $1/3+2/3+1/3=4/3$。同一均匀变量的下、中、上三分之一分别配对 $(-1,0),(2,0),(2,3)$，搬运距离为 $1,2,1$，其平均也为 $4/3$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

在 $[0,1)$，经验和总体的分布函数之差绝对值是 $|K/4-1/2|$，窗长度为一，故这就是 $W_1$。$K=0$ 或 $4$ 合计概率 $2/16$，距离 $1/2$；$K=1$ 或 $3$ 合计概率 $8/16$，距离 $1/4$；$K=2$ 时距离零。于是期望为 $(2/16)(1/2)+(8/16)(1/4)=3/16$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

取 $R=n^{2/3}$，两段上界分别为
$$
n^{-1/2}\int_1^R x^{-3/4}\,dx=4(n^{-1/3}-n^{-1/2}),\qquad
2\int_R^\infty x^{-3/2}\,dx=4n^{-1/3}.
$$
从 $(2n)^{2/3}$ 开始，每点的超尾概率至多 $1/(2n)$，因此计数为零的概率至少一半。于是远尾给出下界 $\tfrac12\int_{(2n)^{2/3}}^\infty x^{-3/2}\,dx=(2n)^{-1/3}$，与总上界是同一阶。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

无样本区域的下界只能从 $x\ge\sqrt{2n}$ 积分 $\frac12x^{-2}$，值为 $1/(2\sqrt{2n})$。要看到对数，取 $\sqrt2\le x\le\sqrt n$，在这里 $p\le1/2$ 且 $np\ge1$，二项波动给至少 $c n^{-1/2}x^{-1}$。积分的对数跨度为 $\frac12\log(n/2)$，这一段比最远的尾巴更重要。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

$J_F=\int_0^1\sqrt{x(1-x)}\,dx=\pi/8$，可用 $x=(1+\cos\theta)/2$ 换元得到。乘命题 21.2 的 $\sqrt{2/\pi}$，极限为 $\sqrt{2\pi}/8$。平移保持所有点间距，故不改极限；整体尺度乘三把任一耦合代价乘三，反向缩回去也成立，所以距离和常数都乘三。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

点质量之间只有一个耦合，实际 $W_1$ 是 $1/2$。两点均是各自格心，到父节点 $(1/2,1/2)$ 的两条边在最大坐标距离下各长 $1/4$，精确树路程也是 $1/2$。通用式 (22.1) 则为末端压缩界 $1/2$ 加 $2^{-1}$ 乘两个格的总差二，给 $3/2$；它在本例多算了压缩和较松的边长。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

两种测度的每个单坐标边际都在 $0,1$ 各放一半，故这两项一维运输距离均为零。但两种支持是 $\{(0,0),(1,1)\}$ 与 $\{(0,1),(1,0)\}$，任一跨支持的最大坐标距离都等于一。所以联合 $W_1=1$。这里不同的是坐标的配对关系，不是单个坐标的值怎样分布。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

$n=2^{12}$ 且 $d=3$，取 $J=4$。压缩项为 $1/16$。其余上界为 $4096^{-1/2}\sum_{j=1}^4 2^{j/2}=(6+3\sqrt2)/64$，所以总上界为 $(10+3\sqrt2)/64$。其中最细层有 $2^{12}$ 个格，与样本数刚好相等。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

只需在 $n(2r)^d<1$ 的区域考虑 $f(r)=r-n2^d r^{d+1}$，其导数为 $1-(d+1)n2^d r^d$。唯一内点最大值在 $r_*=[(d+1)n]^{-1/d}/2$，此时括号是 $d/(d+1)$。故下界为 $\frac{d}{2(d+1)}[(d+1)n]^{-1/d}$。代 $d=3,n=64$ 得 $3/(8\sqrt[3]{256})$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

由 $e^{-2nu^2}\le0.01$，可取 $u=\sqrt{\log100/(2n)}$，是 $n^{-1/2}$ 阶。四维均匀总体距离的期望由几何下界和分层上界夹在 $n^{-1/4}$ 阶，衰减更慢；概率估计只约束在后一个较大期望值周围超出多少，不说明距离本身也是 $n^{-1/2}$。

</div>


## 第二十三章

[返回本章](23_m_dependent_empirical_clt_and_block_covariance.md)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

瞬时方差为一，相邻两点只共用一个 $\epsilon_t$，故 $\Gamma(\pm1)=1/2$，更远为零。长期方差 $K=1+1/2+1/2=2$，有限块归一方差为 $1+2(1-1/\ell)(1/2)=2-1/\ell$。有限块比长期少了跨块边界的相邻贡献。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

差分和望远镜相消：$\sum_{t=1}^n Z_t=(\epsilon_n-\epsilon_0)/\sqrt2$，其方差恒为一。块长 $\ell$ 时归一方差 $1/\ell$，所以 $K=0$，虽然每秒的瞬时方差仍是一。也可从 $\Gamma(\pm1)=-1/2$ 加上 $\Gamma(0)=1$ 得到。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

$\Gamma(0)=I_2$；$\Gamma(1)=\mathbb E[Z_0 Z_1^\top]$ 唯一非零的是第一行第二列的一，因为两处同时是 $\epsilon_0$。加上转置后 $K$ 四个元素均为一，两根为二和零。块内两个坐标的和仅差块尾与块首之前的两个输入，因此归一的差趋零，极限只剩共同方向。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

展开平方得差为 $\mathbb E[\bar W\bar W^\top]/\ell$，显然正半定。其迹 $\mathbb E\|\bar W\|^2/\ell\le Cn\ell/B^2=O(\ell/n)$。在一维独立且 $\ell=1$ 时，$\bar W=\bar Z_n$ 的方差恰为 $1/n$，于是未中心化的期望为一，中心化版本的期望为 $1-1/n$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

块长一时协方差估计就是普通样本方差（除数 $n$）；由有限相依的加权方差界，平均平方和平均值分别一致，所以它只能趋向瞬时方差一，漏掉相邻贡献。块长 $n$ 时只有一块，中心化之后该块恒为零，估计也恒为零。两种做法都不是目标的长期方差二。

</div>

## 第二十四章

[返回本章](24_block_multiplier_and_moving_block_bootstrap.md)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

乘子的条件均值零，协方差为 $(B\ell)^{-1}\sum_i(W_{i,\ell}-\bar W)(W_{i,\ell}-\bar W)^\top$。移动块每段均匀抽到这张中心表中的一个向量，相互独立，故归一和也有均值零和同一协方差。不同的是，高斯乘子总给条件高斯律；移动块只有有限多种可能抽法，其条件分布是离散的。即便协方差相同也不会因此成为同一个分布。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

新向量是原块乘子乘 $\sqrt\ell$，条件协方差变成 $\ell\widehat K_\ell$。在 $K$ 方差严格为正的方向，该方向的条件标准差比正确值大约 $\sqrt\ell$ 倍，但真实根号样本量误差在此方向具有有限极限方差。校准不再使用同一个误差尺度。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

独立点乘子估到普通样本方差的极限一，因而根号样本量阈值趋于标准正态 $z_{0.975}$。实际 $\sqrt n\,\bar Z_n$ 极限是方差二的正态，覆盖概率趋于 $2\Phi(z_{0.975}/\sqrt2)-1<0.95$。遗漏的是两个相邻读数共用的冲击，不是乘子的正态分布本身选错了。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

$n-1$ 个长度二的块中，两端各被算一次，其余时点两次。因此 $\bar W/2=[Z_1+Z_n+2\sum_{t=2}^{n-1}Z_t]/[2(n-1)]$。减去 $\bar Z_n$ 是 $[\bar Z_n-(Z_1+Z_n)/2]/(n-1)$。只有两端均值恰好等于总体样本均值时两中心才一样，否则是非零的边界权重差。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

真正的绝对最大值是 $|Z|$，临界值 $z_{1-\alpha/2}$。若误用独立标准正态，两坐标都不超出的概率变为 $[2\Phi(q)-1]^2$，阈值需取 $\Phi^{-1}((1+\sqrt{1-\alpha})/2)$。由于 $\sqrt{1-\alpha}>1-\alpha$，它更大且带来保守覆盖。忽略相依方向不一定总把区间做窄。

</div>


## 第二十五章

[返回本章](25_uniform_empirical_process_with_finite_dependence.md)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

三组是 $\{1,4,7\}$、$\{2,5,8\}$、$\{3,6\}$，权重依次为 $\sqrt{3/8},\sqrt{3/8},1/2$。同组的三个或两个最大值使用不相交的 $W$ 集合，故组内独立。但 $X_1$ 与 $X_2$ 共用 $W_2,W_3$。当 $0<x<1$ 时，同时不超过 $x$ 的概率是 $x^4$，因为 $W_1,\ldots,W_4$ 都须不过线；两边各自的概率是 $x^3$，乘积 $x^6$ 不等于 $x^4$。所以这两个坐标以及各自所在的时间组都不能当作独立。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

条件于 $X=0$，有 $U=pV$，均匀于 $(0,p)$；条件于 $X=1$，有 $U=p+(1-p)V$，均匀于 $(p,1)$。两段的混合权恰等于区间长度，故总体均匀。实阈值的访问集只有 $\{0,p,1\}$，其余 $u$ 虽然参与了均匀化，但没有实阈值把它们当作 $F(x)$。独立时 $Z$ 是布朗桥，两端均为零，故最大误差极限是 $|N(0,p(1-p))|$，不是全区间的布朗桥最大绝对值。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

$X_t\le0$ 等价于 $W_{t+1}\le W_t$，概率 $1/2$。相邻两次都不过线等价于三项按指定方向排序，连续独立且可交换，六种顺序等概率，联合概率 $1/6$。因此一阶自协方差是 $1/6-1/4=-1/12$；相隔至少两步时指标独立。长期方差为 $1/4+2(-1/12)=1/12$，比独立边缘的 $1/4$ 小。这与最大值例题抬高波动的方向相反；相依长度只限定哪些协方差可能非零，不决定其符号。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

若先要求 $X_t\le x$、再要求 $X_{t+1}\le y$，三项门槛依次为 $x,x,y$，联合概率 $x^2y$；反向比较时门槛变成 $y,x,x$，概率相同。于是两份一阶滞后各贡献 $x^2y-x^2y^2$，零阶贡献 $x^2-x^2y^2$。相加为 $x^2(1+2y-3y^2)=x^2(1-y)(1+3y)$。取 $x=y$，与 $x^2(1-x^2)$ 比，方差比为 $(1+3x)/(1+x)$。它随阈值从接近一增长到接近二，不是把全部阈值统一乘上两倍。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

在（25.5）中令 $2(k+1)\exp[-2ns^2/(m+1)]=0.05$。半宽取
$$
 e=\frac1{60}+\sqrt{\frac{\log(2440)}{600}},
$$
横过整个实轴报告 $[\max(0,F_n(x)-e),\min(1,F_n(x)+e)]$，同时覆盖概率至少 $0.95$。证明仅需组内独立以控制单组指数矩，组间通过 Hölder 合并，网格上再用并集界，均未假设跨组独立。此保证也适用于看完曲线再指定某个 $x$。

</div>

## 第二十六章

[返回本章](26_dependent_quantile_curve_and_inverted_bands.md)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

两个真分位为 $x=1/2$ 和 $y=3/4$，相应密度为 $1$ 和 $3/2$。长期核的交叉项为 $x^2(1-y)(1+3y)=13/64$，除以两密度乘积得 $13/96$。对角核同样除以密度平方，得矩阵
$$
 \begin{pmatrix}5/16&13/96\\13/96&13/64\end{pmatrix}.
$$
独立时交叉核换回 $p(1-q)=7/64$，故交叉分位协方差变为 $7/96$。独立不会使两个分位互不相关，因为两道阈值仍使用同一份样本。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

没有潜在均匀变量恰好碰巧相同的情形，两个相邻窗口的最大值相同恰是共享项 $W_{t+1}$ 是三项中最大一项，概率 $1/3$。相距至少两步的最大值由不同窗口生成，彼此独立且无原子，故几乎必然不相等。任何重复读数的所有出现时间必须在长度为一的跨度以内，最多计两次。因此经验分布的每一跳不超过 $2/n$；只要 $n\ge2$，借前两点相等的事件可知这上界有正概率达到。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

令 $U_i=F(X_i)$，它们独立均匀，实数立方根保持次序，所以 $Q_n(1/2)=[2(U_{(\lceil n/2\rceil)}-1/2)]^{1/3}$。由定理 4.2 应用于均匀分布的中位数，$\sqrt n(U_{(\lceil n/2\rceil)}-1/2)\Rightarrow N(0,1/4)$。因此 $n^{1/6}Q_n(1/2)\Rightarrow Z_0^{1/3}$，其中 $Z_0\sim N(0,1)$，立方根按实值取。真中位数是零，且 $f(0)=0$；近中位数时累计误差是横向误差的三次方，不能用正密度的一阶线性关系代替。所得极限非退化，所以这一缩放捕捉到实际波动。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

在概率 $1/4,1/2,3/4$，经验下分位分别为 $2,4,4$，因为分别取第 $1,2,3$ 个顺序位置。代入（26.4）得到
$$
 (-\infty,4],\qquad [2,4],\qquad [4,9].
$$
第一个区间的左概率已经到零，所以不能仅从这条带的下端给有限的左界；最后一个区间的右概率恰到一，经验分位仍取最大读数 $9$；只有超过一时才用无穷右界。第二、第三位置同为 $4$ 并不妨碍下分位反演。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

指数边缘在该分位处的密度是 $f(Q(p))=\lambda(1-p)$。于是两个宽度首项分别是 $8d/(\lambda\sqrt n)$ 和 $8d/(3\lambda\sqrt n)$，前者恰为后者三倍。只要满足定理所需的固定 $m$-相依与平稳性，这个宽度结论不要求独立；相依模式会影响为了置信覆盖该选的 $d$，不是同一个 $d$ 下的密度因子。若 $p_n\to1$，则 $f(Q(p_n))\to0$，固定分位区间上的正下界失效，且 $p_n+e_n$ 甚至可能超过一。因此不能把这条宽度结论直接代到这样的端点序列。

</div>


## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

将单纯形的指定坐标减去 $t$，剩余质量为 $1-t$，体积缩放比 $(1-t)^{N-1}$。故 $0\le t\le1$ 时尾概率恰为 $(1-t)^{N-1}$。取 $N=5,t=1/4$，得到 $(3/4)^4=81/256$；这里无需考虑其他坐标是否超阈。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

概率为 $F(X_{(6)})-F(X_{(2)})=D_3+D_4+D_5+D_6$，$N=8,r=4$，按（27.3）服从 Beta$(4,4)$，密度 $140x^3(1-x)^3$。均值 $4/8=1/2$，用（27.2）的四项方差加十二个有序协方差，得到 $4(8-1)/(8^2\cdot9)-12/(8^2\cdot9)=1/36$。端点虽随机，排序后的联合密度已经把这种随机性算入；所选秩是预先指定的，而非哪个间距最大便选哪个。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

代公式（27.4），当 $t=1/3$ 时仅有 $j=0,1,2$ 的正项基数：
$$
 1-4(2/3)^3+6(1/3)^3=(27-32+6)/27=1/27.
$$
当 $t=1/2$ 时，两个坐标同时严格超过阈值不可能，所以得到 $1-4(1/2)^3=1/2$。注意 $t$ 在单纯形的分界处仍可直接代入，零体积项为零。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

所有 $N$ 项同时超过 $t\ge0$，将每个坐标减去 $t$ 后总和为 $1-Nt$。故 $\mathbb P(L_N>t)=(1-Nt)_+^{N-1}$。对固定 $x\ge0$，取 $t=x/N^2$，得到尾概率 $(1-x/N)_+^{N-1}\to e^{-x}$，所以 $N^2L_N$ 弱收敛于标准指数分布。相比最大的空档约 $\log N/N$，最小者量级 $1/N^2$，二者缩放不同。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

由 $10(1-t)^9\le0.05$ 解得 $t_\alpha=1-(0.005)^{1/9}$，约 $0.445$。因此概率至少 $0.95$ 的事件上，每个不含样本的区间概率质量至多 $t_\alpha$。若该区间落在密度下界为 $2$ 的区域，其概率质量至少为长度的两倍，故长度至多 $t_\alpha/2$（约 $0.222$）。没有密度下界时，小概率质量可分布在很长的物理区间内；例如在长平坦区间密度为零，长度完全不受该概率阈值约束。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

由（28.1）得 $\mathbb E G_3=1/2$，$\operatorname{Var}(G_3)=8/(16\cdot5\cdot6)=1/60$。乘三的统计量 $T_3$ 均值为 $3/2$、方差为 $9/60=3/20$，二阶矩为 $3/20+9/4=12/5$。也可直接用四次矩与交叉矩：$\mathbb E G_3^2=4(8)/(4\cdot5\cdot6)=4/15$，乘九仍得 $12/5$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

由 $\sqrt N(T_N-2)/2$ 的标准正态极限，上尾近似临界值为 $2+2(1.645)/20=2.1645$。观测 $2.20$ 超过此值，按该近似检验在 $0.05$ 水平拒绝均匀性。其有限样本水平不由中央极限定理精确保证；若需要有限样本误差，可以利用（27.1）下的联合分布计算精确概率或独立校准，而不能把正态近似的 $0.05$ 直接当精确尾概率。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

展开 $(N^{-1}\sum E_i^3)/B_N^3$ 在 $(6,1)$，梯度为 $(1,-18)$，影响变量为 $E_i^3-6-18(E_i-1)=E_i^3-18E_i+12$。其方差可用（28.3）或直接对平方取期望：
$$
 6!-36\cdot4!+24\cdot3!+324\cdot2!-432+144
 =360.
$$
因此极限是 $\mathcal N(0,360)$。尾部指数变量独立，但归一化的 $D_i=E_i/S$ 共享同一个总和（且总和固定为一）；假设原间距独立会抹去随机分母产生的线性项。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

$q(u)=1+b\cos(2\pi u)>0$，两端保持 $Q(0)=0,Q(1)=1$。利用一周期余弦积分为零、平方积分为 $1/2$，有 $\int q^2=1+b^2/2$。按（28.4），统计量趋于 $2+b^2$，与均匀的极限差 $b^2$。$b=1/2$ 时为 $9/4=2.25$，差 $1/4$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

令 $Q_a(u)=u+a u(1-u)$，可逐点检查 $1-Q_a(1-u)=Q_{-a}(u)$。若 $U$ 均匀，$1-U$ 也均匀，故从 $Q_a$ 总体抽样后将各观测反射 $x\mapsto1-x$，得到 $Q_{-a}$ 总体的独立样本。排序使原来的各个间距在反射后顺序恰好反转，平方和保持不变。因此两个分布的统计量在每个 $N$ 同分布，尽管 $a\ne0$ 时总体不同。平方间距可检出一类均匀性偏离，却不能据其单值还原密度的位置结构。

</div>


## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

两个特征均值分别为 $(1,1)$ 与 $(-1,1)$，差为 $(2,0)$，故距离为二、平方距离为四。第一特征已经区分两者，而平方特征本身在两处分布相同，对差异不作贡献。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

两个同分布独立样本分别都在同一个固定点，因此 $k_1(0,0)=k_1(a,a)=1$；交叉核值为 $e^{-a^2/2}$。由（29.3），平方距离是 $2-2e^{-a^2/2}$。当 $a=0$ 时为零，当 $|a|\to\infty$ 时趋二；尽管两点几何距离可以无界，高斯核特征的范数有界，故核距离也有界。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

对任意概率测度 $P$，特征均值 $\mu_P=\int1\,dP=1$，故任意两分布距离都为零。另一方面该核确实半正定，因为任意实系数的核二次型等于 $(\sum_i a_i)^2\ge0$。核半正定保证存在内积表示，但不保证从分布到平均特征的映射单射。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

特征范数恒为一而两平均特征为零，故 $v_P=v_Q=1$。总体平方距离为零，由命题 29.5，经验平方距离期望为 $2/n$。因为真距离为零，这同时就是经验距离与真距离之差的均方误差，恰为 $2/n$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

令 $a=|\varphi_P(\omega_0)-\varphi_Q(\omega_0)|>0$。由特征函数连续性，存在 $\omega_0$ 的开球 $B$，使得所有球内频率的差的绝对值大于 $a/2$。由于高斯频率测度非退化，$\nu_s(B)>0$。由（29.4），$D_s(P,Q)^2\ge(a^2/4)\nu_s(B)>0$，从而距离严格为正。该论证没有要求已知分布的高阶矩。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

三个无序内积分别为二、负一、负二，和为负一，乘 $2/[3(3-1)]=1/3$ 得 $U_3=-1/3$。另一表示中差值总和为二、平方和为六，所以 $(2^2-6)/6=-1/3$。去掉自身内积项之后，统计量不再是某个向量的平方范数，因而有限样本值允许为负。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

特征值为一和三，极限变量为 $(Z_1^2-1)+3(Z_2^2-1)$，其中 $Z_1,Z_2$ 独立标准正态。每个中心化平方均值零、方差二。因此总均值为零，方差 $2(1^2+3^2)=20$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

取 $G=(Z,0)^\top$，其中 $Z$ 标准正态。由（30.5），极限变量为 $(Z+2)^2+9-1=(Z+2)^2+8$。其均值为 $1+2^2+8=13$，也就是 $\|h\|^2=13$。协方差为零的方向在此只贡献确定的位移平方九。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

$n=2$ 时 $U_2(s)=s_1s_2$。四个符号对 $(+,+),(+,-),(-,+),(-,-)$ 分别给 $1,-1,-1,1$，观察值为一，达到或超过者有两项，故 $p_{\rm sign}=1/2$。若只计严格大于观察值，就错误得到零；相同统计量可能有正概率，保守随机化必须保留这些同值项（或在同值组内使用独立均匀随机化）。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

对任意 $i,j$，$|W_i^\top W_j|\le\|W_i\|\|W_j\|\le4$，平方至多十六。由命题 30.6 证明中的条件二阶矩公式，

$$
 \operatorname{Var}_s(U_n(s)\mid(W_i))\le
 \frac4{n^2(n-1)^2}\frac{n(n-1)}2\,16
 =\frac{32}{n(n-1)}.
$$

若观察统计量超过 $1/2$，上尾比例不超过条件概率 $\mathbb P_s(|U_n(s)|\ge1/2\mid(W_i))$。Markov 不等式给上界 $\min(1,128/[n(n-1)])$。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

独立符号给条件特征函数 $\cos(u/\sqrt3)^2\cos(2u/\sqrt3)$，负的第三个样本不改变余弦。条件均值零，条件方差为 $(1^2+2^2+(-1)^2)/3=2$，即 $C_3$。这里不减原标签下的样本均值平方：随机符号均值已是零，而且翻转以后，原标签的样本均值不是需要从条件和中扣掉的量。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

标准差 $\sigma=2$，标准化局部偏移 $h/\sigma=1$。令 $z=\Phi^{-1}(0.975)$，则（31.5）的功效为 $1-\Phi(z-1)+\Phi(-z-1)$。对固定 $z>0$，$\mathbb P(|Z+c|>z)$ 关于 $c>0$ 的导数为 $\phi(z-c)-\phi(z+c)>0$，因 $|z-c|<z+c$。所以代入 $c=1$ 大于 $c=0$ 的 $0.05$，无须用数值表来判断严格性。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

两个极限可分别写成 $T_0=Z^2-1$、$T_h=Z^2-1+c^2$。若 $q$ 是 $\chi_1^2$ 的 $1-\alpha$ 分位数，拒绝概率极限是 $\mathbb P(Z^2>q-c^2)$。当 $c^2\ge q$ 时该概率为 1，包括 $c^2=q$，因为正态在零点无原子；若 $c^2<q$，在 $Z^2\le q-c^2$ 上的概率为正，故不等于 1。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

此时 $\widehat p_B=(1+M)/20$，其中 $M$ 是 19 次模拟中至少和观察值一样大的次数。拒绝等价于 $(1+M)/20\le1/20$，也就是 $M=0$。条件于样本，$M\sim\operatorname{Binomial}(19,p_{\rm sign})$，所以拒绝概率等于 $(1-p_{\rm sign})^{19}$。相同的统计值被计入 $M$，不能当作观察项更极端。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

观测的每个不等编号乘积恒为 $1/n^2$，所以 $T_n(\mathbf1)=n U_n=1/n$。翻符号后只有当所有符号相同时，$\left|\sum_i s_i\right|$ 取最大值 $n$，故 $p_{\rm sign}=2/2^n\to0$。 $\Sigma=0$ 且 $\sqrt n\,\Delta_n=1/\sqrt n\to0$，两类统计量都趋于零，极限分布在阈值有原子，不满足定理的条件。秩仍能区分所有符号同向与其余样本；把小量全部压成同一个极限值会丢掉这个比较。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

$A_\rho=\operatorname{diag}(1/2,1/5)$，故 $V=4/2+1/5=11/5$。迹项 $1/2+4/5=13/10$，括号为 $11/5-13/10=9/10$。迹项独立于符号，改变比较值的零点而不改变秩。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

两个标准化偏移为 $2/\sqrt1=2$、$3/\sqrt9=1$，故 $V_h$ 同分布于 $(Z_1+2)^2+(Z_2+1)^2$，为自由度二、非中心参数 $5$ 的非中心卡方。坐标乘二使协方差乘四、偏移乘二，比例仍是 $2,1$；非中心参数不变。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

代入（32.3）得到 $V_0\stackrel{\mathcal D}=Z_2^2/2+100Z_3^2/101$，而 $V_h\stackrel{\mathcal D}=4+Z_2^2/2+100Z_3^2/101$。零噪声只说尺度极限的高斯变量在第一坐标恒为零，不排除局部偏移 $h$ 有该坐标的成分；有正则时分母由 $\rho=1$ 提供，所以其平方移位是常数 4。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

冻结方向只让全正和全负两种符号达到观察值，$p=2/2^8=1/128$。重新选方向后每个变换的统计量等于 1，$p=1$。正确办法计算的是单一函数 $f(w)=\|Z_n(\mathbf1)\|^4$ 在每个输入 $sw$ 上的值；再翻任意固定符号，只会重排全部这些值。群秩论证要求比较时执行同一函数，而非要求函数内部选中的方向本身保持不变。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

变换后 $C_n'=BC_n B^\top$、$Z_n'=BZ_n$。无正则时 $(C_n')^{-1}=B^{-\top}C_n^{-1}B^{-1}$，代入二次式所有 $B$ 抵消。正交时 $BC_nB^\top+\rho I=B(C_n+\rho I)B^\top$，仍可同样抵消。非正交反例：标量 $n=2,\ w_1=\sqrt2,w_2=0$，任一符号给 $C_n=1,Z_n^2=1$。若 $\rho=1$，比较值是 $1/2$；取 $B=2$ 后，$C_n'=4,(Z_n')^2=4$，比较值改为 $4/5$。这说明固定欧氏正则项未按一般线性变换同步缩放，不表示这个一维例中的比较秩也必改变。

</div>


## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

原样本的三项 $i/3-u_{(i)}$ 是 $7/30,4/15,1/5$，所以 $D^+=4/15,D^-=1/3-1/5=2/15$，$V_n=2/5$。加 $0.2$ 并取模后，排序为 $(0,0.3,0.6)$，对应三项 $1/3,11/30,2/5$，故 $D^+=2/5,D^-=0$，和仍为 $2/5$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

由 $V_n=1/n+\max a_i-\min a_i$，下界立即成立。等号要求 $a_i$ 恒定，即 $u_{(i+1)}-u_{(i)}=1/n$。从最后一点绕到第一点的距离 $1+u_{(1)}-u_{(n)}$ 也因前 $n-1$ 个间距之和为 $(n-1)/n$ 而等于 $1/n$。反之，等间距点的 $a_i$ 均相同。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

$s>t$ 时弧为 $[s,1)\cup[0,t)$，所以 $\Delta$ 为 $G_n(1)-G_n(s)+G_n(t)-G_n(0)=G_n(t)-G_n(s)$。补弧由 $t$ 走回 $s$（用同样的半开约定），它与原弧合为全圆；因总偏差为零，两者偏差恰好互为相反数。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

练习 33.1 就给出一例：普通统计量由 $4/15$ 变为 $2/5$，而 Kuiper 统计量仍为 $2/5$。事后按任意规则选择剪口不会改变 Kuiper 的统计量；若同样改变普通统计量，不能再把它当成在一个事先固定的零点下算出的数来用原来临界值。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

有 $\sup g_1\le\sup g_2+\epsilon$ 和 $\inf g_1\ge\inf g_2-\epsilon$，故 $\operatorname{osc}(g_1)\le\operatorname{osc}(g_2)+2\epsilon$。互换角色给相反不等式。取 $g_2=0$，让 $g_1$ 在两个位置分别达到 $\epsilon$ 和 $-\epsilon$（例如 $g_1(t)=\epsilon\sin(2\pi t)$），则范数距离为 $\epsilon$ 而极差差为 $2\epsilon$，达到等号。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

必须有 $a>\ell$ 且 $a<r-u$。当 $r>\ell+u$ 时，这是长度 $r-\ell-u$ 的区间，否则无可行长度。令 $\ell=L,u=U$ 后取期望，并由 Tonelli 交换指示函数积分与期望，得 $\int_0^r\mathbb P(L<a,U<r-a)\,da=\mathbb E(r-R)_+$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

逐项求导得光滑函数 $\sqrt{2\pi}\pi^2r^{-3}\sum_{k\ge1}k^2e^{-\pi^2k^2/(2r^2)}$。而对正部函数，点在 $R=r$ 时右导数是 1、左导数是 0；由有界收敛，$G'_+(r)-G'_-(r)=\mathbb P(R=r)$。光滑级数的两导数一致，所以差为零。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

首项为 $2(4r^2-1)e^{-2r^2}$。当 $r\ge1$，其余项绝对和可由常数乘 $r^2e^{-8r^2}\sum_{m=2}^\infty m^2e^{-2(m^2-4)}$ 上界，故除以首项后趋零。首项又与 $8r^2e^{-2r^2}$ 等价。只保留 $e^{-2r^2}$ 给对数尺度，却遗漏了发散的乘子 $8r^2$，比例不趋一。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

$r-G(r)=\sqrt{\pi/2}-2r\sum_{m\ge1}e^{-2m^2r^2}$，级数项随 $r\to\infty$ 整体趋零（例如 $r\ge1$ 时提取 $re^{-2r^2}$，其余有统一可和上界）。因为 $r-G(r)=\mathbb E\min(R,r)$，被积变量递增到 $R$，单调收敛直接给 $\mathbb ER=\sqrt{\pi/2}$，不先假设均值有限。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

用小 $r$ 的热迹导数式，其 $k=1$ 项为 $\sqrt{2\pi}\pi^2r^{-3} e^{-\pi^2/(2r^2)}$。其余项相对首项有额外因子 $e^{-\pi^2(k^2-1)/(2r^2)}$，其和趋零，因此首项给渐近等价式。应优先用热迹导数式，小 $r$ 时只需很少正项；在大 $r$ 尾式中反算很小的分布函数则会出现接近 1 的量相减。

</div>


## 第三十五章　两条经验分布曲线相差多少：把平方距离交给秩路径

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

组标签路径有六条。前两个秩来自同一组的两条路径，其 $D_k$ 可取 $(2,4,2,0)$ 或反号，平方和 $24$，得到 $T=3/8$。其余四条在第二秩时平衡，第一、第三秩的差绝对值均为二，平方和 $8$，得到 $T=1/8$。概率分别为 $1/3,2/3$，均值 $5/24=(N+1)/(6N)$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

每个位置标签指标的均值为 $p=n/N$、方差为 $p(1-p)$；两个位置同时为第一组的概率是 $n(n-1)/[N(N-1)]$，所以其协方差是 $-p(1-p)/(N-1)$。求前 $k$ 项和的方差得 $kp(1-p)(N-k)/(N-1)$。因此 $\mathbb E\sum_k D_k^2=nm\sum_k k(N-k)/(N-1)=nm N(N+1)/6$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

第一并列组中第一组标签数 $b=0,1,2$ 的概率为 $1/6,4/6,1/6$。组末 $D_2=4b-4$，第二组末 $D_4=0$，故整数代价为 $2(4b-4)^2$。统计量以概率 $1/3$ 取 $1/2$、概率 $2/3$ 取零。无并列时还包括前两个单项秩各自的贡献，而这里整个相同值组只用同一个跳后差。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

$k<r$ 时 $D_k=-k$，$k\ge r$ 时 $D_k=N-k$，所以
$$
T(r)=\frac{\sum_{k<r}k^2+\sum_{k\ge r}(N-k)^2}{(N-1)N^2}.
$$
将 $r$ 改成 $r+1$，分子变化为 $r^2-(N-r)^2=N(2r-N)$，先负、再正，两端由反序对称取得同一最大值。中点附近为最小；若 $N$ 偶数，中间相邻两秩并列最小。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

无并列时，跳前代价为 $\sum_k D_{k-1}^2$，跳后代价为 $\sum_k D_k^2$，因 $D_0=D_N=0$ 两者相等。若 $n=m=2$，最小值只出现在第一组一个样本中，其余三个合并值都相同，那么第一个组后 $D_1=2$、最后 $D_4=0$。跳后代价为 $1\cdot2^2=4$，跳前则把 $2^2$ 放在大小三的后一组、代价为 $12$，两者不同。

</div>

## 第三十六章　当两组分布只差一点点，平方秩距离看到的是哪一段偏离

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

均值为 $\int_0^1 u(1-u)du=1/6$。由高斯四阶矩，$\operatorname{Cov}(B(u)^2,B(v)^2)=2K(u,v)^2$，故方差为
$$
2\int_0^1\int_0^1 K(u,v)^2\,du\,dv
=4\int_0^1\int_0^v u^2(1-v)^2\,du\,dv
=\frac{4}{3}\int_0^1 v^3(1-v)^2\,dv=\frac1{45}.
$$

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$\delta=e_2/\sqrt2$，因此只有 $d_2=\sqrt{\lambda(1-\lambda)/2}$ 非零。第二项从 $\lambda_2Z_2^2$ 变为 $(\sqrt{\lambda_2}Z_2-\sqrt{\lambda(1-\lambda)/2})^2$；其他项分布不变。均值在 $1/6$ 上增加 $\int d^2=\lambda(1-\lambda)/2$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

展开 $\int(B-d)^2=\int B^2-2\int d B+\int d^2$。后项是常数；中心高斯三阶矩为零，故前两随机项不相关。线性项的方差为 $4\int_0^1\int_0^1 d(u)K(u,v)d(v)\,du\,dv$，加上无漂移方差即可。遗漏 $-2\int dB$ 会误以为只平移均值，不改方差。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

漂移系数 $\sqrt{nm}/N=\sqrt{(n/N)(m/N)}$ 趋零。只要两个样本各自仍趋无穷，经验过程近似适用，而随机部分第一组的权重 $\sqrt{m/N}\to1$、第二组的权重 $\sqrt{n/N}\to0$，因此该局部模型的极限又是平方桥。若小样本量不趋无穷，其剩下来的经验过程并不会趋于布朗桥，这时不能重复这一结论。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

两组经验分布一致趋于各自的 $U(u)=u$ 与 $G(u)$，因此
$$
T_{n,m}/N\xrightarrow{\mathrm P}\lambda(1-\lambda)\int_0^1(u-G(u))^2\,dH(u),
\qquad H(u)=\lambda u+(1-\lambda)G(u).
$$
这里第二组仍取支撑在 $[0,1]$ 上的连续分布。若 $G$ 与 $U$ 不同，连续性使平方差在某个正长度区间严格正；$H$ 在那里至少有均匀部分 $\lambda$ 给的正质量，故极限大于零。

</div>


## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

指示项给 $\sqrt2(\cos(j\pi U_i)-\cos(j\pi))/(j\pi)$，而 $\sqrt2\int_0^1u\sin(j\pi u)\,du=-\sqrt2\cos(j\pi)/(j\pi)$。相减得 $\sqrt2\cos(j\pi U_i)/(j\pi)$；每个余弦积分为零。积化和差给 $\int_0^1\cos(j\pi u)\cos(\ell\pi u)du$ 在 $j\ne\ell$ 时为零、在 $j=\ell$ 时为 $1/2$，故协方差为 $\lambda_j\mathbf1_{\{j=\ell\}}$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

协方差是 $1/4-3/16=1/16$，两个方差均为 $3/16$，故相关为 $1/3$。分别除以正的时间标准差本来就是由协方差得到相关系数的步骤；这样能统一单个时刻的边缘变异，不能使跨时间相关消失。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

由 $C_n(t)=Z_n(t)-tZ_n(1)$，尾部的时间最大范数至多是 $Z_n$ 尾部最大范数的两倍。结合（37.2）和 Markov 不等式得到
$$
 P(\sup_t\|(I-P_m)C_n(t)\|_H>\epsilon)
 \le\frac{16}{\pi^2 m\epsilon^2}.
$$
所给阈值需要 $m\ge 8000/\pi^2$，例如 $m=811$ 即足够。这只是用最大不等式作的保守截断界。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

对各坐标 $B_j(t)=W_j(t)-tW_j(1)$，与各 $W_\ell(1)$ 的协方差为零：当 $j=\ell$ 时相减得到 $t-t=0$，否则两个布朗运动独立。任意有限个时间与坐标的联合向量是高斯的，因此这些有限向量彼此独立。路径连续、$H$ 可分，稠密的有理时刻与可数基坐标生成相应的 Borel 信息；由有限组的独立推广到两个完整对象即得。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

对 $u\le v$，$K(u,v)=u(1-v)$，故 $\iint K^2=(2/3)\int_0^1v^3(1-v)^2\,dv=1/90$。它等于 Hilbert–Schmidt 范数平方 $\sum_j\lambda_j^2$。标准正态平方的方差为 2；（37.3）的各项独立且平方系数可求和，得到方差 $2(\sum_j\lambda_j^2)^2=1/4050$。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

有 $\sum_{i\le k}Y_i=k\widehat F_{1:k}$、$\sum_{i\le n}Y_i=k\widehat F_{1:k}+(n-k)\widehat F_{k+1:n}$。代入即得 $\sqrt n\,t(1-t)(\widehat F_{1:k}-\widehat F_{k+1:n})$。固定一个 $u$，共同分布下未加权差的方差为 $F(u)(1-F(u))(1/k+1/(n-k))$；靠近两端时较小的那组样本会放大方差。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

对 $0\le u<1$，三个指标值恰是 $1,1,0$ 的一个排列。观测顺序 $001$、$100$ 都使未归一化的最大绝对偏差为 $2/3$，而 $010$ 为 $1/3$。每种顺序等概率，故 $T_3^\pi=4/27$ 的概率为 $2/3$，$T_3^\pi=1/27$ 的概率为 $1/3$。对应上尾包含等号的 $p$ 值分别为 $2/3$、$1$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

最大点的信号损失不超过 $2(0.01)=0.02$。左侧斜率为 $0.3(2/3)=0.2$，所以若估计偏左，距离至多 0.1；右侧斜率的绝对值为 $0.3(1/3)=0.1$，若偏右则至多 0.2。无方向时可给出 0.2。两个阈值不同正是候选切分两侧的样本份额不同所致。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

桥中心化，故展开平方后交叉项的期望为零。$\int_0^1(u-u^2)^2\,du=1/30$；由 $\kappa_\rho(t)$ 在左右分别为 $t(1-\rho)$ 和 $\rho(1-t)$，积分得 $\int_0^1\kappa_\rho(t)^2\,dt=\rho^2(1-\rho)^2/3$。所以均值增加 $d^2\rho^2(1-\rho)^2/90$。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

两条实测序列都在第 4 项使未归一化偏差达绝对值 2，因而 $T_8=1/2$。在任意排列中，第 $k$ 项的绝对偏差最多为 $\min(k,8-k)/2$；因此只有第 4 项可能达到 2，且必须前四项全同。只有所给的两条顺序达到该最大值，故 $p=2/\binom84=1/35$，会在 $0.05$ 水平上必然拒绝。这些数据的共同边缘掩盖了整个顺序并不具有交换性的事实。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 因 $\sum_iX_i^2=n$，完整平方删去对角后给 $nU_n=\frac n{n-1}[(n^{-1/2}\sum_i X_i)^2-1]$。极限为 $Z^2-1$，且核的平方范数为一，故精确方差是 $2n/(n-1)$。保留对角时 $nV_n=(n^{-1/2}\sum_iX_i)^2$，极限变成 $Z^2$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 极限为 $2(Z_1^2-1)-(Z_2^2-1)$，两个标准正态独立。方差为 $2(2^2+1)=10$，四阶累积量为 $48(2^4+1)=816$。普通正态的四阶累积量为零，所以即使选相同的均值和方差也不能精确替代。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 余核的平方范数为 $\sum_{k>K}1/k^2\le1/K$，而 $2n/(n-1)\le4$，故 $nU_n$ 余项均方不超过 $4/K$。控制二阶误差用的是平方和；极限随机级数的各项独立且中心化，方差可加，因而不需要 $\sum_k|\lambda_k|$ 收敛。此例的绝对和确实发散。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** $P$ 无原子，$i\ne j$ 时 $X_i=X_j$ 的概率为零，故 $U$ 只看见秩一核 $g\otimes g$，极限是 $Z^2-1$。对角期望为 $\mathbb E[g(X)^2+3]=4$，所以 $nV_n$ 的极限是 $Z^2+3$。积分算子看不到在 $P\otimes P$ 下为零的 $3\mathbf1\{x=y\}$ 部分。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 对核 $g(x)+g(y)$，有序配对平均正是 $2n^{-1}\sum_i g(X_i)$。乘上 $n$ 和系数 $an^{-1/2}$，得到 $2a n^{-1/2}\sum_i g(X_i)$。秩一部分还用同一个中心极限定理中的和来平方，另减由大数律趋于一的平方项，因此联合极限给 $Z^2-1+2aZ$。当 $a\ne0$，第一项是第二项的非恒定可测函数，故不能独立；虽如此，两项协方差为零，因为标准正态的奇数阶矩为零。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** $n=2$ 时 $nU_n^\star=2c\xi_1\xi_2$，条件均值为零、方差为 $4c^2$。零对角矩阵 $H$ 的特征值为 $c,-c$。分母 $n-1=1$，故条件律也可写为 $c(Z_1^2-Z_2^2)$，方差为 $c^2(2+2)=4c^2$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 原矩阵 $xx^{\mathsf T}$ 的对角都是一，删去对角后即 $H=xx^{\mathsf T}-I$。因 $\|x\|^2=n$，$H$ 在 $x$ 方向的特征值为 $n-1$，在其正交补上为 $-1$。故条件律为 $Z_1^2-(n-1)^{-1}\sum_{j=2}^n Z_j^2$，方差为 $2+2/(n-1)$。第二项的大数律极限为一，故整式趋于 $Z_1^2-1$；这里条件律甚至不依赖具体观测到的符号序列。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 代入 $t=1/2$，$z=0$ 时模为 $2^{-1/4}$，$z=1$ 时则为 $2^{-1/4}e^{-1/4}$。只减一个给定数据时的期望，对应特征函数乘一个单位复数因子，不改变模，所以仍无法把后一种波动调成前一种。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 给定样本，$X_i^\#-\bar X_n$ 条件均值为零，方差是 $1-\bar X_n^2\to1$，且有界。于是这些中心读数的 $n^{-1/2}$ 倍和有条件标准正态极限，其平方值的样本均值有条件概率极限一（条件方差以 $1/n$ 控制）。按删去对角的平方展开，$nU$ 条件趋于 $Z^2-1$，不出现 $2Z_nW_n^\#$ 项。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 由二阶矩公式，余项的无条件二阶矩为 $\frac{2n}{n-1}\cdot0.01\le0.04$。若检验函数为 $1$-Lipschitz，条件期望差的绝对值至多余项的条件绝对均值。再对样本取期望，用 Cauchy–Schwarz，得到平均绝对值不超过 $\sqrt{0.04}=0.2$。

</div>
