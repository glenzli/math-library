# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 因为偶数坐标的方差为零，对每个 $m\ge1$，
$$
X_{2m}=\sum_{k=1}^m\frac{g_{2k-1}}{\sqrt{k(k+1)}}e_{2k-1}.
$$
利用 $1/[k(k+1)]=1/k-1/(k+1)$，从 $k=1$ 开始的全和为 $1$，从 $k=m+1$ 开始的尾和为 $1/(m+1)$。总方差有限，可以应用定理 1.2 的式（1.3），得到
$$
\mathbb E\|X\|^2=1,\qquad
\mathbb E\|X-X_{2m}\|^2=\frac{1}{m+1}.
$$
对非负随机变量 $\|X-X_{2m}\|^2$ 用马尔可夫不等式，得到
$$
\mathbb P(\|X-X_{2m}\|>\varepsilon)
\le \min\left\{1,\frac{1}{(m+1)\varepsilon^2}\right\}.
$$
对固定的 $\varepsilon>0$，此上界趋于零。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 记 $Z_N=\langle X_N,h\rangle$、$Z=\langle X,h\rangle$，以及
$$
v_N=\sum_{n=1}^N a_nh_n^2,\qquad
v=\sum_{n=1}^{\infty}a_nh_n^2.
$$
由于 $h_n^2\le\|h\|^2$ 且总方差有限，$v_N$ 递增到有限值 $v$。有限和 $Z_N$ 服从 $\mathcal N(0,v_N)$。为看清这一点，令 $c=(\sqrt{a_n}h_n)_{1\le n\le N}$。独立标准高斯向量 $(g_1,\ldots,g_N)$ 的联合密度只依赖于欧氏范数，因此在正交变换下不变：变换保持范数，且雅可比行列式的绝对值为 $1$。若 $c\ne0$，取第一行为 $c/\|c\|$ 的正交矩阵，则 $Z_N$ 与 $\|c\|g_1$ 同分布，而 $\|c\|^2=v_N$。若 $c=0$，则 $Z_N=0$。

由柯西–施瓦茨不等式和定理 1.2 的式（1.3），
$$
\mathbb E|Z_N-Z|^2\le \|h\|^2\sum_{n>N}a_n\longrightarrow0.
$$
若 $v=0$，则所有 $Z_N$ 都为零，上式给出 $Z=0$ 几乎处处。若 $v>0$，则充分大的 $N$ 有 $v_N>0$。记 $\Phi$ 为标准正态的分布函数。对任意 $t\in\mathbb R$ 和 $\delta>0$，令 $p_N=\mathbb P(|Z_N-Z|>\delta)$。马尔可夫不等式给出 $p_N\to0$。在 $|Z_N-Z|\le\delta$ 上，$Z_N\le t-\delta$ 蕴含 $Z\le t$，而 $Z\le t$ 蕴含 $Z_N\le t+\delta$，故
$$
\Phi\left(\frac{t-\delta}{\sqrt{v_N}}\right)-p_N
\le\mathbb P(Z\le t)
\le\Phi\left(\frac{t+\delta}{\sqrt{v_N}}\right)+p_N.
$$
先令 $N\to\infty$，再令 $\delta\downarrow0$。由 $\Phi$ 的连续性，$\mathbb P(Z\le t)=\Phi(t/\sqrt v)$。这给出了所求的分布。

特别地，$\mathbb E\langle X,h\rangle^2=v$。对 $h+k$、$h$、$k$ 分别用这个二阶矩公式，再展开平方，得到
$$
\mathbb E[\langle X,h\rangle\langle X,k\rangle]
=\sum_{n=1}^{\infty}a_nh_nk_n.
$$
这里乘积可积是因为两个因子都有有限二阶矩；右侧绝对收敛是因为 $|h_nk_n|\le\|h\|\|k\|$ 且 $\sum_n a_n<\infty$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 设 $S_N=\sum_{n=1}^{N}Y_n^2$，则 $S_N$ 非负且递增。与定理 1.2 的证明一样，单调收敛给出
$$
\mathbb E S=\sum_{n=1}^{\infty}\mathbb E Y_n^2<\infty,
\qquad S=\lim_{N\to\infty}S_N.
$$
故 $A=\{S<\infty\}$ 的概率为 $1$。在 $A$ 上取 $Y=(Y_n)_{n\ge1}$，在 $A^c$ 上取 $Y=0$。每个 $\pi_N(Y)$ 都是可测的有限维向量，因为其各坐标是 $\mathbf{1}_A Y_n$。所以 $Y$ 对柱集的原像可测；由命题 1.5，$Y$ 对所有 Borel 集的原像可测。最后，$\|Y\|^2=S$ 几乎处处成立，所以 $\mathbb E\|Y\|^2=\sum_n\mathbb E Y_n^2$。

反例取样本空间 $\mathbb N$，所有子集可测，且 $\mathbb P(\{m\})=2^{-m}$。令 $Y_n(m)=2^{n/2}\mathbf{1}_{\{m=n\}}$。对每个样本 $m$，只有第 $m$ 个坐标非零，因此该序列属于 $\ell^2$，长度平方为有限数 $2^m$。然而每个 $\mathbb E Y_n^2=2^n2^{-n}=1$，所以二阶矩之和无穷。这个例子也说明，长度平方几乎处处有限，并不保证其期望有限。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 取定理 1.2 中的 $a_n=2^{-n}$，得到坐标独立的向量 $X$。所用的总方差为 $\sum_{n=1}^{\infty}2^{-n}=1$，所以 $\mathbb E\|X\|^2=1$。再取一个标准高斯实随机变量 $g$，令 $u=(2^{-n/2})_{n\ge1}$、$Y=gu$。由于 $\|u\|^2=1$，映射 $t\mapsto tu$ 是从 $\mathbb R$ 到 $\ell^2$ 的连续映射，所以 $Y$ 是 $\ell^2$ 值随机向量。它的第 $n$ 个坐标为 $2^{-n/2}g$，服从 $\mathcal N(0,2^{-n})$，且 $\mathbb E\|Y\|^2=\mathbb E g^2=1$。

取柱集 $C=\{x\in\ell^2:x_2=2^{-1/2}x_1\}$。$Y$ 的坐标满足该等式，故 $\mathbb P(Y\in C)=1$。对 $X$，该等式几乎处处等价于 $g_2=g_1$。由练习 1.2 题解中的有限高斯和计算，$g_2-g_1$ 服从 $\mathcal N(0,2)$，有连续密度，所以 $\mathbb P(X\in C)=0$。因此两个分布虽有相同的单坐标边缘分布，却有不同的前两个坐标的联合分布。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 令 $p=\mathbb P(|g_1|\ge1)$。标准高斯密度处处为正，所以 $0<p<1$。对每个 $j\ge1$，选正整数 $L_j$ 使 $(1-p)^{L_j}\le2^{-j-1}$。把坐标依次分成互不相交的有限块 $I_1,I_2,\ldots$，其中第 $j$ 块有 $L_j$ 个坐标。令
$$
B_j=\{x\in\ell^2:\max_{n\in I_j}|x_n|\ge1\},
\qquad C_m=\bigcap_{j=1}^{m}B_j.
$$
每个 $B_j$ 和 $C_m$ 都只依赖有限个坐标，所以是柱集。按定义 1.4 在包含第 $j$ 块的首段上计算，由式（1.1）的独立性有 $q(B_j^c)=(1-p)^{L_j}$。对前 $m$ 块使用有限次并集的概率上界，得到
$$
q(C_m)\ge1-\sum_{j=1}^m q(B_j^c)
\ge1-\sum_{j=1}^m 2^{-j-1}\ge\frac12 .
$$
若 $x$ 属于所有 $C_m$，它在每个块内至少有一个平方不小于 $1$ 的坐标。因各块互不相交，它的坐标平方和至少为 $m$，对所有 $m$ 都如此。这与 $x\in\ell^2$ 矛盾，所以交集为空。

最后，$D_m=C_m\setminus C_{m+1}$ 是两两不交的柱集，且对每个 $m$ 有 $C_m=\bigcup_{j\ge m}D_j$。若 $q$ 在柱集代数上可数可加，便有 $q(C_1)=\sum_{j\ge1}q(D_j)\le1$，进而 $q(C_m)=\sum_{j\ge m}q(D_j)\to0$。这与 $q(C_m)\ge1/2$ 矛盾。

</div>
