# 第一百二十七章　Krylov 子空间及 Arnoldi 正交化

给定矩阵与非零初始向量，各次幂作用所得向量的张成空间构成一列嵌套的 Krylov 子空间。该空间包含一定次数范围内矩阵多项式作用于初始向量的所有结果。为获得便于数值计算的正交归一基，可以对生成向量实施逐次正交化。本章研究精确算术下的 Arnoldi 过程，建立正交归一基的递推构造、终止判据和上 Hessenberg 压缩关系。

## 127.1 Krylov 子空间的维数与终止判据

设 $A\in\mathbb C^{n\times n}$ 为任意矩阵，$b\in\mathbb C^n$ 非零。对正整数 $k$ 定义
$$
\mathcal K_k(A,b)=\operatorname{span}\{b,Ab,\ldots,A^{k-1}b\},
$$
并令 $\mathcal K_0(A,b)=\{0\}$。称这些空间为由 $A,b$ 生成的 Krylov 子空间。显然它们嵌套，并且对每个 $k\ge1$，
$$
\mathcal K_{k+1}=\mathcal K_k+A\mathcal K_k.
\tag{127.1}
$$
零阶情形需单独处理：$\mathcal K_0=\{0\}$ 而 $\mathcal K_1=\operatorname{span}\{b\}\ne\{0\}$。

**命题 127.1（Krylov 子空间的维数）。** 存在唯一整数 $s\in\{1,\ldots,n\}$，使 $b,Ab,\ldots,A^{s-1}b$ 线性无关而 $A^sb\in\mathcal K_s$。此时 $\mathcal K_s$ 是 $A$ 的不变子空间，且 $\mathcal K_k=\mathcal K_s$ 对所有 $k\ge s$ 都成立。对任意 $1\le k\le s$，有 $\dim\mathcal K_k=k$。

**证明。** 在有限维空间中，$n+1$ 个向量必线性相关。由于序列首项 $b\ne0$，故存在首次属于此前向量张成空间的向量，记为 $A^sb$；前 $s$ 个向量线性无关，所以 $1\le s\le n$。因此 $\dim\mathcal K_k=k$ 对 $k\le s$ 成立。将前 $s$ 个生成向量分别乘 $A$，所得向量都属于 $\mathcal K_s$，因为最后一个向量 $A^sb$ 亦属于该子空间。所以 $A\mathcal K_s\subseteq\mathcal K_s$。由 (127.1) 逐次归纳，此后各 Krylov 子空间均与该空间相等；首次出现线性相关的索引唯一。$\square$

利用矩阵多项式也可刻画 $s$：关系 $A^sb=\sum_{j<s}a_jA^jb$ 给出首一多项式 $p(z)=z^s-\sum_{j<s}a_jz^j$，满足 $p(A)b=0$。由前述线性无关性， $s$ 是非零多项式 $p$ 满足 $p(A)b=0$ 的最小可能次数。此首一多项式唯一，称为 $A$ 相对于 $b$ 的最小多项式。任何满足 $g(A)b=0$ 的多项式 $g$ 均为 $p$ 的倍式：对 $g$ 除以 $p$，余式 $r$ 满足 $r(A)b=0$，且次数小于 $s$，故为零。由于 $g(A)$ 与 $A$ 交换，$g(A)b=0$ 当且仅当 $g(A)$ 在由各 $A^jb$ 张成的 $\mathcal K_s$ 上为零；故 $p$ 也是限制算子 $A|_{\mathcal K_s}$ 的最小多项式，未必与全空间的最小多项式相同。它依赖于所选向量 $b$。

## 127.2 Arnoldi 正交归一基的构造

取初始单位向量 $q_1=b/\|b\|$。设已构造出正交归一向量 $q_1,\ldots,q_j$，张成 $\mathcal K_j$。计算
$$
h_{ij}=q_i^*Aq_j\quad(1\le i\le j),\qquad
w_j=Aq_j-\sum_{i=1}^j h_{ij}q_i.
$$
令 $h_{j+1,j}=\|w_j\|$。若该范数非零，令
$$
q_{j+1}=w_j/h_{j+1,j};
\tag{127.2}
$$
若为零，则过程停止。以下均在精确算术下讨论。

**定理 127.2（Arnoldi 过程的终止与正交基）。** Arnoldi 过程在第 $s$ 步首次终止，其中 $s$ 是命题 127.1 中的维数；所得 $q_1,\ldots,q_j$ 对任意 $1\le j\le s$ 都是 $\mathcal K_j$ 的正交归一基。

**证明。** 初始向量 $q_1$ 张成 $\mathcal K_1$。假设 $q_1,\ldots,q_j$ 为 $\mathcal K_j$ 的正交归一基，那么 $w_j$ 属于 $\mathcal K_{j+1}$，并正交于全部 $q_i$。对任意 $i<j$，由定义有 $Aq_i\in\mathcal K_{i+1}\subseteq\mathcal K_j$。故由 (127.1) 得
$$
\mathcal K_{j+1}=\mathcal K_j+\operatorname{span}(Aq_j)
=\mathcal K_j+\operatorname{span}(w_j).
$$
若 $j<s$，新空间的维数比 $\mathcal K_j$ 大一，故 $w_j\ne0$，归一化后的 $q_{j+1}$ 与原基共同构成该空间的正交归一基。若 $j=s$，两个相邻 Krylov 子空间相等，故 $w_s=0$，过程停止。$\square$

精确算术下正交化残差为零，表明当前 Krylov 子空间已为 $A$ 的不变子空间。若 $s<n$，该不变子空间为全空间的真子空间，例如初始向量本身为特征向量时 $s=1$。

## 127.3 上 Hessenberg 压缩关系与 Ritz 残差

固定 $1\le k\le s$，设 $Q_k=(q_1,\ldots,q_k)$，压缩矩阵记为
$$
H_k=Q_k^*AQ_k.
$$
对列指标 $1\le j\le k$，因为 $Aq_j\in\mathcal K_{j+1}$，有 $(H_k)_{ij}=0$ 当 $i>j+1$。这样的矩阵称为上 Hessenberg 矩阵，即主对角线以下只允许第一条次对角线非零。

对 $k<s$，由所有列的 Arnoldi 正交化关系得到
$$
AQ_k=Q_kH_k+h_{k+1,k}q_{k+1}e_k^*,
\tag{127.3}
$$
其中 $e_k$ 是 $\mathbb C^k$ 的第 $k$ 个标准向量。只有最后一列可能具有正交于 $\mathcal K_k$ 的非零分量。当 $k=s$ 时，不再构造 $q_{s+1}$，相应关系直接为 $AQ_s=Q_sH_s$。

**命题 127.3（Ritz 特征对的残差公式）。** 若 $k<s$ 且 $H_ky=\nu y$、$\|y\|=1$，则向量 $x=Q_ky$ 也是单位向量，并且
$$
\|Ax-\nu x\|=h_{k+1,k}|e_k^*y|.
\tag{127.4}
$$
当 $k=s$，每个 $H_s$ 的特征对都给出原矩阵 $A$ 的精确特征对。

**证明。** $Q_k^*Q_k=I_k$，所以 $\|x\|=\|y\|=1$。将 (127.3) 作用于 $y$，
$$
Ax-\nu x=h_{k+1,k}q_{k+1}(e_k^*y).
$$
取范数即得 (127.4)。当 $k=s$ 时，Arnoldi 残差项为零，而 $AQ_s=Q_sH_s$，故有 $Ax=\nu x$。$\square$

对于一般非正规矩阵，不能仅由残差范数小就保证 $\nu$ 与真实谱的距离同样小，这与第123章的 Hermitian 残差估计不同。式 (127.4) 精确给出近似特征对的残差，并未断言特征值误差界。

## 127.4 矩阵多项式向量的精确压缩表示

设 $f$ 为次数不超过 $k-1$ 的多项式，其中 $1\le k\le s$。由于每个次数低于 $k$ 的 $A^jb$ 都已属于 $\mathcal K_k$，可得到下述等式
$$
f(A)b=\|b\|Q_k f(H_k)e_1.
\tag{127.5}
$$

**证明。** 对 $j=0$，有 $b=\|b\|q_1=\|b\|Q_ke_1$。假设 $0\le j<k-1$ 时 $A^jb=\|b\|Q_kH_k^je_1$，则 $A^{j+1}b$ 仍属于 $\mathcal K_k$，所以
$$
A^{j+1}b=Q_kQ_k^*A A^jb
=\|b\|Q_k H_k^{j+1}e_1.
$$
由归纳法知结论对所有次数不超过 $k-1$ 的单项式成立，再由线性性即得 (127.5)。若 $k=s$，该子空间为不变子空间，归纳不再受次数限制，故对任意多项式 $f$ 均成立。$\square$ 当 $k<s$ 时，$A^kb\notin\mathcal K_k$；若 $f$ 的次数恰为 $k$，其最高次项的系数非零，其余项的作用在 $\mathcal K_k$ 内，故 $f(A)b\notin\mathcal K_k$。因此 (127.5) 的右端不可能等于左端，这说明该次数界在终止前是精确的。

## 习题

<div data-mb-exercise="ch127-ex01">

**127.1** 对 $A=\operatorname{diag}(1,2,3)$ 与 $b=(1,1,0)^{\mathsf T}$，求各 Krylov 子空间维数、停止位置 $s$，以及作用于 $b$ 的最低次首一零化多项式。

</div>

<div data-mb-exercise="ch127-ex02">

**127.2** 设 $Ae_1=e_2,\ Ae_2=e_3,\ Ae_3=0$，从 $b=e_1$ 出发，逐步写出 Arnoldi 向量、非零 Hessenberg 元素和停止位置。

</div>

<div data-mb-exercise="ch127-ex03">

**127.3** 取 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$、$b=e_1$，进行一步 Arnoldi 正交化，求 $H_1$ 与对应 Ritz 特征对的原矩阵残差范数。

</div>

<div data-mb-exercise="ch127-ex04">

**127.4** 沿用习题 127.2 的三阶矩阵，仅使用 $k=2$ 维 Krylov 空间计算 $f(z)=1+2z$ 的矩阵多项式作用，验证 (127.5)，并给出一个次数为二时公式失败的反例。

</div>

<div data-mb-exercise="ch127-ex05">

**127.5** 设 $A$ 可对角化且有 $n$ 个互异特征值，初值 $b$ 在每个特征方向上的系数均非零。证明 Arnoldi 过程在精确算术下必在第 $n$ 步才停止。

</div>
