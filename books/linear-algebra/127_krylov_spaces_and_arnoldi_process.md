# 第一百二十七章　Krylov 子空间与 Arnoldi 过程

为了从一个初始向量出发研究矩阵的作用，不必只保留它最后一次的幂迭代结果。将已得到的各次幂向量全部保留，便得到一个逐渐增长的子空间，其中同时含有不同次数的矩阵多项式作用所能产生的方向。由于这些向量可能高度相关，逐次将它们正交归一是一种必要的数值整理。本章研究精确算术下的 Arnoldi 过程，从最初的矩阵作用构造正交基、辨认子空间停止增长的条件，并将原矩阵的作用压缩为一个较小的上 Hessenberg 矩阵。

## 127.1 逐次增长的子空间

设 $A\in\mathbb C^{n\times n}$ 为任意矩阵，$b\in\mathbb C^n$ 非零。对正整数 $k$ 定义
$$
\mathcal K_k(A,b)=\operatorname{span}\{b,Ab,\ldots,A^{k-1}b\},
$$
并令 $\mathcal K_0(A,b)=\{0\}$。称这些空间为由 $A,b$ 生成的 Krylov 子空间。显然它们嵌套，且
$$
\mathcal K_{k+1}=\mathcal K_k+A\mathcal K_k.
\tag{127.1}
$$

**命题 127.1。** 存在唯一整数 $s\in\{1,\ldots,n\}$，使 $b,Ab,\ldots,A^{s-1}b$ 线性无关而 $A^sb\in\mathcal K_s$。此时 $\mathcal K_s$ 是 $A$ 的不变子空间，且 $\mathcal K_k=\mathcal K_s$ 对所有 $k\ge s$ 都成立。对每个 $1\le k\le s$，有 $\dim\mathcal K_k=k$。

**证明。** 有限维空间中 $n+1$ 个向量必线性相关。从序列首项 $b\ne0$ 出发，第一次出现某向量落入以前向量的张成空间时，记其为 $A^sb$；此前 $s$ 项线性无关，所以 $1\le s\le n$。这给出 $\dim\mathcal K_k=k$ 对 $k\le s$ 成立。将前 $s$ 个生成向量分别乘 $A$，所得向量都属于 $\mathcal K_s$，因为最后一个新项 $A^sb$ 也在其中。所以 $A\mathcal K_s\subseteq\mathcal K_s$。由 (127.1) 逐次归纳，之后空间不再增长；第一次出现这种情况的位置也因此唯一。$\square$

还可从矩阵多项式理解 $s$：关系 $A^sb=\sum_{j<s}a_jA^jb$ 给出首一多项式 $p(z)=z^s-\sum_{j<s}a_jz^j$，满足 $p(A)b=0$。此前没有非零关系，故 $s$ 是使非零多项式 $p$ 满足 $p(A)b=0$ 的最低次数。它依赖于所选向量 $b$，不必等于矩阵在整个空间上的最小多项式次数。

## 127.2 Arnoldi 正交化

以 $q_1=b/\|b\|$ 初始化。假定已经构造出正交归一向量 $q_1,\ldots,q_j$，张成 $\mathcal K_j$。计算
$$
h_{ij}=q_i^*Aq_j\quad(1\le i\le j),\qquad
w_j=Aq_j-\sum_{i=1}^j h_{ij}q_i.
$$
令 $h_{j+1,j}=\|w_j\|$。若该数非零，令
$$
q_{j+1}=w_j/h_{j+1,j};
\tag{127.2}
$$
若为零，则过程停止。这里所有系数和正交关系都按精确算术讨论。

**定理 127.2。** Arnoldi 过程恰在第 $s$ 步停止，其中 $s$ 是命题 127.1 中的维数；所得 $q_1,\ldots,q_j$ 对每个 $1\le j\le s$ 都是 $\mathcal K_j$ 的正交归一基。

**证明。** 初始 $q_1$ 显然张成 $\mathcal K_1$。假设 $q_1,\ldots,q_j$ 为 $\mathcal K_j$ 的正交归一基，那么 $w_j$ 属于 $\mathcal K_{j+1}$，并正交于全部 $q_i$。对每个 $i<j$，已有 $Aq_i\in\mathcal K_{i+1}\subseteq\mathcal K_j$。故由 (127.1) 得
$$
\mathcal K_{j+1}=\mathcal K_j+\operatorname{span}(Aq_j)
=\mathcal K_j+\operatorname{span}(w_j).
$$
若 $j<s$，该空间比 $\mathcal K_j$ 多一维，故 $w_j\ne0$，归一化后的 $q_{j+1}$ 与原基共同构成其正交归一基。若 $j=s$，空间已不再增加，故 $w_s=0$，过程停止。$\square$

零残差在这里不是算法失败，而是说明当前空间已在 $A$ 的作用下封闭。若 $s<n$，它仍可能只是原空间的一个真子空间，例如初始向量本身为特征向量时 $s=1$。

## 127.3 上 Hessenberg 压缩与残差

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
其中 $e_k$ 是 $\mathbb C^k$ 的第 $k$ 个标准向量。只有最后一列可能离开 $\mathcal K_k$。当 $k=s$，不再定义 $q_{s+1}$，相应关系直接为 $AQ_s=Q_sH_s$。

**命题 127.3。** 若 $k<s$ 且 $H_ky=\nu y$、$\|y\|=1$，则向量 $x=Q_ky$ 也是单位向量，并且
$$
\|Ax-\nu x\|=h_{k+1,k}|e_k^*y|.
\tag{127.4}
$$
当 $k=s$，每个 $H_s$ 的特征对都给出原矩阵 $A$ 的精确特征对。

**证明。** $Q_k^*Q_k=I_k$，所以 $\|x\|=\|y\|=1$。将 (127.3) 作用于 $y$，
$$
Ax-\nu x=h_{k+1,k}q_{k+1}(e_k^*y).
$$
取长度即得 (127.4)。当 $k=s$ 时最后一项不存在，而 $AQ_s=Q_sH_s$，故有 $Ax=\nu x$。$\square$

对于一般非正规矩阵，不能仅由残差范数小就保证 $\nu$ 与真实谱的距离同样小，这与上一章讨论的 Hermitian 情形不同。此处 (127.4) 是对这个近似特征方程残差的精确计算，不包含额外的谱稳定性保证。

## 127.4 低次矩阵多项式的精确表示

设 $f$ 为次数不超过 $k-1$ 的多项式，其中 $1\le k\le s$。由于每个次数低于 $k$ 的 $A^jb$ 都已属于 $\mathcal K_k$，可进一步精确写出
$$
f(A)b=\|b\|Q_k f(H_k)e_1.
\tag{127.5}
$$

**证明。** 对 $j=0$，有 $b=\|b\|q_1=\|b\|Q_ke_1$。假设 $0\le j<k-1$ 时 $A^jb=\|b\|Q_kH_k^je_1$，则 $A^{j+1}b$ 仍属于 $\mathcal K_k$，所以
$$
A^{j+1}b=Q_kQ_k^*A A^jb
=\|b\|Q_k H_k^{j+1}e_1.
$$
归纳完成所有次数不超过 $k-1$ 的单项式，再线性组合即得 (127.5)。若 $k=s$，整个子空间不变，归纳不必限制次数，因而对任意多项式 $f$ 均成立。$\square$

## 习题

<div data-mb-exercise="ch127-ex01">

**127.1** 对 $A=\operatorname{diag}(1,2,3)$ 与 $b=(1,1,0)^{\mathsf T}$，求各 Krylov 子空间维数、停止位置 $s$，以及作用于 $b$ 的最低次首一消失多项式。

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
