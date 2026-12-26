# 习题解答

## 第一章

[返回第一章习题](01_generating_subspaces_and_growth.md#习题)

<div data-mb-solution="answer-gk-01-different-generators" data-mb-for="gk-01-different-generators">

**1.1。** 两次相乘的指数是从 $\{0,1,3\}$ 各取一个相加，故 $W^2$ 的基为 $1,x,x^2,x^3,x^4,x^6$。因为 $W\subseteq V^3$ 且 $V\subseteq W$，式 (1.2) 可取 $V^n\subseteq W^n\subseteq V^{3n}$。所以 $n+1\le g_W(n)\le 3n+1$，对数夹逼得到增长幂次 $1$。

</div>

<div data-mb-solution="answer-gk-01-truncation" data-mb-for="gk-01-truncation">

**1.2。** 当 $n<\ell$，$V^n$ 的基为 $1,\bar x,\ldots,\bar x^n$。当 $n\ge\ell-1$，它已达到全代数，基到 $\bar x^{\ell-1}$ 为止。于是 $g_V(n)=\min(n+1,\ell)$，对数除以 $\log n$ 后趋于零。$\ell=1$ 时 $V=k1$，同样给出常数增长。

</div>

<div data-mb-solution="answer-gk-01-commutative-quotient" data-mb-for="gk-01-commutative-quotient">

**1.3。** 自由字母送到交换不定元，关系 $yx-xy$ 消失，因而得到从商到多项式环的满同态。商里的两个生成元已经可交换，所以按 $x^iy^j$ 送到 $\bar x^i\bar y^j$ 给出反向同态。两个复合都固定生成元及底域，故互逆。自由代数的累积维数为 $2^{n+1}-1$，GK 维数无穷大；二元多项式环的累积维数为 $\binom{n+2}{2}$，GK 维数为 $2$。

</div>

<div data-mb-solution="answer-gk-01-matrix-ring" data-mb-for="gk-01-matrix-ring">

**1.4。** 设 $W$ 是所有 $E_{ij}$ 及 $vI_s$（$v\in V$）的线性张成。它含单位，且 $E_{ij}(aI_s)$ 对 $a\in A$ 逐次相乘并取线性组合会张成 $M_s(A)$，故 $W$ 是生成子空间。每个 $W$ 的矩阵元都在 $V$ 内，所以 $W^n\subseteq M_s(V^n)$。反向有 $M_s(V^{n-1})\subseteq W^n$，因为每个位置的元素可由一个 $E_{ij}$ 乘至多 $n-1$ 个 $vI_s$ 生成。因此
$$
s^2g_V(n-1)\le g_W(n)\le s^2g_V(n).
$$
当 $n\to\infty$，$\log(n-1)/\log n\to1$，而常数 $\log(s^2)$ 除以 $\log n$ 趋于零。这两个界的对数上极限相同，给出 GK 维数相等。

</div>

<div data-mb-solution="answer-gk-01-tensor-truncated" data-mb-for="gk-01-tensor-truncated">

**1.5。** 多项式因子的增长幂次为 $2$，五维截断因子最后的增长函数恒为 $5$，幂次为 $0$。命题 1.6 给出总幂次 $2$。直接取 $x_1,x_2,t$ 与单位张成的子空间，基词是 $x_1^ix_2^jt^h$，其中 $0\le h<5$ 与 $i+j+h\le n$。数目为 $\sum_{h=0}^{\min(4,n)}\binom{n-h+2}{2}$，其增长又被两个正的常数倍 $n^2$ 夹住。

</div>

## 第二章

[返回第二章习题](02_monomial_normal_forms_and_weyl_algebra.md#习题)

<div data-mb-solution="answer-gk-02-reversed-forbidden" data-mb-for="gk-02-reversed-forbidden">

**2.1。** $xy$ 被禁用后，出现 $x$ 以后不能再出现 $y$，故合法词为 $y^ix^j$。$i+j\le n$ 的计数是 $\binom{n+2}{2}$，GK 维数为 $2$。自由代数中交换两个字母的同构把 $xy$ 送到 $yx$，故诱导两个商的同构，并保留按长度给出的空间。

</div>

<div data-mb-solution="answer-gk-02-alternating-matrices" data-mb-for="gk-02-alternating-matrices">

**2.2。** $M^2=I_2$、$M^3=M$。两种矩阵对应两个起点各一条走法，故 $u_3=\mathbf1^{\mathsf T}I_2\mathbf1=2$，$u_4=\mathbf1^{\mathsf T}M\mathbf1=2$。还须加入长度 $0,1,2$ 的词数 $1,2,2$，于是 $g_V(4)=9$。

</div>

<div data-mb-solution="answer-gk-02-one-square" data-mb-for="gk-02-one-square">

**2.3。** 长度 $m$ 的合法词若以 $x$ 结束，删去末字母得到任一长度 $m-1$ 的合法词。若以 $y$ 结束，$m\ge2$ 时此前一位只能是 $x$；删去末尾的 $xy$，得到任一长度 $m-2$ 的合法词。空词和单字词的计数分别为 $1,2$，得到所给递推。因序列不减，$u_m\ge2u_{m-2}$，故 $u_m\ge 2^{\lfloor m/2\rfloor}$。累积维数至少为 $u_n$，其对数除以 $\log n$ 趋于无穷。

</div>

<div data-mb-solution="answer-gk-02-finite-forbidden" data-mb-for="gk-02-finite-forbidden">

**2.4。** 长度二只有 $xy$ 允许。如果某个词长度至少为三，则其头两个相邻字母和接下来的两个相邻字母都必须是 $xy$。这会要求第二个字母同时是 $y$ 与 $x$，不可能。因此正规基恰为 $1,x,y,xy$，代数为四维，GK 维数是 $0$。

</div>

<div data-mb-solution="answer-gk-02-weyl-coefficients" data-mb-for="gk-02-weyl-coefficients">

**2.5。** $m=1$ 是定义关系。用归纳假设右乘 $x$，得到
$$
y x^{m+1}=x^m yx+m x^m
=x^{m+1}y+(m+1)x^m .
$$
于是
$$
y^2x^3=y(x^3y+3x^2)
=(x^3y+3x^2)y+3(x^2y+2x)
=x^3y^2+6x^2y+6x.
$$
特征为 $2$ 或 $3$ 时，两个系数为 $6$ 的项都消失，首项系数始终为 $1$。

</div>
