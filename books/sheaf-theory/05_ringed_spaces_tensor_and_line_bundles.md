# 第五章　环层、模层与线丛

若允许用连续函数作为系数，局部截面可相加，还能乘上随位置变化的系数。在两个开集上选取不同的局部基后，一份截面用两组系数表示。线丛中每组系数只有一个函数，交叠上的换基仍足以决定这个局部基能否拼成全局基。

在圆周上取两个开弧，它们的交叠有上下两个分支。如果换基在上弧保留符号、在下弧改变符号，连续的局部非零系数便受到两条独立的约束。

## 5.1 环与模也能限制

**定义 5.1.** 环化空间 $(X,\mathcal O_X)$ 由拓扑空间 $X$ 和其上的含幺交换环层 $\mathcal O_X$ 组成。一个 $\mathcal O_X$-模 $\mathcal M$ 是阿贝尔群层，且每个 $\mathcal M(U)$ 是 $\mathcal O_X(U)$-模，满足

$$
(am)|_V=(a|_V)(m|_V)\qquad (V\subseteq U).
$$

模层态射逐开集线性并保持限制。

和第三章的加法一样，芽的乘法或标量作用在共同邻域上定义，有限个代表可同时缩小，所以得到茎环 $\mathcal O_{X,x}$ 及茎模 $\mathcal M_x$。模层的核逐开集计算。余核由逐开集取商再层化得到。在层化上用局部代表取标量作用时，两个代表相等的芽在进一步限制后仍有相等的乘积。命题 3.3 的证明给出相同的茎公式，所以模层的正合性也可逐茎检验。

## 5.2 张量与内部 Hom

对模层 $\mathcal M,\mathcal N$，先取预层

$$
T(U)=\mathcal M(U)\otimes_{\mathcal O_X(U)}\mathcal N(U).
$$

限制把纯张量 $m\otimes n$ 送到 $m|_V\otimes n|_V$。配平关系保持，因为标量经同一个环限制映射。定义 $\mathcal M\otimes_{\mathcal O_X}\mathcal N=aT$。

**命题 5.2.** 自然映射

$$
(\mathcal M\otimes_{\mathcal O_X}\mathcal N)_x
\longrightarrow
\mathcal M_x\otimes_{\mathcal O_{X,x}}\mathcal N_x
$$

是同构。此外，$\mathcal M\otimes_{\mathcal O_X}(-)$ 右正合。

**证明.** 在每个含 $x$ 的开集上把纯张量的两个因子取芽，得到相容的映射，进而得到 $T_x$ 到右侧的映射。层化不改变茎。反向，给一对芽 $m_x,n_x$，在共同邻域上取两个代表的张量，再取这个张量的芽。两个代表换掉时可缩到两份代表分别相同的共同邻域，故结果良定义。加法、标量配平也可将有限个代表同时缩到共同邻域后用原张量关系验证。于是由张量的泛性质得到逆向映射。两种复合在纯张量生成元上为恒等，故是同构。现在右正合性逐茎归结为普通模张量的右正合性。配平映射向任意模取值时，若在给定像上为零，就恰好从该像的余核出发。这给出右正合性。$\square$

内部 Hom 写为

$$
\underline{\operatorname{Hom}}_{\mathcal O_X}(\mathcal N,\mathcal P)(U)
=\operatorname{Hom}_{\mathcal O_X|_U}(\mathcal N|_U,\mathcal P|_U).
$$

这确实是模层。若在覆盖 $U_i$ 上给出相容的局部态射，要构造 $W\subseteq U$ 上的作用，只需把 $n\in\mathcal N(W)$ 限制到 $W\cap U_i$，用局部态射得到相容的 $\mathcal P$ 截面，再粘合。粘合的唯一性保证加法、线性和限制相容，也保证所得态射唯一。标量逐截面限制后作用。

层化泛性质给出张量与内部 Hom 的伴随

$$
\operatorname{Hom}(\mathcal M\otimes_{\mathcal O_X}\mathcal N,\mathcal P)
\cong
\operatorname{Hom}\bigl(\mathcal M,\underline{\operatorname{Hom}}_{\mathcal O_X}
(\mathcal N,\mathcal P)\bigr).
$$

左边由每个开集上的配平双线性映射 $b_U:\mathcal M(U)\times\mathcal N(U)\to\mathcal P(U)$ 给出，要求与限制相容。右边把 $m\in\mathcal M(U)$ 变成 $U$ 上的态射，它在 $V\subseteq U$ 上把 $n$ 送到 $b_V(m|_V,n)$。反向在 $U$ 上对 $n$ 求值即可。两种公式互逆，给出上述双射。

局部态射取茎给出 $\underline{\operatorname{Hom}}(\mathcal N,\mathcal P)_x\to\operatorname{Hom}_{\mathcal O_{X,x}}(\mathcal N_x,\mathcal P_x)$。当 $\mathcal N$ 在 $x$ 附近有有限呈示 $\mathcal O_X^m\to\mathcal O_X^n\to\mathcal N\to0$ 时，这是同构。对任一子开集，从 $\mathcal N$ 出发的态射正是从 $\mathcal O_X^n$ 出发且消去关系像的态射。因此内部 Hom 是 $\mathcal P^n\to\mathcal P^m$ 的核。取茎保持核和这两个有限积，得到 $\mathcal P_x^n\to\mathcal P_x^m$ 的核。它由茎上的呈示计算，正是所求的普通 Hom。比较箭头由同一份局部态射给出，所以核的识别就是该箭头。

## 5.3 环化空间上的拉回

环化空间的态射由连续映射 $f:X\to Y$ 和环层态射 $\mathcal O_Y\to f_*\mathcal O_X$ 给出。命题 4.1 的伴随对环运算仍相容，可以把第二项写为 $f^{-1}\mathcal O_Y\to\mathcal O_X$。对 $\mathcal O_Y$-模 $\mathcal N$，定义

$$
f^*\mathcal N=\mathcal O_X\otimes_{f^{-1}\mathcal O_Y} f^{-1}\mathcal N .
$$

计算茎得到

$$
(f^*\mathcal N)_x\cong
\mathcal O_{X,x}\otimes_{\mathcal O_{Y,f(x)}}\mathcal N_{f(x)}.
$$

而 $\mathcal O_X$-模 $\mathcal M$ 的 $f_*\mathcal M$ 在 $V$ 上由 $\mathcal O_Y(V)\to\mathcal O_X(f^{-1}V)$ 给出标量作用。以下构造说明 $f^*$ 左伴随于 $f_*$。对 $f^*\mathcal N\to \mathcal M$ 限制标量后用 $n\mapsto1\otimes n$，得到 $f^{-1}\mathcal O_Y$-线性态射 $f^{-1}\mathcal N\to\mathcal M$。反向由 $a\otimes n\mapsto a\phi(n)$ 给出。再将命题 4.1 的伴随施于后者，线性条件逐局部代表检验，正好变成 $\mathcal N\to f_*\mathcal M$ 的 $\mathcal O_Y$-线性条件。

对单点空间，这些公式是沿环同态 $A\to B$ 的标量扩张。例如取 $\mathbb Z\to\mathbb Z/2\mathbb Z$。$\mathbb Z$ 上乘以 $2$ 为单射，扩张标量后为零映射，故一般的 $f^*$ 可失去单射性。

## 5.4 用转移函数装配线丛

一个模层称为**局部自由秩一**，若每个点都有开邻域 $U_i$，在其上模层同构于 $\mathcal O_X|_{U_i}$。称它为环化空间上的线丛。在 $U_i$ 上取基 $e_i$，在交上记 $e_j=g_{ij}e_i$。系数函数 $g_{ij}$ 为 $\mathcal O_X(U_i\cap U_j)$ 的单位，满足 $g_{ii}=1$ 和

$$
g_{ij}g_{jk}=g_{ik}\quad\text{于 }U_i\cap U_j\cap U_k .
$$

反过来，给出这样的转移函数，在开集 $W$ 上取满足 $a_i=g_{ij}a_j$ 于 $W\cap U_i\cap U_j$ 的系数族 $a_i\in\mathcal O_X(W\cap U_i)$。各分量在覆盖上分别粘合。等式在交上仍成立，因为可在覆盖上检验相等。故得到模层。若 $W\subseteq U_i$，任意 $a_i\in\mathcal O_X(W)$ 确定其他分量 $a_j=g_{ji}a_i$，三重交上的式子使它们相容。这给出在 $U_i$ 上的秩一基，并恢复给定的转移函数。

**圆周上的实线丛。** 令 $\mathcal O_X$ 为圆周 $X=S^1$ 上的连续实函数层。取去掉 $(-1,0)$ 的开弧 $U$ 和去掉 $(1,0)$ 的开弧 $V$。交集分成上、下两弧。取 $g_{UV}$ 在上弧为 $1$，下弧为 $-1$。它在交集上连续且处处非零，取 $g_{VU}=g_{UV}^{-1}$ 即得转移数据。若线丛有全局基，则其在 $U,V$ 上的两个系数都是处处非零连续函数。每个开弧连通，系数的符号分别恒定。但上弧的配对要求符号相同，下弧的配对要求符号相反。这不可能，所以所得线丛没有全局基。局部模及其在交上的识别共同决定了这一性质。

## 练习

<div data-mb-exercise="sh-5-1">

**练习 5.1.** 令 $\mathcal O=\underline{\mathbb Z}$。证明对任意 $\mathcal O$-模 $\mathcal M$，有 $\mathcal O\otimes_\mathcal O\mathcal M\cong\mathcal M$，并写出纯张量上的映射。

</div>

<div data-mb-exercise="sh-5-2">

**练习 5.2.** 若局部基换为 $e_i'=h_i e_i$，其中 $h_i$ 是单位，求新转移函数。证明转移数据给出的线丛有全局基当且仅当存在一族单位 $h_i$，使所有新的转移函数为 $1$。

</div>

<div data-mb-exercise="sh-5-3">

**练习 5.3.** 对正文的圆周实线丛 $\mathcal L$，写出 $\mathcal L\otimes_{\mathcal O_X}\mathcal L$ 的转移函数并给出它的全局基。

</div>

[本章解答](SOLUTIONS.md#第五章解答)
