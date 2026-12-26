# 第一百一十四章　逐元素乘法怎样由两组向量控制其全部矩阵范数

矩阵中的逐元素相乘与通常的矩阵乘法完全不同。一个符号矩阵可以不改变任何对角元，却选择性地保留或衰减非对角元；自然的问题是这种操作何时保持正性，又何时能在任意大的矩阵放大中稳定地控制范数。本章将这样的线性映射称为 Schur 乘子。我们从一个简单的秩一正矩阵出发判断完全正性，再借上章的完全有界夹乘分解得到精确的双组向量因子刻画。尤其值得注意的是，Schur 乘子有特殊的坐标结构，其普通范数就等于完全有界范数，并不像一般的转置那样在放大时产生额外损失。

## 114.1　Schur 乘子与正 Gram 矩阵

固定整数 $d\ge1$，给定 $m=[m_{ij}]\in M_d(\mathbb C)$，定义

$$
S_m:M_d(\mathbb C)\to M_d(\mathbb C),\qquad S_m(a)=[m_{ij}a_{ij}].
$$

它在矩阵单位上满足 $S_m(E_{ij})=m_{ij}E_{ij}$。这类映射称为 Schur 乘子。其复合遵循逐元素乘法：$S_mS_n=S_{m\circ n}$，其中 $(m\circ n)_{ij}=m_{ij}n_{ij}$。

**定理 114.1（正性刻画）。** $S_m$ 保正，当且仅当 $m\ge0$；这也当且仅当 $S_m$ 完全正。此时

$$
\|S_m\|_{\rm cb}=\|S_m\|=\max_i m_{ii}.
$$

特别地，$S_m$ 含幺完全正，当且仅当 $m$ 是对角为一的正矩阵。

**证明。** 若 $S_m$ 保正，设 $\mathbf1=(1,\ldots,1)^T$，秩一矩阵 $\mathbf1\mathbf1^*$ 为正。其像恰为 $m$，所以 $m\ge0$。反向，正矩阵可写为 Gram 矩阵 $m_{ij}=\langle v_i,v_j\rangle$，例如在内积第二变量线性的约定下取 $v_i=m^{1/2}e_i$。定义 $V:\mathbb C^d\to\mathbb C^d\otimes K$，$Ve_i=e_i\otimes v_i$。直接计算

$$
V^*(a\otimes I_K)V=S_m(a).
$$

它为 Stinespring 形式，故完全正。$S_m(I)=\operatorname{diag}(m_{ii})$，由完全正范数公式得范数与含幺条件。证毕。

例如，取实数 $r\in[0,1]$，令 $m_{ii}=1$、$m_{ij}=r$ 对 $i\ne j$，则 $m=(1-r)I+r\mathbf1\mathbf1^*\ge0$。相应乘子保留对角元并将所有非对角元乘 $r$，始终为含幺完全正。对于复数符号则不能仅看逐元素的模；矩阵正性是耦合各个坐标的整体条件。

## 114.2　普通范数就是完全有界范数

**命题 114.2（Schur 结构的放大稳定性）。** 对任意复矩阵 $m$，有 $\|S_m\|_{\rm cb}=\|S_m\|$。

**证明。** 对第 $n$ 级的一个矩阵，交换两个张量坐标后，将其写为 $X=[X_{ij}]_{i,j=1}^d$，其中每个 $X_{ij}\in M_n(\mathbb C)$，其范数是作用在 $(\mathbb C^n)^d$ 上的块算子范数。放大后的像对应 $[m_{ij}X_{ij}]$。任取该空间中的向量 $\xi=(\xi_i),\eta=(\eta_j)$，令 $c_i=\|\xi_i\|,e_j=\|\eta_j\|$。逐个选单位向量 $p_i,q_j$ 使 $\xi_i=c_ip_i,\eta_j=e_jq_j$（当相应分量为零时任选单位向量）。定义等距嵌入 $V,W:\mathbb C^d\to(\mathbb C^n)^d$，使 $Ve_i$ 仅在第 $i$ 块为 $p_i$，$We_j$ 仅在第 $j$ 块为 $q_j$，它们互相不同没有关系。标量矩阵

$$
B=V^*XW,\qquad B_{ij}=\langle p_i,X_{ij}q_j\rangle
$$

满足 $\|B\|\le\|X\|$。于是

$$
\left|\sum_{ij}\langle\xi_i,m_{ij}X_{ij}\eta_j\rangle\right|
=\left|\sum_{ij}c_i(S_m(B))_{ij}e_j\right|
\le \|S_m\|\,\|X\|\,\|\xi\|\,\|\eta\|.
$$

取单位向量 $\xi,\eta$ 的上确界，得每个放大的范数不超过 $\|S_m\|$；一级提供反向不等式。证毕。

这个证明直接使用了乘子不混合不同矩阵坐标的特殊形式。一般线性映射没有同样的标量压缩技巧。

## 114.3　双组向量因子

**定理 114.3（有限 Schur 乘子的范数因子）。** 对任意复符号 $m$，有

$$
\|S_m\|=\|S_m\|_{\rm cb}
=\inf\left\{(\max_i\|\xi_i\|)(\max_j\|\eta_j\|):
m_{ij}=\langle\xi_i,\eta_j\rangle\right\},
$$

其中两组向量位于同一 Hilbert 空间内。下确界可取到，并可选两组所有向量的范数均不超过 $\sqrt{\|S_m\|}$。

**证明。** 给定双组因子，定义 $Ve_i=e_i\otimes\xi_i$、$We_j=e_j\otimes\eta_j$。则

$$
S_m(a)=V^*(a\otimes I)W,\quad
\|V\|=\max_i\|\xi_i\|,\quad
\|W\|=\max_j\|\eta_j\|,
$$

故因子范数乘积是完全有界范数的上界。

反过来，由上章定理 113.1，对 $C=\|S_m\|_{\rm cb}$ 选分解 $S_m(a)=V^*\sigma(a)W$，$\|V\|,\|W\|\le\sqrt C$。任意含幺表示 $\sigma$ 都与 $a\mapsto a\otimes I_K$ 幺正等价：取 $K=\sigma(E_{11})\mathcal L$，通过 $\sigma(E_{i1})$ 将各坐标的 $K$ 等距嵌入 $\sigma(E_{ii})\mathcal L$，其像正交直和为 $\mathcal L$，矩阵单位运算给出所称形式。在这种表示下把 $Ve_i$ 的第 $i$ 分量记为 $\xi_i$，把 $We_j$ 的第 $j$ 分量记为 $\eta_j$。用输入矩阵单位 $E_{ij}$ 得

$$
m_{ij}=\langle e_i,S_m(E_{ij})e_j\rangle
=\langle Ve_i,(E_{ij}\otimes I_K)We_j\rangle
=\langle\xi_i,\eta_j\rangle.
$$

分量压缩不增范数，所以所有分量的范数不超过 $\sqrt C$。结合第一段及命题 114.2，得精确公式及下确界可达。若需要有限维向量空间，只保留这些 $2d$ 个向量的线性张成即可。证毕。

完全正的特殊性是两组向量可选相同（定理 114.1）；一般 Schur 乘子可用不同的向量而不必保正。例如 $m_{ij}=\bar p_i q_j$ 为秩一符号时，因子可取 $\xi_i=p_i,\eta_j=q_j$ 为标量，得到

$$
\|S_m\|=(\max_i|p_i|)(\max_j|q_j|).
$$

上界来自因子，反向用使 $|p_iq_j|$ 达到最大值的矩阵单位即得。

## 114.4　单个系数小不代表整体乘子小

**命题 114.4（有限 Fourier 符号的范数）。** 设

$$
m_{ij}=e^{2\pi i(i-1)(j-1)/d},\qquad 1\le i,j\le d.
$$

则 $\max_{ij}|m_{ij}|=1$，但 $\|S_m\|=\sqrt d$。

**证明。** 各行的平方模和为 $d$，并且不同行的内积是一个非平凡 $d$ 次单位根的等比和，因此 $mm^*=dI_d$，$\|m\|=\sqrt d$，共轭矩阵 $\bar m$ 亦然。取 $a=\bar m$，$S_m(a)=\mathbf1\mathbf1^*$ 的范数为 $d$，故比值为 $\sqrt d$，给下界。为证上界，在 $K=\mathbb C^d$ 上取 $\xi_i=e_i$、$\eta_j=(m_{1j},\ldots,m_{dj})^T$，使 $\langle\xi_i,\eta_j\rangle=m_{ij}$ 且 $\max_i\|\xi_i\|=1,\max_j\|\eta_j\|=\sqrt d$。用定理 114.3 即得等号。证毕。

所以即便所有坐标都只乘一个单位复数，算子范数仍可能放大 $\sqrt d$。如果符号为秩一单位复数组合，两侧实际只是对角幺正乘法，范数才恒为一。不能把这两种操作混为一谈。

## 习题

[查看本章题解](SOLUTIONS.md#第一百一十四章)

<div data-mb-exercise="ch114-ex01">

**练习 114.1（一个零对角的代价）。** 若 $S_m$ 完全正且 $m_{ii}=0$，证明该行与该列的全部系数为零。若 $m$ 是任意符号，仅有该对角元为零是否仍推出同样结论？

</div>

<div data-mb-exercise="ch114-ex02">

**练习 114.2（二维相关矩阵）。** 令 $m=\begin{pmatrix}1&z\\\bar z&1\end{pmatrix}$，求 $S_m$ 为含幺完全正的充要条件，并在该条件下写出一组 Gram 向量。

</div>

<div data-mb-exercise="ch114-ex03">

**练习 114.3（有界的非正乘子）。** 设 $m_{ij}=\bar p_i q_j$。写出 $S_m(a)$ 的对角夹乘形式并算其范数。给出范数一却不保正的二阶例子。

</div>

<div data-mb-exercise="ch114-ex04">

**练习 114.4（Hadamard 符号）。** 对 $m=\begin{pmatrix}1&1\\1&-1\end{pmatrix}$，算 $\|S_m\|_{\rm cb}$ 并构造取到的一个输入矩阵。它是否保正？

</div>

<div data-mb-exercise="ch114-ex05">

**练习 114.5（Schur 乘子的乘积因子）。** 若 $m_{ij}=\langle\xi_i,\eta_j\rangle$、$n_{ij}=\langle u_i,v_j\rangle$，证明 $m\circ n$ 有张量积因子，并从精确范数公式推出 $\|S_{m\circ n}\|\le\|S_m\|\|S_n\|$。

</div>
