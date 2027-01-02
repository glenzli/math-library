# 第一百五十四章　单向量 Koszul 复形的正合性与正交分解

连续两次楔乘同一个向量总会得到零，因而各次外幂与外乘映射构成一个余链复形。复形条件并不自动推出各次正合性。对于一个非零向量，可利用缩并算子构造收缩同伦，从而证明该复形正合。本章证明该正合性，同时利用内积刻画两个互补正交分量、各步映射秩以及楔积方程的最小范数解。

## 154.1 由单向量外乘生成的复形

设 $V$ 为 $n$ 维实或复向量空间，$v\in V$。令 $d_k:\bigwedge^kV\to\bigwedge^{k+1}V$ 为
$$
d_k\omega=v\wedge\omega.
$$
按第153章约定，$d_{-1}$ 与 $d_n$ 为零映射，其相应端点之外的空间为零。由于 $v\wedge v=0$，
$$
d_{k+1}d_k\omega=v\wedge v\wedge\omega=0.
$$
所以形成一条有限余链复形
$$
0\longrightarrow \bigwedge^0V
\xrightarrow{d_0}\bigwedge^1V
\xrightarrow{d_1}\cdots
\xrightarrow{d_{n-1}}\bigwedge^nV
\longrightarrow0.
\tag{154.1}
$$
这是单个向量所确定的基本 Koszul 复形。称其在次数 $k$ 正合，若
$$
\ker d_k=\operatorname{im}d_{k-1}.
$$
复形条件仅保证右侧包含在左侧。正合性还须证明反向包含。

## 154.2 收缩同伦与正合性

**定理 154.1（单向量 Koszul 复形的正合性）。** 若 $v\ne0$，则 (154.1) 在每个次数 $0\le k\le n$ 都正合。

**证明。** 因 $v\ne0$，可选择线性泛函 $f\in V^*$ 使 $f(v)=1$。例如将 $v$ 扩充为一组基，并取第一个对偶基向量。定义次数降低映射 $h_k=\iota_f|_{\bigwedge^k V}$。由第153章反交换恒等式，对每个次数 $k$ 有
$$
h_{k+1}d_k+d_{k-1}h_k=I_{\bigwedge^k V}.
\tag{154.2}
$$
对于 $\omega\in\ker d_k$，第一项作用于 $\omega$ 得零，故
$$
\omega=d_{k-1}h_k\omega.
$$
故 $\omega$ 属于 $\operatorname{im}d_{k-1}$。结合 $d_kd_{k-1}=0$ 所保证的反向包含，得到正合。次数零时 $h_0=0$，上式说明 $d_0$ 的核为零；顶次数时 $d_n=0$，上式说明 $d_{n-1}$ 满射。该证明也适用于两个端点。$\square$

恒等式 (154.2) 称为收缩同伦恒等式。此处仅使用有限维线性映射的复合与加法。若 $v=0$，所有 $d_k$ 都是零映射，在任意非零外幂空间处均不正合，因此非零条件是必要的。

## 154.3 外乘映射的秩和零化度

若 $v\ne0$，可以取 $V$ 的一组基 $e_1,\ldots,e_n$，其中 $e_1=v$。第 $k$ 次外幂基元素依是否包含 $e_1$ 分为两类。含 $e_1$ 的基元素在楔乘 $v=e_1$ 后为零；不含 $e_1$ 的基元素经 $d_k$ 映到含 $e_1$ 的第 $k+1$ 次外幂基元素，且像向量对应不同的外幂基元素。

**命题 154.2（外乘映射的秩与零化度）。** 对非零 $v$ 与 $0\le k\le n$，
$$
\operatorname{rank}d_k=\binom{n-1}{k},\qquad
\dim\ker d_k=\binom{n-1}{k-1},
\tag{154.3}
$$
当下指标小于零或超过上指标时，二项式系数约定取零。

**证明。** 不含 $e_1$ 的 $k$ 次外幂基元素共有 $\binom{n-1}{k}$ 个，它们的像是独立的基向量，张成整个像；含 $e_1$ 的同次基元素共有 $\binom{n-1}{k-1}$ 个，张成整个核（因为其他基元素的像彼此独立），故得到 (154.3)。次数零仅有不含 $e_1$ 的基元素一，顶次外幂仅有含 $e_1$ 的一个基元素，因而公式也适用于端点。$\square$

这与正合性相一致：$\operatorname{rank}d_{k-1}=\binom{n-1}{k-1}=\dim\ker d_k$。在每个中间次数，正合不要求映射单射或满射，而是说明前一步的像等于当前映射的核。

## 154.4 Koszul Laplacian 与正交直和

以下令 $V$ 为实内积空间。仍取非零 $v$，记 $a=\|v\|^2>0$，$f=v^\flat$。第153章证明了外乘的伴随为缩并，因此
$$
d_{k-1}^*=\iota_f|_{\bigwedge^k V},\qquad
d_k^*=\iota_f|_{\bigwedge^{k+1}V}.
$$
这里 $d_{k-1}^*$ 和 $d_k^*$ 的源、目标次数不同，边界处仍按零空间约定。

由反交换恒等式，
$$
d_{k-1}d_{k-1}^*+d_k^*d_k=aI_{\bigwedge^k V}.
\tag{154.4}
$$

**定理 154.3（Koszul 正交分解）。** 对每个 $0\le k\le n$，有正交直和
$$
\bigwedge^kV
=\operatorname{im}d_{k-1}\ \mathbin{\perp\!\oplus}\ \operatorname{im}d_k^*.
\tag{154.5}
$$
对应的正交投影为 $a^{-1}d_{k-1}d_{k-1}^*$ 和 $a^{-1}d_k^*d_k$。

**证明。** 对来自两像空间的任意向量 $d_{k-1}\xi,d_k^*\eta$，有
$$
\langle d_{k-1}\xi,d_k^*\eta\rangle
=\langle d_kd_{k-1}\xi,\eta\rangle=0.
$$
另一方面，(154.4) 表明任意 $k$ 次外向量是这两个像空间中向量之和：
$$
\omega=\tfrac1a d_{k-1}d_{k-1}^*\omega+\tfrac1a d_k^*d_k\omega.
$$
两项所在空间互相正交且和为原向量，故它们就是各自正交分量，得到 (154.5) 和投影公式。$\square$

(154.4) 左侧是一个形如正算子之和的 Laplacian；本例恰等于固定正数 $a$ 乘恒等算子。对任意 $\omega\in\bigwedge^k V$ 取 (154.4) 的二次型，可得 $\|d_{k-1}^*\omega\|^2+\|d_k\omega\|^2=a\|\omega\|^2$；由于 $a>0$，两个范数同时为零当且仅当 $\omega=0$。故该 Laplacian 无非零核。因此调和核为零，与代数正合性一致。

## 154.5 楔积方程的最小范数解

给定 $1\le k\le n$ 的外向量 $\omega\in\bigwedge^k V$，考虑求 $\eta\in\bigwedge^{k-1}V$ 使
$$
v\wedge\eta=\omega.
\tag{154.6}
$$
正合性说明有解的充要条件是 $v\wedge\omega=0$。在有解情形中，可利用缩并构造唯一的最小范数解。

**命题 154.4（楔积方程的最小范数解）。** 在上述实内积空间与 $v\ne0$ 的条件下，若 $d_k\omega=0$，则 (154.6) 的唯一欧氏外幂范数最小解为
$$
\eta_0=\frac1a d_{k-1}^*\omega
=\frac{\iota_{v^\flat}\omega}{\|v\|^2},
\qquad
\|\eta_0\|=\frac{\|\omega\|}{\|v\|}.
\tag{154.7}
$$

**证明。** 由 $d_k\omega=0$ 和 (154.4)，有 $d_{k-1}d_{k-1}^*\omega=a\omega$，所以 $d_{k-1}\eta_0=\omega$，即 $\eta_0$ 为该方程的解。任意其他解写成 $\eta_0+\xi$ 且 $\xi\in\ker d_{k-1}$。因 $\eta_0$ 在 $d_{k-1}^*$ 的像中，它与 $\ker d_{k-1}$ 正交，故 $\|\eta_0+\xi\|^2=\|\eta_0\|^2+\|\xi\|^2$，唯一最小值于 $\xi=0$ 达到。又
$$
\|\eta_0\|^2
=a^{-2}\langle \omega,d_{k-1}d_{k-1}^*\omega\rangle
=a^{-1}\|\omega\|^2,
$$
故得范数公式。$\square$

该解公式中的分母来自 $v$ 的长度，而不是依赖外幂次数。故对于满足可解条件的任一次数，单次缩并及上述尺度因子即可给出最小范数解。

## 习题

<div data-mb-exercise="ch154-ex01">

**154.1** 在 $\mathbb R^3$ 中取 $v=e_1$，按标准外幂基分别求 $d_0,d_1,d_2$ 的像和核，验证相邻位置的正合性。

</div>

<div data-mb-exercise="ch154-ex02">

**154.2** 设 $V$ 为五维空间，且 $v\ne0$。利用 (154.3) 逐一计算次数 $0$ 至 $5$ 的六个映射 $d_k$ 的秩及核维数。

</div>

<div data-mb-exercise="ch154-ex03">

**154.3** 在三维实内积空间中取 $v=2e_1$。对于次数二的空间，求 $\operatorname{im}d_1$ 和 $\operatorname{im}d_2^*$，并写出两个正交投影对标准二阶外幂基的作用。

</div>

<div data-mb-exercise="ch154-ex04">

**154.4** 在 $\mathbb R^3$ 中取 $v=2e_1$、$\omega=e_1\wedge(3e_2+4e_3)$，检查楔积方程的可解性，计算最小范数解及其长度，并写出全部解的形式。

</div>

<div data-mb-exercise="ch154-ex05">

**154.5** 在 $\mathbb R^3$ 中取 $v=e_1$、$\omega=e_2\wedge e_3$。证明不存在 $\eta\in\mathbb R^3$ 使 $v\wedge\eta=\omega$，并利用正交分解给出该楔积方程的最小残差范数。

</div>
