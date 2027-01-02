# 第八十三章　Fitting 分解与秩的稳定

有限维线性算子的各次幂产生递增的核链与递减的像链；两链在有限次迭代后稳定。Fitting 分解将原空间表示为稳定核与稳定像的直和，算子在两子空间上的限制分别为幂零与可逆算子。本章证明分解定理并以多项式 Bézout 恒等式构造稳定像投影。

## 83.1 核与像链何时停止变化

设 $\mathbb F=\mathbb R$ 或 $\mathbb C$，$V$ 为维数 $n$ 的 $\mathbb F$ 向量空间，$A:V\to V$ 为线性算子。约定 $A^0=I$，定义
$$
K_j=\ker A^j,\qquad W_j=\operatorname{im} A^j
\qquad(j\ge0).
$$
若 $A^jv=0$，则 $A^{j+1}v=0$；而 $A^{j+1}v=A^j(Av)$。因此
$$
K_0\subseteq K_1\subseteq\cdots,\qquad
W_0\supseteq W_1\supseteq\cdots.
$$
由秩与零度之和等于 $n$，相邻核空间的维数增量等于相邻像空间的维数减量。

**命题 83.1（稳定判据）。** 若某个 $k\ge0$ 满足 $\operatorname{rank}A^k=\operatorname{rank}A^{k+1}$，则对每个 $j\ge k$ 都有 $K_j=K_k,W_j=W_k$。存在最小这样的 $k$，且 $0\le k\le n$。

**证明。** 相邻像空间有包含关系且维数相等，所以 $W_k=W_{k+1}$。由于 $AW_j=W_{j+1}$，迭代应用 $A$ 得所有 $W_j=W_k$（$j\ge k$）。相应核空间的维数不变且依次包含，故亦均相等。秩序列是从 $n$ 开始的非增非负整数序列；若前 $n+1$ 次均严格下降，则总下降量至少为 $n+1$，与秩非负矛盾，故存在某个 $k\le n$ 使相邻秩相等。$\square$

称最小这样的 $k$ 为 $A$ 的稳定指数（也常称 Drazin 指数）。指数为零当且仅当 $\operatorname{rank}I=\operatorname{rank}A=n$，即 $A$ 可逆。对非零维空间上的幂零算子，若其最小幂零指数为 $d\ge1$，则 $W_d=0$，故稳定指数 $k\le d$；若 $k<d$，由像链稳定性 $W_k=W_d=0$ 得 $A^k=0$，矛盾。因此稳定指数恰为 $d$。零维空间上仅有恒等算子与零算子相同，稳定指数为零。

## 83.2 稳定核与稳定像的直和

**定理 83.2（Fitting 分解）。** 若 $k$ 是稳定指数，则
$$
V=K_k\oplus W_k.
\tag{83.1}
$$
两项都在 $A$ 下不变；限制 $A|_{K_k}$ 幂零（其 $k$ 次幂为零；若 $K_k=0$，此条件亦成立），而 $A|_{W_k}$ 可逆。

**证明。** 若 $x\in K_k$，则 $A^kAx=A A^kx=0$，故 $Ax\in K_k$。像空间也不变，因为 $AW_k=W_{k+1}=W_k$。因此 $A|_{W_k}:W_k\to W_k$ 满射，有限维上亦为单射。

若 $v\in K_k\cap W_k$，则 $A^kv=0$，但 $A^k$ 在 $W_k$ 上是可逆限制算子 $A|_{W_k}$ 的 $k$ 次幂，故 $v=0$。又有 $\dim K_k+\dim W_k=n$，所以两者的直和为 $V$。限制在 $K_k$ 上的 $k$ 次幂为零由定义即得。$\square$

分别取 $K_k,W_k$ 的基并合为全空间的基，$A$ 具有块对角形式
$$
A\sim\begin{pmatrix}N&0\\0&B\end{pmatrix},
$$
$N$ 幂零而 $B$ 可逆。若 $K_k\ne0$，则 $N$ 的幂零指数为 $k$：若存在 $j<k$ 使 $N^j=0$，那么 $A^j,A^{j+1}$ 在 $K_k$ 上都为零而在 $W_k$ 上都可逆，故其秩已相等，与 $k$ 的最小性矛盾。

**命题 83.3。** 若 $T:V\to V$ 满足 $TA=AT$，则它保持 $K_k$ 和 $W_k$。

**证明。** 由交换性 $TA^k=A^kT$。若 $v\in K_k$，有 $A^kTv=TA^kv=0$，故 $Tv\in K_k$；若 $v=A^ku$ 属于 $W_k$，则 $Tv=TA^ku=A^kTu\in W_k$。$\square$

因此该分解与基的选择无关，而且每个与 $A$ 交换的算子均保持此分解的两个子空间。

## 83.3 由多项式构造稳定像投影

在 (83.1) 中令 $E$ 为沿 $K_k$ 向 $W_k$ 的投影：其在 $K_k$ 上为零，在 $W_k$ 上为恒等。由不变性有 $EA=AE$；且投影可由 $A$ 的多项式表达。

设 $h(t)$ 为 $A|_{W_k}$ 的特征多项式，若 $W_k=0$，则取 $h=1$。因为该限制可逆，$h(0)\ne0$。由 Cayley–Hamilton 定理，$h(A)$ 在 $W_k$ 上为零。由于 $t^k$ 和 $h(t)$ 互素，存在多项式 $u,v$ 使
$$
u(t)t^k+v(t)h(t)=1.
\tag{83.2}
$$

**命题 83.4。** 投影 $E$ 可以表示为
$$
E=u(A)A^k.
\tag{83.3}
$$

**证明。** 对 $K_k$ 中的向量，$A^k$ 作用后为零，所以式 (83.3) 在此处为零。对 $W_k$ 中的向量，$h(A)$ 在此处为零，在 (83.2) 中代入算子 $A$，得 $u(A)A^k+v(A)h(A)=I$，故 $u(A)A^k$ 在 $W_k$ 上为恒等。由直和分解可知这两个限制唯一确定线性映射，所以式 (83.3) 正是 $E$。$\square$

这一构造包含边界情形。若 $k=0$，$A$ 可逆，$E=I$；若 $W_k=0$，则 $E=0$。在一般情况下，$I-E$ 是沿稳定像向稳定核的投影。由于它们均为 $A$ 的多项式，故与所有和 $A$ 交换的算子均交换。

## 83.4 一个混合块例子

设
$$
A=\begin{pmatrix}
0&1&0\\
0&0&0\\
0&0&3
\end{pmatrix}.
$$
有 $\operatorname{rank}A^0=3$，$\operatorname{rank}A=2$，$\operatorname{rank}A^2=1$，此后秩恒为一，所以 $k=2$。稳定核为 $\operatorname{span}(e_1,e_2)$，稳定像为 $\operatorname{span}(e_3)$。可逆限制的特征多项式为 $h(t)=t-3$，而
$$
\frac{t^2}{9}-\frac{t+3}{9}(t-3)=1.
$$
所以公式 (83.3) 给出 $E=A^2/9=\operatorname{diag}(0,0,1)$。由该多项式表达式直接确定稳定像投影。

## 习题

<div data-mb-exercise="ch83-ex01">

**83.1** 令 $A=J_3(0)\oplus(2)$，其中 $J_3(0)$ 是三阶零特征值 Jordan 块（超对角元为 $1$）。计算从 $A^0$ 至 $A^4$ 的秩，求稳定指数、稳定核及稳定像。

</div>

<div data-mb-exercise="ch83-ex02">

**83.2** 令 $A=\begin{pmatrix}1&1\\0&0\end{pmatrix}$，求稳定指数和 Fitting 分解的两个子空间，说明投影到稳定像的矩阵是否就是 $A$ 本身。

</div>

<div data-mb-exercise="ch83-ex03">

**83.3** 令 $A=\begin{pmatrix}0&1\\0&2\end{pmatrix}$。利用 $A^2=2A$ 求稳定指数、稳定核和稳定像，并用 $A$ 的多项式写出稳定像投影。

</div>

<div data-mb-exercise="ch83-ex04">

**83.4** 设 $A$ 的稳定指数为 $k$，算子 $T$ 与 $A$ 交换。直接证明 $T$ 保持两个稳定子空间，并证明 $T$ 与稳定像投影 $E$ 交换。

</div>

<div data-mb-exercise="ch83-ex05">

**83.5** 令 $A=J_2(0)\oplus(3)$，按 (83.2) 找到满足条件的多项式 $u,v$，计算 $E$ 并验证它的像、核及幂等性。

</div>
