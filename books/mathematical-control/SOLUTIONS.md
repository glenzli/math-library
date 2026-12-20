# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由命题 1.2，在 $x_0=1$、$N=3$ 时，

$$
x_3=(-2)^3+(-2)^2\cdot 3u_0+(-2)\cdot 3u_1+3u_2
=-8+12u_0-6u_1+3u_2.
$$

按时间顺序取 $(2,-1,0)$，终点为 $-8+24+6=22$。倒序取 $(0,-1,2)$，终点为 $-8+6+6=4$。两串输入的和相同，但最早和最晚输入在终点表达式中的系数不同，所以不能用输入的和来确定终点。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** $B$ 的两列都是第一列的倍数，第一列非零，所以由命题 1.4，

$$
\mathcal R_1(0)=\{(s,0)^{\mathsf T}:s\in\mathbb R\}.
$$

计算得

$$
AB=\begin{bmatrix}1&2\\1&2\end{bmatrix},
\qquad
C_2=\begin{bmatrix}1&2&1&2\\0&0&1&2\end{bmatrix}.
$$

$C_2$ 的第一列和第三列线性无关：若它们的线性组合为零，第二坐标先迫使第三列的系数为零，第一坐标再迫使第一列的系数为零。因此 $\operatorname{rank}C_2=2$，由命题 1.4 得 $\mathcal R_2(0)=\mathbb R^2$。

设 $u_j=(p_j,q_j)^{\mathsf T}$，其中 $j=0,1$。由命题 1.2，

$$
x_2=ABu_0+Bu_1
=\begin{bmatrix}p_0+2q_0+p_1+2q_1\\p_0+2q_0\end{bmatrix}.
$$

要使 $x_2=(1,3)^{\mathsf T}$，第二坐标要求 $p_0+2q_0=3$，再由第一坐标得到 $p_1+2q_1=-2$。因此全部输入对按先后顺序为

$$
u_0=(3-2s,s)^{\mathsf T},
\qquad
u_1=(-2-2t,t)^{\mathsf T},
\qquad s,t\in\mathbb R.
$$

任取 $s,t$ 都满足两个坐标方程；反过来，任何解都由 $s=q_0$、$t=q_1$ 写成这种形式。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 由命题 1.4，零步可达集为 $\mathcal R_0(x_0)=\{(1,2)^{\mathsf T}\}$。计算 $Ax_0=(3,2)^{\mathsf T}$，而 $Bu_0=(0,u_0)^{\mathsf T}$，所以

$$
\mathcal R_1(x_0)=\{(3,s)^{\mathsf T}:s\in\mathbb R\}.
$$

目标 $(1,0)^{\mathsf T}$ 不属于其中任何一个集合，因此至少要两步。计算 $A^2x_0=(5,2)^{\mathsf T}$、$AB=(1,1)^{\mathsf T}$。由命题 1.2，要到达目标，需要

$$
ABu_0+Bu_1
=\begin{bmatrix}u_0\\u_0+u_1\end{bmatrix}
=\begin{bmatrix}-4\\-2\end{bmatrix}.
$$

取 $u_0=-4$、$u_1=2$。按定义 1.1 检查，第一步到 $(3,-2)^{\mathsf T}$，第二步到 $(1,0)^{\mathsf T}$。所以最少需要两步。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 任取一个从零出发的 $N+1$ 步终点。按定义 1.3，它由某串长度为 $N+1$ 的输入得到。这串输入的前 $N$ 项给出状态 $z\in\mathcal R_N(0)$。若最后一项为 $u$，定义 1.1 给出终点 $Az+Bu$。反过来，给定任意 $z\in\mathcal R_N(0)$ 和 $u\in\mathbb R^m$，先选一串到达 $z$ 的 $N$ 步输入，再在末尾接上 $u$，就能得到 $Az+Bu$。当 $N=0$ 时，前一串是空序列，$z=0$，同样成立。两个方向合起来便得到所求等式。

现在固定一个满足 $\mathcal R_{N+1}(0)=\mathcal R_N(0)$ 的 $N$。对 $k\ge N$ 归纳，起点 $k=N$ 时结论成立。若 $\mathcal R_k(0)=\mathcal R_N(0)$，使用刚证明的集合递推，

$$
\begin{aligned}
\mathcal R_{k+1}(0)
&=\{Az+Bu:z\in\mathcal R_k(0),\ u\in\mathbb R^m\}\\
&=\{Az+Bu:z\in\mathcal R_N(0),\ u\in\mathbb R^m\}\\
&=\mathcal R_{N+1}(0)=\mathcal R_N(0).
\end{aligned}
$$

所以一旦相邻两步的可达集相等，以后各步就不再扩大。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 甲成立时，由命题 1.4 有 $\operatorname{im}C_N=\mathbb R^n$。任取初始状态 $x_0$，向量 $-A^Nx_0$ 属于这个像，所以可选输入使 $C_Nv=-A^Nx_0$，其中 $v$ 按时间倒序堆叠。由同一命题，终点为 $A^Nx_0+C_Nv=0$。因此甲推出乙。

乙不一定推出甲。取

$$
A=\begin{bmatrix}1&1\\0&0\end{bmatrix},
\qquad B=\begin{bmatrix}1\\0\end{bmatrix}.
$$

这里 $A^2=A$，所以每个正整数 $N$ 都有 $A^N=A$。又因 $AB=B$，$C_N$ 的每列都是 $B$。对任意 $x_0=(a,b)^{\mathsf T}$，零输入的终点为 $(a+b,0)^{\mathsf T}$。前 $N-1$ 次输入取零，末次输入取 $-(a+b)$，由命题 1.2 可知终点为零。因此乙成立。然而由命题 1.4，从零出发只能到达第二坐标为零的状态，例如到不了 $(0,1)^{\mathsf T}$，故甲不成立。

若 $A$ 可逆，则 $A^N$ 也可逆。假设乙成立，任取目标 $y\in\mathbb R^n$，选初始状态 $x_0=-(A^N)^{-1}y$。由乙和命题 1.4，存在输入使 $0=A^Nx_0+C_Nv=-y+C_Nv$。于是 $y=C_Nv$ 属于 $\operatorname{im}C_N=\mathcal R_N(0)$。因 $y$ 任意，甲成立。因此在 $A$ 可逆的条件下，甲和乙等价。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 计算得 $CA=\begin{bmatrix}0&1\end{bmatrix}$，$CA^2=(CA)A=\begin{bmatrix}-2&3\end{bmatrix}$，故
$$
\mathcal O_3=\begin{bmatrix}1&0\\0&1\\-2&3\end{bmatrix}.
$$
由定义 2.1，$\mathcal O_1$ 是它的第一行，$\mathcal O_2$ 是它的前两行。$\mathcal O_1$ 的核含有 $(0,1)^{\mathsf{T}}$，而 $\mathcal O_2=I_2$ 的核为零。零次读数也不能区分二维初值，所以由命题 2.4，最少需要两次读数。

由命题 2.2，如果前三次读数是 $(r,s,t)^{\mathsf{T}}$，前两行强制初值为 $(r,s)^{\mathsf{T}}$，第三行强制 $t=-2r+3s$。反过来，若此等式成立，将 $(r,s)^{\mathsf{T}}$ 乘以 $\mathcal O_3$ 正好得到指定记录。因此条件成立时只有这一个初值，不成立时没有初值与之对应。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 由 $CA=\begin{bmatrix}\alpha&1\end{bmatrix}$ 得
$$
\mathcal O_2=\begin{bmatrix}1&\alpha\\\alpha&1\end{bmatrix}.
$$
一次读数总是不够，因为非零向量 $z=(-\alpha,1)^{\mathsf{T}}$ 满足 $Cz=0$。两次读数都为零时，初值 $(a,b)^{\mathsf{T}}$ 满足 $a+\alpha b=0$ 和 $\alpha a+b=0$。代入 $a=-\alpha b$ 得 $(1-\alpha^2)b=0$。

若 $\alpha\ne\pm1$，便有 $b=0$，进而有 $a=0$。由命题 2.4，两次读数足够；一次和零次都不够，故最少需要两次。若 $\alpha=\pm1$，上面的 $z$ 也满足 $\mathcal O_2z=0$。取 $u=(1,0)^{\mathsf{T}}$ 和 $v=u+z=(1-\alpha,1)^{\mathsf{T}}$，两者不同，但由命题 2.4，它们的前两次读数相同。又因 $A^2=I_2$，由命题 2.2 证明中的状态公式，每个初值的读数都满足 $y_{k+2}=y_k$。因此这两个初值在所有时刻读数相同，模型不可观测。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 写 $x_0=(a,b,c)^{\mathsf{T}}$，则 $x_1=(b,c,a)^{\mathsf{T}}$，$x_2=(c,a,b)^{\mathsf{T}}$。所以前三次读数分别是
$$
y_0=(a,2a)^{\mathsf{T}},\qquad
y_1=(b,2b)^{\mathsf{T}},\qquad
y_2=(c,2c)^{\mathsf{T}}.
$$
由命题 2.2，$K_m$ 就是使相应前 $m$ 次读数全为零的初值所成的空间。因此
$$
K_1=\{(0,b,c)^{\mathsf{T}}:b,c\in\mathbb R\},\qquad
K_2=\{(0,0,c)^{\mathsf{T}}:c\in\mathbb R\},\qquad
K_3=\{0\}.
$$
由命题 2.4，最少需要三次读数。前两次读数虽有四个分量，但每次的第二个分量都是第一个分量的两倍。这四个数只能决定 $a,b$，完全没有给出关于 $c$ 的约束。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 若条件 2 成立，在公式中取 $k=0$，就能由前 $m$ 次读数算出 $y_m$，故条件 1 成立。

反过来，设条件 1 成立。由命题 2.2，前 $m$ 次读数构成的记录是 $\mathcal O_m x_0$，而下一次读数是 $CA^mx_0$。令 $W=\operatorname{im}\mathcal O_m$，在 $W$ 上定义
$$
L(\mathcal O_m u)=CA^m u,\qquad u\in\mathbb R^n.
$$
如果 $\mathcal O_mu=\mathcal O_mv$，条件 1 保证 $CA^mu=CA^mv$，所以 $L$ 的取值与代表初值的选择无关。对 $U=\mathcal O_mu,\ V=\mathcal O_mv$ 及任意实数 $a,b$，有
$$
L(aU+bV)=CA^m(au+bv)=aL(U)+bL(V).
$$
因此 $L:W\to\mathbb R^p$ 是线性的。

把 $W$ 的一组基补成 $\mathbb R^{mp}$ 的一组基，在新增的基向量上指定取值为零，就把 $L$ 延拓成了全空间上的线性映射。设其矩阵为 $D\in\mathbb R^{p\times(mp)}$，按每 $p$ 列一块写成 $D=\begin{bmatrix}B_0&\cdots&B_{m-1}\end{bmatrix}$。因为 $D$ 在 $W$ 上与 $L$ 一致，所以对每条实际产生的记录，
$$
y_m=DY_m(x_0)=\sum_{j=0}^{m-1}B_jy_j.
$$
这个等式对任意初值成立。对任意 $k\ge0$，以 $x_k$ 为起点使用同一递推，由命题 2.2 证明中的状态公式，从这个起点算起第 $j$ 次更新后的输出是 $CA^jx_k=y_{k+j}$。把这些输出代入等式，就得到 $y_{k+m}=\sum_{j=0}^{m-1}B_jy_{k+j}$，即条件 2。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 由命题 2.2 证明中的状态公式，对 $j=0,\ldots,m-1$ 有 $y_{d+j}=CA^{d+j}x_0=(CA^j)A^dx_0$。按定义 2.1 的顺序叠放这些读数，得到所求矩阵
$$
\begin{bmatrix}CA^d\\\vdots\\CA^{d+m-1}\end{bmatrix}
=\mathcal O_m A^d.
$$
和命题 2.4 的证明一样，相减可知两个初值给出相同的延迟记录，当且仅当它们的差在 $\ker(\mathcal O_m A^d)$ 中。因此唯一识别任意初值等价于这个核为零。

若 $A$ 不可逆，由方阵的秩—零度公式，存在非零 $z$ 使 $Az=0$。由于 $d\ge1$，也有 $A^dz=0$，故乘积矩阵的核不为零。若 $A$ 可逆，则 $A^d$ 是双射。此时 $\mathcal O_m A^dz=0$ 等价于 $A^dz\in K_m$：当 $K_m=\{0\}$ 时，只能有 $z=0$；当 $K_m$ 含有非零向量 $w$ 时，非零向量 $(A^d)^{-1}w$ 就在乘积矩阵的核中。因此在 $A$ 可逆时，延迟记录能唯一识别任意初值，当且仅当 $K_m=\{0\}$。由命题 2.4，后一条件就是模型在前 $m$ 次读数下可观测。

在题给的二维模型里，取 $u=(1,0)^{\mathsf{T}}$ 和 $v=(0,1)^{\mathsf{T}}$。它们在时刻 $0$ 的读数分别为 $1$ 和 $0$，但更新一次后有 $Au=Av=(1,0)^{\mathsf{T}}$。从此两个状态都保持为 $(1,0)^{\mathsf{T}}$，所以从时刻 $1$ 起的全部读数都相同。

</div>
