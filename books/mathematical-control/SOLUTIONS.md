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

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 写 $A=-2I+N$，其中 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$、$N^2=0$。因 $-2I$ 与 $N$ 交换，级数相乘得
$$
e^{tA}=e^{-2t}(I+tN)=e^{-2t}\begin{pmatrix}1&t\\0&1\end{pmatrix}.
$$
于是 $e^{sA}B=e^{-2s}(s,1)^{\mathsf T}$。在 (3.2) 中换剩余时间变量并积分，
$$
x_1(t)=\int_0^t s e^{-2s}\,ds=\frac{1-(1+2t)e^{-2t}}4,\qquad
x_2(t)=\int_0^t e^{-2s}\,ds=\frac{1-e^{-2t}}2 .
$$
第一分量虽没有直接接收输入，但 $N$ 把第二分量的旧作用送到了第一分量，对应指数矩阵中的 $t e^{-2t}$ 项。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** $e^{tA}B=(e^{-t},0)^{\mathsf T}$，故
$$
G_T=\begin{pmatrix}(1-e^{-2T})/2&0\\0&0\end{pmatrix}.
$$
从 $x_0=(x_{01},x_{02})^{\mathsf T}$ 出发，终点组成 $\{(e^{-T}x_{01}+a,e^{-2T}x_{02})^{\mathsf T}:a\in\mathbb R\}$。第二坐标由零输入轨迹完全决定。对 $d=(a,0)^{\mathsf T}$，广义逆作用给 $(2a/(1-e^{-2T}),0)^{\mathsf T}$；代入 (3.5) 得
$$
u_*(s)=\frac{2a}{1-e^{-2T}}e^{-(T-s)},\qquad
\int_0^T u_*(s)^2\,ds=\frac{2a^2}{1-e^{-2T}}.
$$
矩阵不可逆并不妨碍在它的像上求最优输入；只是不可能用输入修改第二个方向。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 例题 3.4 的矩阵逆为
$$
G_T^{-1}=\begin{pmatrix}12/T^3 & -6/T^2\\ -6/T^2 & 4/T\end{pmatrix}.
$$
又 $B^{\mathsf T}e^{(T-s)A^{\mathsf T}}=(T-s,1)$，故
$$
\begin{aligned}
u_*(s)&=(T-s)(12a/T^3-6b/T^2)-6a/T^2+4b/T,\\
\int_0^T u_*(s)^2\,ds&=12a^2/T^3-12ab/T^2+4b^2/T .
\end{aligned}
$$
$(a,b)=(1,0)$ 时，$u_*(s)=6/T^2-12s/T^3$。直接积分得 $\int_0^T u_*(s)\,ds=0$，而 $\int_0^T(T-s)u_*(s)\,ds=1$。两个坐标看到的不是同一个时间加权，因此一个坐标回到零并不妨碍另一个坐标留下位移。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 在从 $jh$ 到 $(j+1)h$ 的区间内，取 $u(t)=v_j$，把 $x(jh)$ 当成新的初值。由 (3.2)，
$$
x((j+1)h)=e^{hA}x(jh)+\left(\int_0^h e^{(h-s)A}B\,ds\right)v_j .
$$
换 $s$ 为 $h-s$ 即得 $B_h$。题给 $A$ 的平方为 $-I$，级数给 $e^{tA}B=(\cos t,\sin t)^{\mathsf T}$，且 $[B,AB]=I_2$，故连续系统在任意 $T>0$ 完全可达。$h=2\pi$ 时 $A_h=I_2$、$B_h=0$，离散系统无论给多少常值输入都不能改变采样状态。这里丢掉的是一整圈里常值输入在两个方向上的净效应，不是连续方程自己失去了可达性。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 若 $u_1$ 是 $T_1$ 内从零到 $d$ 的最优输入，在 $T_2$ 内可以先以零输入等待 $T_2-T_1$（此时状态保持零），再完整使用 $u_1$。定常性保证新的终点仍为 $d$，新增区间的输入平方为零，故大时域的最小代价至多为原来的最小代价。另一方面，
$$
G_{T_2}-G_{T_1}=\int_{T_1}^{T_2}e^{tA}BB^{\mathsf T}e^{tA^{\mathsf T}}\,dt.
$$
任意向量 $z$ 的二次型是 $\int_{T_1}^{T_2}|B^{\mathsf T}e^{tA^{\mathsf T}}z|^2\,dt\ge0$，故矩阵半正定。这一结论不需要 Gram 矩阵满秩。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 因 $A$ 对称对角，(4.1) 的 $(i,j)$ 元是 $(A_{ii}+A_{jj})P_{ij}=-Q_{ij}$。所以 $P=\operatorname{diag}(1,2/3)$。取 $p_{\max}=1,p_{\min}=2/3,q_{\min}=2$，由 (4.3) 得
$$
\|e^{tA}\|_2\le\sqrt{3/2}\,e^{-t}.
$$
直接取对角指数得精确值 $\max(e^{-t},e^{-3t})=e^{-t}$ 对所有 $t\ge0$。这张 Lyapunov 证书给了正确的衰减指数，但统一换算两种范数时多付了一个常数因子。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 设 $P=\begin{pmatrix}p&r\\r&s\end{pmatrix}$。左边的对角元为 $-2p,2kr-2s$，非对角元为 $kp-2r$。匹配 $-I$ 得
$$
p=\tfrac12,\quad r=\tfrac{k}{4},\quad s=\tfrac12+\tfrac{k^2}{4}.
$$
$p>0$ 且 $\det P=1/4+k^2/16>0$，所以正定。给定初值的状态为 $e^{-t}(kt,1)^{\mathsf T}$，若 $\sqrt{1+k^2}>e$，则在 $t=1$ 的欧氏长度大于初始的 $1$。另一方面，$\dot V=-|x|^2<0$ 对这条非零解的每个时刻成立。前者看未加权坐标，后者看带有交叉项的二次型，彼此并不矛盾。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 式 (4.1) 给 $Q=\operatorname{diag}(2,0)$。取 $x_0=(0,1)^{\mathsf T}$，它在 $A$ 的零特征空间中，因此 $x(t)=x_0$ 恒定而不衰减。一般地，即使 $Q$ 只半正定，仍有 $V(t)\le V(0)$；由 $P\succ0$ 的上下特征值界，
$$
|x(t)|\le \sqrt{\frac{p_{\max}}{p_{\min}}}\,|x_0| .
$$
所以有统一有界性，也可直接读出原点的 Lyapunov 稳定性。但没有严格耗散量级，不能把有界性提升为趋零或指数衰减。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 标量的 (4.1) 是 $-4P=-Q$，即 $Q=4$。式 (4.4) 前面的范数因子为 $1$，指数率是 $(4-2\delta)/2=2-\delta$，所以 $|x(t)|\le e^{-(2-\delta)(t-s)}|x(s)|$。直接积分给
$$
x(t)=x(s)\exp\left(-2(t-s)+\int_s^t d(\tau)\,d\tau\right),
$$
用 $d(\tau)\le\delta$ 即得同一上界，而且常值 $d=\delta$ 时取等。$\delta=2$ 时可取 $d\equiv2$，这时 $\dot x=0$，非零初值不衰减。因此严格小于门槛的条件在这个标量范例里不能改成小于等于。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** $A_h=e^{-h}$，而
$$
Q_h=\int_0^h 2e^{-2t}\,dt=1-e^{-2h}.
$$
代入 (4.5) 得 $e^{-2h}-1=-(1-e^{-2h})$，恰好相等。$hQ=2h$，在 $h>0$ 时始终大于 $Q_h$（被积函数除起点外都小于 $2$）。展开指数有 $Q_h=2h+O(h^2)$，所以两者只在小步长极限里一阶一致；例如 $h$ 大时 $Q_h$ 趋一，而 $hQ$ 可以继续增大。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 给定 $x=x_0$，代价展开为 $(r+pb^2)u^2+2pab\,xu+(q+pa^2)x^2$。首项系数正，配方给唯一最优输入
$$
u_*=-\frac{pab}{r+pb^2}\,x,\qquad
V_0(x)=\left(q+\frac{pa^2r}{r+pb^2}\right)x^2.
$$
若 $p=0$，终点改变无代价收益，只有输入支出，故 $u=0$；若 $b=0$，无论有没有终点代价，输入都不改变任何状态，仍只会增加支出。两种情形都与公式一致。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** $P_1=I_2$，所以 $S_0=2$、$B^{\mathsf T}P_1A=(0,1)$，有
$$
K_0=(0,1/2),\qquad
P_0=I_2+A^{\mathsf T}A-K_0^{\mathsf T}(2)K_0
=\begin{pmatrix}2&1\\1&5/2\end{pmatrix}.
$$
当 $x_0=(1,2)^{\mathsf T}$ 时，$u_0=-1$、$x_1=(3,1)^{\mathsf T}$。原代价为 $\|x_0\|^2+u_0^2+\|x_1\|^2=5+1+10=16$；由 $P_0$ 算出的值也是 $2+4+10=16$。若将未知输入记为 $u$，原代价 $5+u^2+9+(2+u)^2$ 的最小点同为 $u=-1$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 对同一个时刻和同一个起始状态，两问题允许的输入序列相同。给定任一序列，它产生的终点状态也相同，故增大终点矩阵只增加或保持该序列的总成本；对相同集合取最小，较大终点权的值函数仍不低。由于这对任一初始向量 $x$ 都成立，得到 $P_k^{(1)}\preceq P_k^{(2)}$。

但一轮标量例取 $A=1,B=-1,Q_0=0,R_0=1$，终点权从 $0$ 增为 $1$，由练习 5.1 有 $K_0^{(1)}=0$、$K_0^{(2)}=-1/2$，数值并未增大。代价矩阵的半正定次序描述所有方向上的实际成本，不对反馈的每个坐标作这种比较。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 代入 $x_2=3+u_0+u_1$，两个输入驻点方程给 $u_0+x_2=u_1+x_2=0$，所以无约束解为 $(-1,-1)$；关于输入的 Hessian 正定，故唯一。当第二输入只能到 $-1/2$，逐项截断给 $(-1,-1/2)$，代价为 $7/2$。

取 $u_0=-5/4,u_1=-1/2$，则 $x_2=5/4$。输入梯度第一项为 $2(u_0+x_2)=0$，第二项为 $2(u_1+x_2)=3/2>0$。此时第二输入在下界，对所有可行的偏差 $\delta u_1$ 都有 $\delta u_1\ge0$，故一阶内积非负；由严格凸性，该点是唯一受限最小点，代价 $27/8<7/2$。第二轮不能像无约束时那样投入，第一轮就应多做一些；孤立地截断第二轮不作这种补偿。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** $P_2=1$，$S_1=2,K_1=1/2,P_1=3/2$；再得 $S_0=5/2,K_0=3/5,P_0=8/5$。最优序列为 $(u_0,u_1)=(-3/5,-1/5)$、$(x_1,x_2)=(2/5,1/5)$。从终点倒推，
$$
p_2=1/5,\quad p_1=x_1+p_2=3/5,\quad p_0=x_0+p_1=8/5 .
$$
这与 $P_kx_k$ 一致，且 $u_0+p_1=u_1+p_2=0$。原最优代价按次列为 $1+9/25+4/25+1/25+1/25=8/5$。

若全零输入，三次状态值都为 $1$，原代价为 $3$，超额是 $7/5$。在这条全零输入的状态轨迹上代入式 (5.4)，得到
$$
(5/2)(3/5)^2+2(1/2)^2=9/10+1/2=7/5,
$$
与直接相减一致。超额公式使用的是被评价路径的状态，不能换成最优轨迹上的状态。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 递推为 $P^{(n+1)}=1+P^{(n)}/(1+P^{(n)})$，从零得到 $1,3/2,8/5$。第一轮 $P^{(1)}=F_2/F_1=1$。若 $P^{(n)}=F_{2n}/F_{2n-1}$，则
$$
\frac{P^{(n)}}{1+P^{(n)}}=\frac{F_{2n}}{F_{2n+1}},\qquad
1+\frac{F_{2n}}{F_{2n+1}}=\frac{F_{2n+2}}{F_{2n+1}},
$$
归纳结束。$\varphi$ 是同一映射的正固定点，令 $e_n=\varphi-P^{(n)}$，相减得到
$$
e_{n+1}=\frac{e_n}{(1+\varphi)(1+P^{(n)})}.
$$
从 $P^{(0)}=0$ 起 $e_n>0$，故每轮剩余误差满足 $e_{n+1}\le(1+\varphi)^{-1}e_n$，实际比值趋于 $(1+\varphi)^{-2}$；最后一个结论用到了 $P^{(n)}\to\varphi$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 因 $B$ 只进入第一坐标，第二坐标不能由输入任意指定，所以系统不完全可达。但取 $L=(1,0)$ 时，$A-BL=\operatorname{diag}(0,1/2)$，显然可稳定。两个状态和代价已经分离；第一部分正是 $\varphi$ 的标量例，第二部分每轮把状态乘 $1/2$，无需也不能另作控制，所以
$$
P=\operatorname{diag}(\varphi,4/3),\qquad K=(\varphi/(1+\varphi),0).
$$
第二个条目还可由标量 Lyapunov 恒等式 $p-(1/2)^2p=1$ 算得 $4/3$，或直接把第二坐标的平方代价几何求和。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 第二坐标仍与输入无关，由初值 $x_{0,2}$ 产生的状态为 $x_{k,2}=2^k x_{0,2}$。前 $n$ 轮平方代价的系数是
$$
\sum_{k=0}^{n-1}4^k=(4^n-1)/3.
$$
当 $x_{0,2}\ne0$，这部分本身就给发散的无限代价。无论怎样选第一坐标的反馈，整个闭环都有一个不可改变的特征值 $2$（第二行始终 $(0,2)$），不能可稳定。因此有限期矩阵仍随 $n$ 单调增长，却没有统一上界；极限论证缺失的正是这一项。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** $Q=0$ 时零输入总给零代价，所以零终点的有限期矩阵保持 $0$，真实无穷期最优值也为零，任意非零输入都不是最优。代数方程是
$$
P=4P-\frac{4P^2}{1+P}=\frac{4P}{1+P},
$$
半正定解恰为 $P=0,3$。若选 $0$ 得 $K=0$，状态一般按 $2^k$ 增长；若选 $3$ 得 $K=3/2$，状态每轮乘 $1/2$，所花输入代价为 $(9/4)x_0^2\sum_{k\ge0}(1/4)^k=3x_0^2$。因此存在稳定的 Riccati 解并不意味着其反馈在这个半正定状态代价下最优；有限期极限不再稳定，也没有唯一半正定解。定理证明中「有限代价迫使状态趋零」在这里无法成立。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 沿 $x_k=F_L^k x_0$ 使用固定矩阵 $P$ 的配方式，右边每轮平方为 $x_k^{\mathsf T}(L-K)^{\mathsf T}S(L-K)x_k$。加到有限轮，把相邻 $P$ 项消去，再利用 $F_L^k x_0\to0$ 让末项消失，得到
$$
x_0^{\mathsf T}(P_L-P)x_0
=\sum_{k\ge0}x_0^{\mathsf T}(F_L^k)^{\mathsf T}(L-K)^{\mathsf T}S(L-K)F_L^k x_0 .
$$
矩阵和因 $F_L^k$ 几何衰减而收敛，且由任意 $x_0$ 的二次型相同推出题给的矩阵等式。正文标量例取 $L=1$ 时，$F_L=0$，只有第一轮存在偏差和输入，总代价为 $2x_0^2$。右边也只剩 $k=0$，其系数
$$
(1+\varphi)(1-\varphi/(1+\varphi))^2=\frac{1}{1+\varphi}=2-\varphi
$$
（使用 $\varphi^2=1+\varphi$），与 $P_L-P$ 一致。

</div>


## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**7.1** 把 $C$ 与 $CA=(-2,1)$ 叠起来，所得矩阵行列式为 $1$，所以可观测。写 $L=(\ell_1,\ell_2)^{\mathsf T}$，则 $A-LC=\begin{pmatrix}-2-\ell_1&1\\1-\ell_2&-2\end{pmatrix}$。目标迹为 $-7$，给 $\ell_1=3$；目标行列式 $12$，而新矩阵行列式为 $3+2\ell_1+\ell_2$，故 $\ell_2=3$。其特征多项式为 $\lambda^2+7\lambda+12$，两根恰为所求。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**7.2** 误差矩阵 $\begin{pmatrix}1-\ell_1&0\\-\ell_2&-3\end{pmatrix}$ 为下三角，特征值是 $1-\ell_1$ 与 $-3$。所以全部增益由 $\ell_1>1,\ \ell_2\in\mathbb R$ 给出。若隐藏对角元改为 $0$，同样的下三角结构始终有一个零特征值；该误差可不增长，但并不对任意初值指数衰减。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**7.3** 积分 $P=c^2\int_0^\infty e^{-2(a+\alpha)t}\,dt=c^2/[2(a+\alpha)]>0$。于是 $L=2(a+\alpha)/c$，$A-LC=a-2(a+\alpha)=-a-2\alpha$。由条件 $a+\alpha>0$，衰减指数 $a+2\alpha=\alpha+(a+\alpha)>\alpha$。这也说明定理中 $\alpha>\|A\|$ 是保证积分存在的方便充分条件，具体模型还可直接检查 $-D$ 的谱。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**7.4** 最初两行 $C=(1,0,0),CA=(0,1,0)$ 已强制不可观测向量的前两坐标均为零。第三坐标方向被 $A$ 保持，且 $Ce_3=0$，故 $N=\operatorname{span}\{e_3\}$。限制特征值是 $-\gamma$，可检测当且仅当 $\gamma>0$。两个耦合 $a,b$ 只从前两个坐标馈入第三个坐标，没有把第三坐标回送到输出，故不会改动 $N$ 或其限制特征值。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**7.5** 两轨迹之差为 $e^{At}v$，其中 $v$ 是初值差。若全部输出一致，则 $Ce^{At}v=0$ 对 $t\ge0$ 成立，在零点作各阶右导数得 $CA^kv=0$，前 $n$ 条即 $v\in N$。反过来 $N$ 对 $A$ 不变，$e^{At}$ 也保持 $N$，而 $C$ 在 $N$ 上为零，所以输出始终相同。若可检测，$A|_N$ 为 Hurwitz，从而状态差 $e^{At}v$ 指数衰减，即使它的初始大小不能从两次输出读数区分。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**8.1** 有 $F_c=1-3=-2,\ F_o=1-4=-3,\ BK=3$，所以两个特征值为 $-2,-3$。先得 $e(t)=e(0)e^{-3t}$，再解 $\dot x+2x=3e(0)e^{-3t}$，得到
$$
x(t)=e^{-2t}\bigl(x(0)+3(1-e^{-t})e(0)\bigr).
$$
它把反馈自身的衰减与观测误差传给状态的部分分开了。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**8.2** 代给定初值，$x(t)=2t e^{-t}$。若 $|x(t)|\le M e^{-t}$，则要求 $2t\le M$ 对所有 $t$，不可能。给任意 $0<\beta<1$，最大化 $2t e^{-(1-\beta)t}$ 得最大值在 $t=1/(1-\beta)$，值 $2/[e(1-\beta)]$。故可取这个 $M_\beta$，仍有严格的指数衰减，只是不能把无耦合的临界指数直接用作不带多项式因子的界。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**8.3** 标量 Lyapunov 方程为 $-4P_c=-1,\ -6P_o=-1$，故 $P_c=1/4,\ P_o=1/6$。$2(P_c BK)^2=2(3/4)^2=9/8$，可取 $\gamma=2$。于是 $V=x^2/4+e^2/3$，且（8.3）给 $\dot V\le-x^2/2-(2-9/8)e^2=-x^2/2-7e^2/8$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**8.4** 相减得
$$
\dot e=F_o e+B(u-\widehat u)-L d .
$$
设 $\|e^{tF_o}\|\le M_o e^{-\alpha_ot}$，变参数公式和有界输入给
$$
\|e(t)\|\le M_o e^{-\alpha_ot}\|e(0)\|
+\frac{M_o}{\alpha_o}(1-e^{-\alpha_ot})
  \big(\|B\|\|u-\widehat u\|_\infty+\|L\|\|d\|_\infty\big).
$$
差分里的输入项现在不再完全抵消。界控制的是与起步误差及两个扰动相联系的均匀误差，不保证误差本身趋零。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**8.5** 稳态误差满足 $0=-3e_\infty-4d$，故 $e_\infty=-4d/3$。状态的稳态式是 $0=-2x_\infty+3e_\infty$，所以 $x_\infty=-2d$。由 $u_\infty=-3(x_\infty-e_\infty)$ 得 $u_\infty=2d$，也符合原系统 $x_\infty+u_\infty=0$。两个闭环块仍稳定；常值读数偏移把平衡点移离零，并没有否定无偏移时的稳定性。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解。** 方程是 $2y_1=d_1+y_2$、$5y_2=2d_2+2y_1$。代入解得
$$
y_1=\tfrac58d_1+\tfrac14d_2,\qquad
y_2=\tfrac14d_1+\tfrac12d_2.
$$
这些系数恰为（9.2）的系数，因两增益分别是 $1/2,2/5$。例如取 $d_1=d_2$ 都是恒为一的序列，与全零解作比较，两个输出也分别为正的常值，三角不等式没有损失，两条界同时取等。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解。** 取 $u_k=(-1)^k$，其上确界范数为一。对 $k\ge1$，展开
$$
x_k=\frac34\sum_{j=0}^{k-1}(-1/2)^j(-1)^{k-1-j}
= (-1)^{k-1}\frac32(1-2^{-k}).
$$
因此 $\|x\|_\infty=3/2$，恰等于 $|b|/(1-|a|)$。没有一个有限时刻达到 $3/2$；但序列范数是上确界，不要求最大值被取到。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解。** 第二式为 $y_2=Sy_1/5$，所以第一式化成 $y_1=2Sd_1+\tfrac25 S^2y_1$。迭代得到 $y_1=2\sum_{j\ge0}(2/5)^j S^{2j+1}d_1$，这个级数在上确界范数下绝对收敛。于是 $y_1(2j+1)=2(2/5)^j$，偶数时刻为零。再延迟并乘 $1/5$，得 $y_2(2j+2)=(2/5)^{j+1}$，其他时刻为零。所给输入下 $\|y_1\|_\infty=2$；（9.2）用的是 $\gamma_1=2,\gamma_2=1/5$，只给统一上界 $2/(1-2/5)=10/3$。不同轮的脉冲在不同时刻出现，不会在这个输入上向同一坐标叠加。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解。** 先将 $y_2=-d_2-y_1$ 代回第一式，得到 $3y_1=2(d_1-d_2)$，故
$$
y_1=\tfrac23(d_1-d_2),\qquad
y_2=-\tfrac23 d_1-\tfrac13 d_2.
$$
对任意有界输入，解唯一且有界；两增益乘积却为二。改成 $G_2(u)=u/2$ 后，代回给 $y_1=2d_1+d_2+y_1$。若 $2d_1+d_2$ 不恒为零就无解，若恒为零则任取有界 $y_1$、令 $y_2=(d_2+y_1)/2$ 都是解，始终不唯一。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解。** 两套方程均由定理 9.2 得唯一有界解。在第一条输出差中，加减 $\widehat G_1(d_1+y_2)$；增量条件界定输入变化造成的差，统一误差界界定固定输入时的映射改变，故 $\delta_1\le\gamma_1\delta_2+\varepsilon$。第二个映射没变，给 $\delta_2\le\gamma_2\delta_1$。由 $\gamma_1\gamma_2<1$ 消元得到
$$
\delta_1\le\frac{\varepsilon}{1-\gamma_1\gamma_2},\qquad
\delta_2\le\frac{\gamma_2\varepsilon}{1-\gamma_1\gamma_2}.
$$
即使误差一开始只发生在第一个部件，它也可能沿反馈传到第二个部件；两个估计给出同一个分母由何而来。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** $PB=C^{\mathsf T}$ 强制 $3P=6$，故唯一候选 $P=2$。直接求导给 $\dot V=-4x^2+6ux$，于是（10.1）归结为 $4x^2\ge36\alpha x^2$ 对所有 $x$ 成立。故最大 $\alpha=1/9$；在任一非零状态上取这个最大值时恰好取等。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** $\dot V_i=x_i\dot x_i=x_i u_i$，以 $\alpha_i=0$ 满足（10.1）。互联后 $\dot x_1=-x_2$、$\dot x_2=x_1$。若 $(x_1(0),x_2(0))=(a,b)$，则
$$
x_1(t)=a\cos t-b\sin t,\qquad x_2(t)=a\sin t+b\cos t.
$$
求导和初值都可直接核验。整个状态等于所见输出，然而非零初值的范数恒为 $\sqrt{a^2+b^2}$，不会趋零。可检测性只能排除看不见的不衰减方向；本例缺少的是耗散。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 功率相加后 $\dot V=d_1y_1-y_1^2-2y_2^2$，第二个输出没有配对的外部供给，所以不必为估计它留出一半耗散。只用 $d_1y_1\le(d_1^2+y_1^2)/2$ 得
$$
V(T)+\tfrac12\int_0^T y_1^2\,dt+2\int_0^T y_2^2\,dt
\le V(0)+\tfrac12\int_0^T d_1^2\,dt .
$$
与（10.2）相比右边相同，而第二个输出的平方积分系数由一提高到二。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 取 $V_1=(x_1^2+z^2)/2$、$V_2=x_2^2/2$。新增的 $z^2/2$ 导数为零，故各自仍满足 $\dot V_i=u_i y_i-a_i y_i^2$，从而仍有定理 10.2 的输出界。$x_1,x_2$ 的零外部输入方程没变，二者按例题 10.3 衰减；$z$ 恒等于 $z(0)$。以 $(x_1,z,x_2)$ 排列状态，极限为 $(0,z(0),0)$。向量 $(0,1,0)^{\mathsf T}$ 是特征值零的特征向量，读数恰是零，因而不满足可检测性。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 若总储能取 $c_1V_1+c_2V_2$，内部供给之和为 $(-c_1\sigma+c_2\tau)y_1^{\mathsf T}y_2$，所以可取 $c_1=\tau,c_2=\sigma$，仍均为正。两条连线都是加号时，系数变成 $c_1\sigma+c_2\tau>0$，不能为所有 $y_1,y_2$ 消去这种供给。举例取两个部件 $\dot x_i=-x_i/2+u_i$、$y_i=x_i$，令 $d_i=0$、$\sigma=\tau=1$。若初态 $x_1(0)=x_2(0)=a\ne0$，两者保持相同并满足 $\dot x_i=x_i/2$，于是 $x_i(t)=ae^{t/2}$。这种增长不是部件单独不耗散，而是互联给入了净供给。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** $A_h=e^{-ah}$，$B_h=\int_0^h e^{-as}\,ds=(1-e^{-ah})/a$。当 $h>0$ 时 $B_h>0$，所以用一段任意常值输入便能把当前标量状态送到任意指定的下一采样值，离散系统可控。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** $\theta=\pi/2$ 时，$B_h=\omega^{-1}(1,1)^\top$，旋转后为 $\omega^{-1}(-1,1)^\top$，故维数二。$\theta=\pi$ 时，$B_h=\omega^{-1}(0,2)^\top$，$A_hB_h=-B_h$，两列同一直线，维数一。$\theta=2\pi$ 时，两个分量都为零，故可达维数零。三种情况均是精确采样的结论，不依赖近似误差。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** $AB=(-\alpha,\omega)^\top$ 与 $B=(1,0)^\top$ 独立，故连续可控。指数分开成 $e^{-\alpha h}e^{h\omega J}$，整圈给 $A_h=\rho I$ 且 $0<\rho=e^{-\alpha h}<1$。因 $\det A=\alpha^2+\omega^2>0$，
$$
B_h=A^{-1}(A_h-I)B=(\rho-1)A^{-1}B\ne0.
$$
所以所有可达列都在 $B_h$ 的直线上，维数一。无阻尼时 $\rho=1$，使 $B_h$ 也为零；阻尼打破同一拍内的精确抵消，但并没有拆开采样后的两个相同特征值。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** $A^2=0$，所以 $A_h=I+hA=\begin{pmatrix}1&h\\0&1\end{pmatrix}$，$B_h=(h^2/2,h)^\top$，$A_hB_h=(3h^2/2,h)^\top$。两列行列式为 $-h^3\ne0$。这里只出现一个不同的特征值零，虽然它的代数重数为二，也没有两个**不同**的连续特征值被混叠。并且 $\Phi_h(0)=h>0$，定理 11.1 同样适用。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 对实数，固定 $h>0$ 时 $e^{h\lambda}$ 严格递增，所以不同实特征值不会合并。积分 $\Phi_h(\lambda)=\int_0^h e^{s\lambda}\,ds$ 对所有实 $\lambda$ 严格正，包括零。两个充分条件总成立。定理 11.1 的证明保留了 Jordan 块中的幂零项，不需要额外要求 $A$ 可对角化。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** $F(s)=B$ 为常矩阵，故 $W=T_0BB^\top$。每拍 $B_h=hB,A_h=I$，普通离散和为 $N h^2 BB^\top=hT_0BB^\top$。按实际能量除以 $h$，得到 $W_h=W$。也可见 $\mathcal K^*z$ 本来就是常值函数，逐段平均不会损失任何贡献。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** $F(s)=(T_0-s,1)^\top$，所以
$$
W=\begin{pmatrix}T_0^3/3&T_0^2/2\\T_0^2/2&T_0\end{pmatrix}.
$$
每段上第二分量已恒定；第一分量减掉均值相当于减去直线在段中点的值。因此每段只在第一对角元损失 $\int_{-h/2}^{h/2}s^2ds=h^3/12$，总缺失矩阵为 $\operatorname{diag}(T_0h^2/12,0)$。目标为 $(1,0)^\top$ 时，用两个逆的首个对角元，得 $E=12/T_0^3$，且
$$
E_h=\frac{12}{T_0(T_0^2-h^2)}
\quad(N\ge2).
$$
若只有一段，终态映射的像是一条 $((T_0^2/2)u,T_0u)$ 的直线，给定目标不在其中；此时 $W_h$ 奇异，不能用其普通逆来算能量。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 原先每段恒值的输入在平分后仍是允许输入，所以原阶梯空间包含于新空间；对子空间的投影平方范数增大，故 $W_h\preceq W_{h/2}$，而到同一目标的可选集合变大，最小能量不增加。非嵌套网格没有这个包含关系。例如 $\omega=3,T_0=2\pi$ 的平面振子，$N=2$ 时每拍旋转角 $3\pi$、可达一维；$N=3$ 虽然间隔较小，每拍却旋转 $2\pi$，输入贡献恰为零，$W_h=0$。因此不存在仅按间隔排序的这种单调性。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** $F(s)=(\cos(T_0-s),\sin(T_0-s))^\top$。两分量平方在整圈各积成 $\pi$，交叉项为零，故 $W=\pi I$ 正定。$N=1$ 时 $h=2\pi$，积分 $B_h$ 两分量均为零，故 $W_h=B_hB_h^\top/h=0$。连续输入可分段利用方向变化，整圈只给一个常值却恰好全部抵消。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 从正交恒等式 $\|u_h-u_*\|_{L^2}^2=E_h(x)-E(x)$ 与 (12.3) 取平方根得到
$$
\|u_h-u_*\|_{L^2}\le\frac{\sqrt{2C}}{\alpha}\,h\,|x|.
$$
这里差值的**平方**是二阶，因此这一论证保证的才是一阶。要声称输入本身二阶，需给出额外结构或更强的四阶平方误差界，不能只改读能量指数。

</div>


## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 积分给 $P=b^2/(2a)$、$Q=c^2/(2a)$，所以 $\sigma=\sqrt{PQ}=|bc|/(2a)$。若 $x=S\tilde x$，两项为 $P/S^2$ 与 $S^2Q$。取 $S=(P/Q)^{1/4}=\sqrt{|b/c|}>0$，两项便都等于 $\sigma$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 两个标量通道独立，故 $P=\operatorname{diag}(2,25/8)$、$Q=\operatorname{diag}(1/2,1/200)$。逐项取乘积平方根得到 $(1,1/8)$。上题的缩放给 $S=\operatorname{diag}(\sqrt2,5)$。第二个通道的入口系数虽大，出口系数小且衰减更快，二者合成的过去到将来增益反而较小；不能只凭入口大小排序。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 换基给 $P'=T^{-1}PT^{-\mathsf T}$、$Q'=T^{\mathsf T}QT$，故 $P'Q'=T^{-1}PQT$，与 $PQ$ 相似。又 $PQ$ 与 $P^{1/2}QP^{1/2}$ 也相似，故其正特征值的平方根不变。$P$ 单独按合同而非相似变换；例如 $T=2I$ 就把 $P$ 的每个特征值除以四，虽然系统的输入输出无任何变化。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 输出为 $bc\,e^{-at}\int_{-\infty}^0 e^{as}u(s)\,ds$。这是非零秩一算子，两侧指数函数的 $L^2$ 范数都是 $1/\sqrt{2a}$，相乘给 $\|\mathcal H\|=|bc|/(2a)$。例如 $u(s)=\sqrt{2a}\,e^{as}$ 为单位长度输入，在 Cauchy–Schwarz 中达到等号。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** $P=\operatorname{diag}(1/2,0)$，$Q=\operatorname{diag}(1/2,1/4)$。过去输入只能生成形如 $(z,0)$ 的状态，未来输出的第一分量为 $e^{-t}z$，第二分量为零；标量第一通道非零，故 Hankel 秩一。在起始状态为零的输入输出问题中可只保留第一分量、第二输出补零；若允许独立指定非零的第二初始状态，第二输出会有自由衰减项，不能把此项也宣称无损删除。

</div>


## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 标量积分给 $\Sigma=\operatorname{diag}(1,1/4)$，所以上界为 $1/2$。取 $u_1=0$、$u_2=1$ 在 $[0,T]$ 上，随后关掉。输入能量为 $T$，误差第二分量在 $[0,T]$ 上为 $(1-e^{-3t})/2$。其平方积分除以 $T$ 趋于 $1/4$，故全输出误差与输入的范数之比的上确界至少 $1/2$，结合上界即精确等于 $1/2$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** $A$ 的特征多项式为 $r^2+r+1$，根在左半平面。$A+A^{\mathsf T}=\operatorname{diag}(0,-2)=-BB^{\mathsf T}=-C^{\mathsf T}C$，所以两张唯一的 Gram 矩阵都是 $I_2$。保留第一状态时 $\dot{\hat x}=0$，自由解不衰减；其输出虽恒为零，内部不为 Hurwitz。两侧的平衡奇异值都是 $1$，定理的谱分离条件不成立。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 整块 $\Sigma_2=\sigma I_2$ 已满足单块定理，不论内有几项，那个交叉项都用同一个因子 $\sigma^2$ 抵消，给 $2\sigma$。对独立标量通道，令单个被删除通道的参数为 $(-a,b,c)$，则其 $\sigma=|bc|/(2a)$。只在这一通道输入越来越长的常值，输出在大部分输入区间趋于常值 $bc/a$，故增益上确界至少 $|bc|/a=2\sigma$；整块上界可达为上确界，不要求存在某个有限能量输入精确饱和。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 仍令 $V=z_-^{\mathsf T}\Sigma z_-+\sigma^2 z_+^{\mathsf T}\Sigma^{-1}z_+$。现在 $z_-(0)=(0,w_0)$、$z_+(0)=(2v_0,w_0)$，故
$$
V(0)=2\sigma\|w_0\|^2+4\sigma^2v_0^{\mathsf T}\Sigma_1^{-1}v_0.
$$
积分同一不等式，舍去非负的 $V(T)$，得到 $\|y-\hat y\|_{L^2(0,T)}^2\le4\sigma^2\|u\|_{L^2(0,T)}^2+V(0)$。初态贡献必须单列，零输入并不保证误差为零。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 保留两个状态，整块删去 $0.4$ 和 $0.1$，定理给 $2(0.4+0.1)=1$，满足要求。若只保留一个状态，定理给 $2(2+0.4+0.1)=5$，不能据它保证 $1.01$。因此最小有证书的阶数为二；这不是断定一阶的实际误差必定大于 $1.01$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1。** 当 $D=0$，固定 $x$ 并沿任一方向取 $u=tv$，矩阵二次型相对 $t$ 只有线性项 $2t\,x^T(PB-C^T)v$。若有某对 $x,v$ 使其系数非零，取相应符号的充分大 $t$ 即使二次型为正。故 $PB=C^T$。此时只剩 $x^T(A^TP+PA)x$，要求它非正恰是该状态矩阵半负定。两个条件代回也立即得到（15.1）。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2。** 当前 $A=-2,B=1,C=-1,D=1$，所以 $S=2$，条件（15.2）为 $-4P+(P+1)^2/2\le0$，即 $P^2-6P+1\le0$。所有解为 $P\in[3-2\sqrt2,3+2\sqrt2]$，两端都为正。传递函数 $1-(s+2)^{-1}=(s+1)/(s+2)$。若去掉输出的 $u$，则 $S=0$，核条件要求 $P=-1$，不符合非负储能，所以不再存在该证书。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3。** 此时 $A=0,B=C=1,D=0$，取 $P=1$ 得 $\mathcal M(P)=0$。传递函数为 $1/s$；若 $s=\alpha+i\omega$、$\alpha>0$，其实部为 $\alpha/(\alpha^2+\omega^2)>0$。但零输入时 $x(t)=x(0)$ 并不衰减，状态矩阵有零特征值，故不是指数稳定。无源允许非耗散的储能，而非必须主动泄去它。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4。** 此例 $S=\operatorname{diag}(2,0)$，所以核条件看 $L$ 的第二项。若 $C=(1,3)^T$，它强制 $P=3$，这时第一项是 $P-1=2$，剩余条件为 $-6+2^2/2=-4\le0$，可行。若 $C=(10,1)^T$，必有 $P=1$，剩余条件为 $-2+(-9)^2/2>0$，不可行。若忽略核条件，第二种情形甚至可取 $P=10$ 使含 $S^+$ 的式子单独成立，但沿第二个输入方向有无二次约束的线性交叉项，会违反整个块不等式。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5。** 零初态的输入只驱动 $x_2$，输出也只读取 $x_2$，所以 $G(s)=1/(s+1)$，在右半平面的实部为正。如有 $P\succ0$，取第一坐标向量 $e_1$ 且 $u=0$，则 $e_1^T(A^TP+PA)e_1=2e_1^TPe_1>0$，矛盾。取 $P=\operatorname{diag}(0,1)$ 则 $PB=C^T$ 且 $A^TP+PA=\operatorname{diag}(0,-2)$，给出一个半正定证书。它恰不测量隐藏的不稳定状态。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** $Q_r=5$、$W_r=(2,3,0)^T/5$，故 $R_r=W_r^TW_r=(4+9)/25=13/25$。因 $J_r=0$，状态系数为 $-R_rQ_r=-13/5$。储能 $V_{\rm red}=5z^2/2$ 的导数是 $(5z)(-13z/5)=-13z^2=-(26/5)V_{\rm red}$，与 $Q_r^{1/2}R_rQ_r^{1/2}=13/5$ 所给的衰减率完全相符。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** 原 $A=\begin{pmatrix}0&1\\-1&-1\end{pmatrix}$，故 $G(s)=e_1^T(sI-A)^{-1}e_1=(s+1)/(s^2+s+1)$。低维 $A_r=0,B_r=1,Q_r=1$，传递函数 $G_r(s)=1/s$。它的储能 $z^2/2$ 在零输入时恒定，输入时导数等于 $u\,y_r$，故仍无源。但是它留下了零极点，零输入不衰减，常值非零输入甚至可令输出无界；不能把保无源等同于保稳定。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** 原矩阵 $A=(J-R)Q=\begin{pmatrix}-1&12\\-3&-4\end{pmatrix}$，$AV_r=(11,-7)^T/\sqrt2$。普通投影得到 $V_r^T AV_r=(11-7)/2=2>0$。能量投影给 $Q_r=5/2$、$W_r=(2,8)^T/(5\sqrt2)$，所以 $W_r^T AV_r=(22-56)/10=-17/5<0$。即使原矩阵有严格耗散，选错测试内积仍可能使降阶矩阵不稳定。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 基底换成 $V_rT$ 后，$Q_r'=T^TQ_rT$，而 $W_r'=Q V_rT(Q_r')^{-1}=W_rT^{-T}$。所以 $A_r'=T^{-1}A_rT,\ B_r'=T^{-1}B_r,\ C_r'=C_rT$，直通项不变。代入 $D+C_r'(sI-A_r')^{-1}B_r'$，两个 $T$ 与逆矩阵中的因子全部相消，仍给 $D+C_r(sI-A_r)^{-1}B_r$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** 取任意常量输入 $u$，原稳态为 $x_*=-A^{-1}Bu$。按假设写 $x_*=V_r z_*$。将 $A V_r z_*+Bu=0$ 左乘 $W_r^T$ 得 $A_r z_*+B_r u=0$，因低维 $A_r$ 可逆，这就是唯一低维稳态。输出 $C_rz_*+Du=CV_rz_*+Du=Cx_*+Du$，所以两者零频增益相同。一般频率的稳态响应涉及 $(sI-A)^{-1}B$，并不由 $A^{-1}B$ 的像空间条件纳入试探空间。

</div>

## 第十七章　持续参考信号与输出调节方程

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

$S=0_{2\times2}$，$P=(0,1)$，$Q=(-1,0)$，$A=-a,B=b,C=1,D=0$。零误差先给 $\Pi=(1,0)$；再由 $0=-a\Pi+b\Gamma+P$ 得 $\Gamma=(a/b,-1/b)$。取 $F=\Gamma+k_0\Pi$，输入等于 $-k_0(x-r)+(a r-d)/b$。状态误差就是 $e=x-r$，直接相减得 $e(t)=e(0)e^{-(a+bk_0)t}$，对任意误差初值，当且仅当 $a+bk_0>0$ 时都指数衰减。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

$C=1,D=0,Q=(-1,0),P=0$，零误差迫使 $\Pi=(1,0)$。因此 $\Pi S=(0,-\omega)$，运动方程给
$$
\Gamma=(a/b,-\omega/b).
$$
在理想轨迹上，$b\Gamma w=a r-\omega w_2=a r+\dot r$。若只补 $a r$，当状态恰好等于 $r$ 时其导数会变成零，不能跟着正在变化的参考。加上反馈 $-k_0(x-r)$ 且令 $a+bk_0>0$，便保持所需稳定性。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

有 $A=-1,B=1,C=1,D=-1,P=0,Q=-1,S=0$，所以
$$
\mathcal R(0)=\begin{pmatrix}1&-1\\1&-1\end{pmatrix},\qquad
(Pv,-Qv)^{\mathsf T}=(0,v)^{\mathsf T}.
$$
在非零参考方向上，两个相同行的输出却要求不同值，故不相容。原方程还直接给 $\dot x=-e-r$。若 $e(t)\to0$，则 $\dot x(t)\to-r\ne0$，从某时起导数同号且绝对值有正下界，积分得到 $x$ 无界。因此问题不仅是没选对一个反馈增益。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

此时 $S=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，由输出式有 $\Pi=(1,0)$，再由 $\Pi S=(0,1)$ 得 $\Gamma=(a/b,1/b)$。令 $u=(a w_1+w_2)/b-k_0(x-w_1)$，则 $\dot e=-(a+bk_0)e$，选 $a+bk_0>0$ 即可。理想轨迹上 $w(t)=(I+tS)w(0)$。若 $Z(I+tS)w(0)\to0$ 对所有初值成立，则对每个初值这一关于 $t$ 的一次多项式每个系数都为零；特别常数项为 $Z w(0)$，故 $Z=0$。这解开了本题的 Jordan 块，并非直接援引可对角化的假设。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

实际状态满足 $\dot x=-(a+bk_0+\epsilon)x+(a+bk_0)r$，稳定条件是 $a+bk_0+\epsilon>0$。所以平衡温度及其误差为
$$
x_*=\frac{a+bk_0}{a+bk_0+\epsilon}r,\qquad
e_*=-\frac{\epsilon r}{a+bk_0+\epsilon}.
$$
只要 $r\ne0$ 且参数误差非零，误差通常不为零。稳定只说明状态趋向某个平衡；是否调节，另外要检查这个平衡是不是参考值。

</div>

## 第十八章　积分跟踪的零频秩与鲁棒平衡

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

齐次矩阵是 $\begin{pmatrix}-(a+1)&-2\\1&0\end{pmatrix}$，$a=2$ 时特征多项式 $\lambda^2+3\lambda+2=(\lambda+1)(\lambda+2)$。平衡有 $x_*=r=3$，且 $0=-3x_*-2z_*+1$，故 $z_*=-4$。当 $a=3$，特征式变为 $\lambda^2+4\lambda+2$，两根 $-2\pm\sqrt2$ 仍负；平衡仍有 $x_*=3$，现在 $z_*=-11/2$。积分状态自己换了补偿量，而稳态温差仍为零。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

齐次矩阵的迹为 $-(\alpha+\varepsilon)$、行列式为 $\alpha\varepsilon+\beta$，所以两根实部为负：若根实则和负积正，若共轭则实部为迹的一半。平衡时 $x_*-r=\varepsilon z_*$，代入第一式得
$$
z_*=\frac{d-\alpha r}{\beta+\alpha\varepsilon},\qquad
e_*=\frac{\varepsilon(d-\alpha r)}{\beta+\alpha\varepsilon}.
$$
固定 $\varepsilon>0$ 时若 $d\ne\alpha r$，泄漏要求平衡时有非零的误差来维持 $z_*$，故不再精确调节。令 $\varepsilon$ 趋零时该误差趋零，且在 $\varepsilon=0$ 的积分系统中平衡误差恰为零。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

扩充矩阵为 $A_a=\begin{pmatrix}-1&0\\1&0\end{pmatrix}$ 和 $B_a=(1,-1)^{\mathsf T}$。行向量 $(1,1)$ 满足 $(1,1)A_a=0$ 且 $(1,1)B_a=0$，因此在任何状态反馈下都仍是零左特征方向。直接相加两个微分式得到 $\frac d{dt}(x+z)=-r$；所以 $x(t)+z(t)=x(0)+z(0)-rt$。当 $r\ne0$ 时不可能两状态都收敛到有限平衡。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

虽然控制器状态可以任意多，$D-CA^{-1}B$ 是 $2\times1$ 矩阵，其像至多一维。因此 $(D-CA^{-1}B)H(\ker F)$ 不可能是 $\mathbb R^2$，违反（18.4）。再看全状态积分扩充，零频矩阵有 $n+2$ 行却只有 $n+1$ 列，不能满行秩，也无法稳定这两个自由误差方向。本题针对任意二维参考；若所给全部参考限制在单一直线，维数反例本身就不排除跟踪。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

平衡时 $z_*=e_*/a_c$，$x_*=u_*=-(b_c/a_c+k_c)e_*$。用 $e_*=x_*-r$ 得
$$
e_*=-\frac{r}{1+k_c+b_c/a_c}.
$$
分母非零，因为齐次闭环 Hurwitz 时平衡线性方程可逆；也可直接由其行列式 $a_c(1+k_c)+b_c$ 验证。非零 $r$ 因而不可能零误差。若允许单独读入参考，取 $u=r$（或 $u=r-k_0(x-r)$ 且 $1+k_0>0$），则 $\dot e=-(1+k_0)e$（第一种对应 $k_0=0$）且不需要积分状态。这并不属于命题 18.4 只读误差的结构。

</div>

## 第十九章

[回到本章习题](19_sinusoidal_temperature_reference_and_resonant_internal_model.md#习题)

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

有 $G(i)=(1-i)/2$，取 $h=(1/2,-1/2)^\mathsf T$，两个新增根的导数均为 $-|G(i)|^2/2=-1/4$。把 (19.2) 乘上 $s+1$ 得完整特征多项式
$$
 (s+1)(s^2+1)+\epsilon(s-1)/2
 =s^3+s^2+(1+\epsilon/2)s+1-\epsilon/2 .
$$
也可直接对三维齐次矩阵取行列式，因此乘法没有给这个多项式添额外特征值。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

把 $h$ 变号会把两根的导数一起从 $-1/4$ 改为 $+1/4$。在零增益时这对共轭根的实部均为零，所以取充分小的正 $\epsilon$ 时它们都进入右半平面。这里不仅失去了上一题的证书，还确实失稳。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

无论热负荷是加在状态还是读数上，稳定闭环对同频强迫都产生一个唯一的同频稳态。此时 $\widehat e=-C\widehat x-\widehat d_y$，且 $(i\omega I-S)\widehat z=g\widehat e$。左乘 $(1,i)$ 后得到 $0=\widehat e$。所以模型中的测量误差趋于零；存在读数偏置时，不能由此断言真实温度同样没有偏差。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

分母在 $\pm i\omega$ 都不为零，但分子在两处均为零。式 (19.2) 的无增益部分 $s^2+\omega^2$ 和有增益部分在这两点都为零，因而无论取何种 $\epsilon,h$，该对虚轴特征值都留下。原模型的极点安稳并不保证输入对每个频率的输出有效。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

由于 $\nu>0$ 且 $\nu\ne\omega$，可解出 $\widehat z=(i\nu I-S)^{-1}g\widehat e$。代入 $\widehat y=\epsilon G(i\nu)h^\mathsf T\widehat z$ 及 $\widehat e=\widehat r-\widehat y$，对非零参考得到
$$
    \frac{\widehat e}{\widehat r}
    =\left[1+\epsilon G(i\nu)h^\mathsf T(i\nu I-S)^{-1}g\right]^{-1}.
$$
分母有限，而且若为零，则消去状态后的齐次方程给出闭环在 $i\nu$ 有特征值，与稳定矛盾。这一比值不为零，不是共振节点上的消去现象。

</div>

## 第二十章

[回到本章习题](20_finitely_many_input_frequencies_and_internal_model_dimension.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

$G(0)=1/2$、$G(i)=(2-i)/5$、$G(2i)=(1-i)/4$。故三个块按常值、频率一、频率二排列是 $1/2$、$(2/5,-1/5)$、$(1/4,-1/4)$。常值特征值的导数为 $-(1/2)^2=-1/4$，另两对特征值的实部变化率是 $-1/10$ 与 $-1/16$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

令 $\ell=(1,i,-1,-i)$。两个局部行各自都是 $i\omega$ 的左特征行，而 $\ell g=1-1=0$。于是 $(0,\ell)M=(-\ell gC,\ell S)=(0,i\omega\ell)$，与控制器输出的反馈权重无关。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

非零频率需要三对共轭特征值，零频率还需要一个零特征值，所以任何满足题意的实控制器至少七维。如果频率二的分量出现两次，这两项的复幅相相加仍是频率二的一项，参考函数的集合没有变，因此不需要提高下界。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

只取频率 $\omega_2$ 的非零参考，外扰置零。若闭环稳定并实现零误差，在同频稳态必有 $\widehat r=\widehat y=G(i\omega_2)H\widehat z=0$，矛盾。别的模态怎样选择并不改变这个等式，因为线性定常模型对单频强迫的稳态不混合频率。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

代 $s=i\eta$ 到上一章的多项式，实虚部分别给出
$$
   \eta^2=1-\epsilon/2,\qquad \eta(1+\epsilon/2-\eta^2)=0 .
$$
对 $0<\epsilon<2$，第一式迫使 $\eta\ne0$。两式一起要求 $\epsilon=0$，矛盾。根连续；充分小的正增益已经严格稳定，在此区间内又无穿越虚轴，故整个区间内都稳定。$\epsilon=2$ 时有零根；$\epsilon>2$ 时常数项为负，而多项式沿正实轴最终为正，因此有正实根，不稳定。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1　解。** 形式相乘得 $T(s)=1/(s+a)$。但单位阶跃给实际输入的变换
$$
 \frac{U(s)}s=\frac{s+a}{s(s-z)}
 =-\frac{a}{z}\frac1s+\left(1+\frac a z\right)\frac1{s-z}.
$$
于是 $u(t)=-a/z+(1+a/z)e^{zt}$ 在 $t\ge0$ 发散。输出的稳定极点掩盖了内部输入的不稳定；(21.1) 的证明要求 $U$ 在 $z$ 解析，恰好排除了这一做法。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2　解。** 当 $s$ 大时 $T(s)=a^3/(z^2s)+O(s^{-2})$，系数是连续冲激响应在 $0^+$ 的值，也就是阶跃输出初始斜率。可直接核对：$T(s)$ 中二次项与 $(s+a)^{-3}$ 相乘时产生系数 $a^3/z^2$ 的 $(s+a)^{-1}$ 项，其他项的冲激响应在零点为零。因此 $y'(0^+)=a^3/z^2>0$，正向起步。最终值 $T(0)=1$，且 $T(z)=0$；由 (21.1) 指数平均仍为零，须有负段。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3　解。** 每个零点都给 $\int_0^\infty e^{-z_jt}y(t)dt=0$。由第一个可知必有负值，正值又因最终为正而存在。若没有“较早的正值、较晚的负值”，取一个分界 $c$，使全部负值位于其左、全部正值位于其右。令 $d=z_2-z_1>0$，由两条积分等式得到
$$
 0=\int_0^\infty e^{-z_1t}(e^{-dt}-e^{-dc})y(t)\,dt .
$$
括号在 $c$ 左正右负，因此整个被积函数非正，在 $c$ 右的正尾段还严格为负。矛盾，所以某个负值之前必须也有一个正值。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4　解。** 联合 $M\ge m\ge b/(e^{zt_s}-1)$，可得 $e^{zt_s}\ge1+b/M$，于是 $t_s\ge z^{-1}\log(1+b/M)$。在给定参数下，$1+b/M=20$，从而 $t_s\ge2\log20\approx5.9915$，时间单位随 $z$ 的单位而定。这是必要的最早时间，不等于达到该时间已可实现。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5　解。** 从 (21.3) 得
$$
 y_a'(t)=\frac{a^2}{z}e^{-at}\big[(a+z)t-1\big].
$$
导数先负后正，唯一最低点为 $t_*=(a+z)^{-1}$，代回得 $y_{\min}=1-(1+a/z)e^{-a/(a+z)}$。固定 $z$ 并增大 $a$，$t_*$ 严格减小。令 $x=a/z$，则反向深度 $m=(1+x)e^{-x/(1+x)}-1$ 的导数是 $e^{-x/(1+x)}x/(1+x)>0$，反向更深。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1　解。** 对复参考 $e^{i\omega t}$，第一条逆公式积分为
$$
 \int_0^\infty e^{-z\theta}(a+i\omega)e^{i\omega(t+\theta)}\,d\theta
 =\frac{a+i\omega}{z-i\omega}e^{i\omega t}.
$$
取实部给余弦参考的命令，振幅为 $\sqrt{(a^2+\omega^2)/(z^2+\omega^2)}$。若预先约定参考一定是这条正弦，未来可由模型外推，不必重新读取；但一般有界参考允许过去相同而未来不同，正弦例子不能改变这一更大参考类的最坏情况。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2　解。** 对 $t<0$，未来参考从 $\theta=-t$ 起才为一，故 $u_*=(a+z)e^{zt}/z$。对 $t>0$，无求导公式给 $u_*=-1+(a+z)/z=a/z$。令 $K(t)=\int_0^\infty e^{-a\theta}u_*(t-\theta)\,d\theta$。在 $t<0$，$K=e^{zt}/z$，所以 $-u_*+(a+z)K=0$。在 $t>0$，按 $\theta=t$ 分段得
$$
 K(t)=\frac{1-e^{-at}}{z}+\frac{e^{-at}}{z}=\frac1z ,
$$
故 $-u_*+(a+z)K=1$。阶跃以前对象输入已有指数预作用，但两项在输出上恰好抵消。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3　解。** 常值参考的有界逆是 $u_*=(a/z)C$。直接截断无求导公式得到
$$
 u_P=\left[\frac a z-\frac{a+z}{z}e^{-zP}\right]C,\qquad
 V_P=\frac a z(1-e^{-zP})C .
$$
通过直流增益 $G(0)=z/a$ 后，直接截断的输出误差为 $-[(a+z)/a]e^{-zP}C$，加终端值的输出误差为 $-e^{-zP}C$。在这条参考上，后者的输出误差绝对值更小；结论并不否定截断公式在一般参考类上的输入极小极大性质。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4　解。** (22.4) 给 $\|y_P-r\|_\infty=e^{-zP}\|r\|_\infty$，因为整轴上的平移不改变上确界。参考类包含常值 $R$，所以最坏误差确为 $R e^{-zP}$。要求它不超过 $\eta$ 等价于 $P\ge z^{-1}\log(R/\eta)$。这对 (22.3) 的输出误差是确切阈值。输入重建误差则是相对于 $u_*$ 来量，单位和算子都不同，见 (22.2)。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5　解。** 取 $r_1$ 恒零，$r_2$ 为支撑在 $(t+P+1,t+P+2)$ 内的一段光滑非负凸起，非恒零，且其幅度不超过 $R$。直到 $t+P$，两参考完全相同；但 (22.1) 给 $u_{*,1}(t)=0$，给 $u_{*,2}(t)=(a+z)\int_0^\infty e^{-z\theta}r_2(t+\theta)d\theta>0$。因此任何只知共同可见数据的规则，至少无法精确匹配其中一条。令 $P=0$ 就得到纯因果的情形。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 令 $g(t)=\tfrac12\log(a^2+t^2)$。对有限 $R$，$b$ 从 $0$ 变到固定值造成的积分差为
$$
 \int_0^b [g(R+u)-g(R-u)]\,du.
$$
在有界 $u$ 区间上，两个端点与 $R$ 的差有界，且 $g'=O(1/R)$，所以积分差趋零。单个非实根的分子移位后，比值对数在 $\omega\to+\infty$ 可以有 $-b/\omega$ 的项，不能把它当成正半轴绝对可积；负半轴恰好抵消这部分。实系数传递函数的共轭根成对出现，处理完整 $\log|S|$ 后既偶对称又有 $O(\omega^{-2})$ 衰减，才可将整条实轴的积分除以二。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 每个因子在无穷远写成 $s(1-z_j/s)$ 或 $s(1-p_j/s)$，乘积分别给 $1-\sum z_j/s$ 与 $1-\sum p_j/s$ 的首项，取比即 $c_\infty=\sum p_j-\sum z_j$。对于 $L=2/(s+3)$，$S=(s+3)/(s+5)$、$c_\infty=-2$，且没有右半平面零点，所以积分为 $-\pi$。全频率 $|S(i\omega)|^2=(\omega^2+9)/(\omega^2+25)<1$，在无穷远才趋于一。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 模平方的分母减分子为 $6(8-2\omega^2)$，唯一正交点为 $\omega=2$。低于 $2$ 时分母大于分子，故 $|S|<1$；高于 $2$ 时反之。$S$ 的零点均为 $-1$，两个稳定极点为 $-1\pm i\sqrt6$，都没有右半平面零点，且两根和相同使 $c_\infty=0$，所以对数积分为零。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** $S=(s-1)(s+3)/(s+1)^2$。零点的绝对实部和为 $1+3=4$，极点的为 $1+1=2$，用公式得到半轴积分 $\pi(4-2)/2=\pi$。$S$ 的极点可以判断这个从输出扰动到输出的传递函数稳定；若原有互联还存在未体现在该传递函数中的内部状态，仅由 $S$ 不能判断它们是否都稳定。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 总积分为 $\pi p$，低频部分至多为 $\omega_0\log\epsilon$，所以
$$
 \int_{\omega_0}^\infty\log|S(i\omega)|\,d\omega
                    \ge\pi p+\omega_0\log(1/\epsilon).
$$
这是普通面积下界，不给上方积分区间的有效宽度。只考虑这一个约束，较大的面积可以由较小的高度乘较宽的频带提供；因此不能单凭它得到大于一的统一峰值下界，还需额外的形状、频宽或插值限制。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 写 $p=u+iv,s=x+iy$，$u>0$。则
$$
 |s+\bar p|^2-|s-p|^2=(x+u)^2+(y-v)^2-(x-u)^2-(y-v)^2=4xu.
$$
在 $x=0$ 刚好为零，故边界模相同；$x>0$ 时严格为正，所以 $|b_p|<1$。每个因子的零点正好除去 $S$ 的一个右半平面零点；虚轴上模不变。去掉因子后 $\log|S_{\rm out}|$ 在开半平面内没有对数奇点，且延伸到边界有界，所以可以使用 Poisson 表示。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** $|B(x)|=|(x-3x)/(x+3x)|=1/2$，所以 $G_x=\log2$。频带止于 $x$，其权重为 $\theta=(2/\pi)\arctan1=1/2$。由 (24.3)，$M_s\ge\exp[2\log2+\log3]=12$。若不再有这颗右半平面零点且没有别的，$B=1$，原来约束中的 $G_x$ 变为零。同一公式则给 $M_s\ge3$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 用 $w_x$ 在保护频段的积分重新定义
$$
 \theta=\frac2\pi\left[\arctan(\omega_2/x)-\arctan(\omega_1/x)\right].
$$
在频段中仍有 $\log|S|\le\log\epsilon$，其外（此时有低频和高频两部分）总权重仍为 $1-\theta$，对数至多 $\log M_s$。于是仍有 $G_x\le\theta\log\epsilon+(1-\theta)\log M_s$，峰值公式结构不变，只替换频带权重。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 有 $B(x)=(x-p)/(x+p)$、$S_{\rm out}(x)=(x+p)/(x+b)$，所以加权积分为 $\log[(x+p)/(x+b)]$。亦可观察边界上 $|i\omega-p|=|i\omega+p|$，积分无法区别处在边界两侧的这对镜像根。内部的 $\log|S(x)|=\log[|x-p|/(x+b)]$ 还含 $\log|B(x)|<0$，故不等于加权积分。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 权重为
$$
  \frac1\pi\left[
      \arctan\frac{W-y}{x}+\arctan\frac{W+y}{x}\right].
$$
它关于 $y$ 偶对称。在 $y>0$，对第一项求导为 $-x/[x^2+(W-y)^2]$，第二项为 $x/[x^2+(W+y)^2]$；前者绝对值更大，所以和严格下降。该权重在 $y=0$ 最大。若插值点不在实轴，移除核中的 $y$ 就会把权重错放到以零为中心的频带，进而把其他频段的抑制误算为与该插值条件最相关。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解答 25.1。** 把方程在几乎处处乘 $e^{2(t-s)}$，积分得到

$$
x(t)=e^{-2(t-s)}x(s)+\int_s^t e^{-2(t-\tau)}u(\tau)\,\mathrm d\tau.
$$

若输入本质幅度至多为 $M$，由指数核非负，有

$$
|x(t)|\le e^{-2(t-s)}|x(s)|+\frac M2(1-e^{-2(t-s)}).
$$

取 $x(s)\ge0$ 与几乎处处为 $M$ 的常值输入，初态和积分项都非负，而且核乘的输入等于其幅度界，所以取等。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解答 25.2。** 围栏中的输入项至多为 $(2\cdot\tfrac12)^{1/3}=1$。初态项为 $2/\sqrt{1+4(t-s)}$，当 $1+4(t-s)\ge4$、即 $t-s\ge3/4$ 时至多为 $1$。因此从 $s+3/4$ 开始保证 $|x(t)|\le1$。以后任何时刻的初态项更小，而区间输入幅度仍受 $1/2$ 约束，所以每个较晚时刻都满足该界。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解答 25.3。** $x(t)=x(s)\exp(-(t-s)+\int_s^t u(\tau)\,\mathrm d\tau)$。在所给区间内有 $\int_s^t u(\tau)\,\mathrm d\tau\le d(t-s)$，所以 $|x(t)|\le e^{-(1-d)(t-s)}|x(s)|$。当 $d<1$ 时这是统一的正速率。允许 $d=1$ 时可取 $u=1$ 与任一非零初态，此时 $\dot x=0$，状态始终不衰减。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解答 25.4。** 沿解求导得 $\dot V=2(-1+u)x^4/(1+x^2)^2=2(-1+u)V^2$。有限的 $x$ 总有 $V(x)<1$，所以 $V(x)>2|u|$ 迫使 $|u|<1/2$，进而 $\dot V\le-V^2$。当 $u=2$ 时，$\dot x=x^3$，从 $x(0)=1$ 得 $x(t)=(1-2t)^{-1/2}$，在 $t$ 从下方趋于 $1/2$ 时发散。这个 $V$ 有界，无法从下方控制任何无界的 $\mathcal K_\infty$ 类径向函数，故其有界性不能防止状态爆破。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解答 25.5。** 沿解有 $\dot V=-x^2-x^4+xu\le-x^2/2+u^2/2=-V+u^2/2$。在指数历史项中，$e^{-(t-\tau)}u(\tau)^2=e^{-(t-\tau)}e^{-(\tau-s)}=e^{-(t-s)}$，与积分变量无关。于是

$$
V(x(t))\le e^{-(t-s)}\left(V(x(s))+\frac{t-s}{2}\right).
$$

右端趋零，由 $V(x(t))=x(t)^2/2$ 可知状态趋零。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解答 26.1。** 取 $W=4V_1+V_2$，直接相加得到 $\dot W\le-(8-4)V_1-3V_2+4\sigma(|u|)=-4V_1-3V_2+4\sigma(|u|)$，从而 $\dot W\le-W+4\sigma(|u|)$。对应的最小比较速率为 $\min\{2-4/4,3\}=1$。若 $p=2$，$V_1$ 的系数变为零，所得最小速率为零，因此这条加权不等式本身无法给出正衰减率。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解答 26.2。** 用积分因子得到 $y(t)=\int_0^t e^{-(t-s)}e^{-s}\,\mathrm ds=t e^{-t}$。直接估计用到 $\|x\|_{[0,t],\infty}=1$，得到 $|y(t)|\le1-e^{-t}$，它不趋零。对于正的 $t$，从 $t/2$ 重新估计时，输入幅度至多 $e^{-t/2}$，而 $|y(t/2)|\le1$。故

$$
|y(t)|\le e^{-t/2}|y(t/2)|+(1-e^{-t/2})e^{-t/2}\le2e^{-t/2},
$$

从这条重新启动的估计也能读出趋零。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解答 26.3。** 正整数形成零测集，故 $U_\infty=1/4$，这些点的读数也不影响积分解。第一段的幅度增益为 $\gamma_1(d)=d/2$，第二段以 $x$ 为输入时的增益为 $\gamma_2(d)=2d/3$。因此 $\limsup|x(t)|\le1/8$、$\limsup|y(t)|\le1/12$。对 $t\ge1$，第一段实际上满足常值输入方程，故 $x(t)-1/8=(x(1)-1/8)e^{-2(t-1)}$。以 $Y=y-1/12$ 写第二方程，得到

$$
Y(t)=e^{-3(t-1)}Y(1)+
2(x(1)-1/8)(e^{-2(t-1)}-e^{-3(t-1)}).
$$

所以两状态确实分别趋于 $1/8$ 和 $1/12$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解答 26.4。** $(1,2)$ 给 $W(s)=1+2^2/2=3$，且零输入时 $\dot W\le-W/2$，因此 $W(t)\le3e^{-(t-s)/2}$。由 $x^2\le W$ 和 $y^2\le2W$，开平方给

$$
|x(t)|\le\sqrt3\,e^{-(t-s)/4},\qquad
|y(t)|\le\sqrt6\,e^{-(t-s)/4}.
$$

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解答 26.5。** 若 $x(s)=y(s)=a\ne0$，则 $x(t)=y(t)=a e^{(k-1)(t-s)}$ 同时满足两个方程。当 $k=1$ 它保持非零；$k>1$ 时绝对值增长。若 $0\le k<1$，有 $\dot V=-x^2-y^2+2kxy\le-(1-k)(x^2+y^2)=-2(1-k)V$。积分并开平方，得到联合欧氏长度以统一速率 $1-k$ 衰减。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解答 27.1。** 在给定 $x_0=3/4$ 时，关于 $u$ 的目标是 $x_0^2+u^2+2(x_0+u)^2$。它的无约束最小点满足 $2u+4(x_0+u)=0$，所以 $u=-2x_0/3=-1/2$，新状态为 $1/4$。该输入与终端状态满足约束，因此它也在约束问题中取最小。最优值为 $9/16+1/4+1/8=15/16$。下一步的移位候选只含终端动作 $u=-1/4$，把新状态送到零，候选代价为 $(1/4)^2+(-1/4)^2=1/8$，等于原最优值扣除已经支付的阶段代价 $13/16$ 后的余额。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解答 27.2。** 零输入将 $x$ 送到 $x/2$，从 $[-1,1]$ 出发仍落在同一区间。终端代价改变量为 $c(x/2)^2-cx^2=-3c x^2/4$，而阶段代价为 $x^2$。故要求 $-3c x^2/4\le-x^2$ 对所有 $x\in[-1,1]$ 成立，等价于 $c\ge4/3$。最小值为 $4/3$，此时终端下降恰好等于已发生代价。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解答 27.3。** 从 $x_0=1/2$ 出发，$x_1=1+u$。要到终端点 $0$ 需 $u=-1$，超出输入约束；去终端点 $1$ 则可用 $u=0$。所以首个可行计划唯一。实际到达 $x_1=1$ 后，下一状态只能在 $[3/2,5/2]$ 内，里面没有终端点。问题下步不可行。失效的是在终端点 $1$ 找不到允许输入使状态留在终端集合。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解答 27.4。** 由终端正不变性，从 $x(0)\in\mathcal X_f$ 重复执行 $N$ 次 $\kappa_f$ 可得到可行计划。把终端下降沿计划相加，计划总代价至多为 $V_f(x(0))\le c|x(0)|^2$，故最优值也至多为此。定理 27.1 给 $V_N(x(k))\le V_N(x(0))$。任何可行的 $N\ge1$ 步计划第一项都至少为 $a|x(k)|^2$，后续各项非负，故 $a|x(k)|^2\le V_N(x(k))$。联立并开平方即得所求界。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解答 27.5。** 唯一计划让下一状态变为 $x/2$，仍在允许状态与终端集合中，所以每一步都可行。实际状态为 $x_k=2^{-k}x_0$，总阶段代价为 $x_0^2\sum_{k\ge0}4^{-k}=4x_0^2/3$。一期最优值只有该步的 $x_0^2$，因为终端值为零，两者在非零初值时不相等。终端代价改变量为零，在非零终端状态不满足 $0\le-x^2$，因此不能使用定理的代价界。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解答 28.1。** 系数 $(-1/2)^j$ 在偶数项为正、奇数项为负。为得到最大值，偶数项取 $w_j=1/10$、奇数项取零，和为 $(1/10)/(1-1/4)=2/15$。为得到最小值，偶数项取零、奇数项取 $1/10$，和为 $-(1/20)/(1-1/4)=-1/15$。其他序列的和在两端之间；对达到两端的序列逐项取凸组合，给出中间任意值，仍是允许的扰动序列。故 $E_\infty=[-1/15,2/15]$。乘 $-1/2$ 后的区间是 $[-1/15,1/30]$，与 $[0,1/10]$ 相加得原区间，核实不变性等式。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解答 28.2。** 乘以负的反馈系数需交换两个区间端点，得到 $KE=[-1/5,1/10]$。标称状态 $z$ 要满足 $z-1/5\ge-2$ 与 $z+2/5\le3$，故 $\widetilde{\mathcal X}=[-9/5,13/5]$。标称输入 $v$ 要满足 $v-1/5\ge-1$ 与 $v+1/10\le2$，故 $\widetilde{\mathcal U}=[-4/5,19/10]$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解答 28.3。** $F=0$，所以误差下一步恰为 $w$，最小闭误差集为 $E=\mathcal W$。$KE=[-4/5,4/5]$。标称输入必须同时满足 $v-4/5\ge-1/2$ 和 $v+4/5\le1/2$，即 $v\ge3/10$ 和 $v\le-3/10$。两条条件不能同时成立，故收紧后的输入集为空。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解答 28.4。** 从零标称状态起步，两个输入都为零的计划可行且目标为零。因为阶段代价是状态平方与输入平方的和，任何包含非零输入的计划都会付正代价，所以首输入为零，中心继续留在零。误差满足 $e(k+1)=e(k)/2+1/10$，$e(0)=0$，解得 $e(k)=\frac15(1-2^{-k})$。实际状态等于误差，始终在 $E$ 中，并趋于 $1/5$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解答 28.5。** $F=1/2$，有 $FE\oplus\mathcal W=[-1,1]$。收紧状态集为 $[-1/4,1/4]$，收紧输入保持原样。零终端动作使 $z^+=z/2$，保持终端集，且 $V_f(z^+)-V_f(z)=-z^2=-\ell(z,0)$。从中心零出发，零输入给零代价并最优，故下一标称中心仍为零。加入扰动 $1/2$ 后实际状态为 $1/2$，误差在 $E$ 内。继续用中心零，下一问题仍可行；若改以实测的 $1/2$ 为中心，它已处在收紧状态集之外，下一问题在第一项约束上即不可行。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解答 29.1。** 因为 $Ae_1=e_2$，$V$ 对 $A$ 不变的条件失败。另一方面，$Ae_1$ 落在 $\operatorname{im}B$ 中，故 $AV\subseteq V+\operatorname{im}B$。对行反馈 $F=(f_1,f_2)$，有 $(A+BF)e_1=(1+f_1)e_2$。这向量属于 $V$ 当且仅当 $f_1=-1$。第二分量 $f_2$ 在 $V$ 上不起作用，可以任取。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解答 29.2。** 起始 $V_0=W=\operatorname{span}(e_1,e_2,e_3)$，且 $B$ 的像已在 $V_0$ 内。要使 $Ax\in V_0$，第三个系数须为零，因此 $V_1=\operatorname{span}(e_1,e_2)$。$V_1+\operatorname{im}B=V_1$，再要求 $Ax\in V_1$，则第二、第三系数均为零，所以 $V_2=\operatorname{span}(e_1)$。此时 $V_2+\operatorname{im}B=\operatorname{span}(e_1,e_2)$，故 $V_3=V_2=V_*$。取 $F=(-1,0,0,0)$，有 $(A+BF)e_1=e_2-e_2=0$，保持 $V_*$ 不变。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解答 29.3。** $V_0=W$。任一非零的 $a e_1$ 一步后到 $a e_2$，不属于 $W$，且没有输入可抵消它。因此 $V_1=0$，以后不变，$V_*=0$。若只检查时刻零，整个第一坐标轴都可行。若要求一直满足，只有原点可行。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解答 29.4。** 对 $x=(s,t,0)\in W$，$Ax=(t,0,s+t)$，而输入不改变第三坐标。因此 $V_1=\operatorname{span}\{(1,-1,0)^{\mathsf T}\}$。$V_1+\operatorname{im}B=W$，故下一轮还是 $V_1$，即 $V_*=V_1$。对基向量 $v=(1,-1,0)^{\mathsf T}$，用输入 $u=1$ 得 $Av+Bu=(-1,1,0)^{\mathsf T}=-v$。取 $F=(1,0,0)$，便满足 $Fv=1$，从而给出所需的线性延拓。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解答 29.5。** 若 $V,S$ 都受控不变，则 $A(V+S)=AV+AS\subseteq V+S+\operatorname{im}B$，因同一个输入像空间与自身相加仍是它自身。题给三维例中，$V+\operatorname{im}B$ 包含 $e_1,e_2,e_3$，因为已有 $e_2$ 并可加入 $e_2+e_3$。$S+\operatorname{im}B$ 同理等于全空间。所以两个子空间各自受控不变。交集是 $\operatorname{span}(e_1)$，而 $Ae_1=e_2$ 不属于 $\operatorname{span}(e_1,e_2+e_3)$。所以交集的受控不变条件失败。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解答 30.1。** 当 $E=e_1$，扰动像包含在 $V_*=\operatorname{span}(e_1)$ 中，用 $F=(-1,0,0)$ 可把闭环在 $V_*$ 上的作用变为零，从而解耦。当 $E=e_2$，时刻零的单位扰动给时刻一的差态 $e_2$，输出仍为零。但再过一步，$C(A+BF)e_2=CAe_2+CBFe_2=1$，因为 $CB=0$。最早在时刻二即可出现非零输出差，因此没有成功的状态反馈。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解答 30.2。** 由于 $E=e_1$，第零、第一、第二个传递向量分别是 $e_1,e_2,e_3$。乘 $C=e_3^{\mathsf T}$ 后得到 $CE=0,CAE=0,CA^2E=1$。从零状态起，在时刻零注入单位扰动，三个正时刻的输出依次为 $0,0,1$。所以只检查前两项会遗漏这次扰动传播。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解答 30.3。** 取 $F=(f_1,f_2)$，则

$$
A+BF=\begin{pmatrix}f_1&1+f_2\\0&1/2\end{pmatrix}.
$$

所以 $V=\operatorname{span}(e_1)$ 始终不变，且 $E$ 的像在 $V$ 内，故任意 $F$ 都解耦。第二坐标的方程为 $x_{k+1,2}=x_{k,2}/2$，输出 $y_k=2^{-k}x_{0,2}$。矩阵特征值为 $f_1$ 与 $1/2$，故内部 Schur 稳定恰要求 $|f_1|<1$，$f_2$ 可以任取。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解答 30.4。** $B(u_1,u_2)^{\mathsf T}=u_1e_1+u_2e_3$，所以 $U_V$ 由 $u_2=0$ 描述。原来的 $A$ 已保持 $V$，可取 $F_0=0$。在 $V$ 上用 $u_1=-2x_1$，使限制矩阵为零。以 $(x_2,x_3)$ 为商坐标，原商转移矩阵是 $\operatorname{diag}(1/2,3/2)$，商输入只有 $u_2$ 作用于第二个商坐标，所以选 $u_2=-(3/2)x_3$。组合给

$$
F=\begin{pmatrix}-2&0&0\\0&0&-3/2\end{pmatrix}.
$$

所得闭环矩阵为上三角，对角项是 $0,1/2,0$，故内部 Schur 稳定。又因 $V$ 仍不变、$E$ 的像在 $V$ 内且输出在 $V$ 上为零，故同时实现精确解耦。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解答 30.5。** 写 $F=(f_1,f_2)$。对单位扰动方向有 $C(A+BF)E=f_1$，故解耦迫使 $f_1=0$。于是在 $e_1$ 方向有 $(A+BF)e_1=3e_1$，留下特征值 $3$。若只要求内部稳定，闭环的迹与行列式分别是 $7/2+f_1+f_2$ 和 $3/2+f_1/2+3f_2$。取 $f_1=-18/5,f_2=1/10$ 使两者同为零，特征多项式为 $\lambda^2$，因此两特征值均为零，闭环 Schur 稳定。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解答 31.1。** 原情形的 $CE=\operatorname{diag}(1,2)$，它与 $E$ 的秩都为二。$HCE=E$ 要求 $H$ 的第一列为 $e_1+e_3$，第二列乘二后为 $2e_2+e_3$，所以取 $H=[\,e_1+e_3\ \ e_2+\tfrac12 e_3\,]$。换成 $E=e_3$ 后，$CE=0$，但 $E$ 的秩仍为一，两个秩不同，故不存在这样的 $H$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解答 31.2。** $T=\operatorname{diag}(0,1)$，故 $TA=\begin{pmatrix}0&0\\1&-1/3\end{pmatrix}$。减去 $KC$ 得 $F=\operatorname{diag}(-1/5,-1/3)$。$FH=(-1/5,0)^{\mathsf T}$，因此 $L=(0,1)^{\mathsf T}$，且 $TB=(0,-1)^{\mathsf T}$。由 $TE=0$ 和构造式，$\dot e=Fe$，所以 $e(t)=(2e^{-t/5},-3e^{-t/3})^{\mathsf T}$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解答 31.3。** $C=(1,0)$ 和 $CA=(0,1)$ 相互独立。由 $CE=1$ 得 $H=e_1$、$T=\operatorname{diag}(0,1)$，故 $TA=\operatorname{diag}(0,2)$。第二坐标方向不可见，且特征值为 $2$，所以 $(C,TA)$ 不可检测。取第一条轨迹恒为零、未知输入恒为零。第二条取 $x(0)=e_2$、$d(t)=-e^{2t}$，于是 $x_2=e^{2t}$，而 $\dot x_1=x_2+d=0$，所以 $x_1$ 始终为零。两条读数相同，差态长度是 $e^{2t}$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解答 31.4。** $CE=(1,0)^{\mathsf T}$，乘两个 $H$ 都等于 $e_1$。在 $H_1$ 下，$T=\operatorname{diag}(0,1,1)$，唯一需要进一步辨认的方向 $e_3$ 满足 $C T A e_3=(0,1)^{\mathsf T}$，所以 $(C,TA)$ 可观测。取 $K=[\,e_1\ \ (0,5,12)^{\mathsf T}\,]$，则 $F$ 在第一坐标上为 $-1$，其余两坐标的子矩阵为 $\begin{pmatrix}-5&1\\-12&2\end{pmatrix}$，迹为 $-3$、行列式为 $2$，特征值为 $-1,-2$，故 $F$ 为 Hurwitz。在 $H_2$ 下，$T=\operatorname{diag}(0,0,1)$，$TAe_3=2e_3$，所以不可见方向具有不稳定的特征值。这时不能用同一结构获得指数衰减的自治误差。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解答 31.5。** $CE=0$ 而 $E\ne0$，故秩条件不成立。从同一个零初态出发，取 $d=0$ 得零轨迹，取 $d=1$ 则得 $x(t)=(0,1-e^{-t})^{\mathsf T}$。两组读数恒为零，第二坐标的极限分别为零与一。仅从这些相同的读数无法同时判明两种状态极限。

</div>
