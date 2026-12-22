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
