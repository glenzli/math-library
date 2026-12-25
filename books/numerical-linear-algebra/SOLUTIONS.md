# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 设计矩阵的两列是 $(1,1,1)^\top$ 和 $(-1,0,1)^\top$。两列非零且互相正交，所以直接归一化即得薄 QR：
$$
Q=\begin{pmatrix}
1/\sqrt3 & -1/\sqrt2\\
1/\sqrt3 & 0\\
1/\sqrt3 & 1/\sqrt2
\end{pmatrix},\qquad
R=\begin{pmatrix}\sqrt3&0\\0&\sqrt2\end{pmatrix}.
$$
对 $b=(1,1,4)^\top$，有 $Q^\top b=(6/\sqrt3,3/\sqrt2)^\top$。由命题 1.4，解 $R(c,d)^\top=Q^\top b$ 得 $c=2$、$d=3/2$。因此直线为 $y=2+3t/2$，拟合值为 $(1/2,2,7/2)^\top$，残差为 $(1/2,-1,1/2)^\top$，最小平方和为 $3/2$。

记 $u=(1,-2,1)^\top$。它与两列的内积分别为 $1-2+1=0$ 和 $-1+1=0$，所以 $Q^\top(b+\eta u)=Q^\top b$。三角系统的解不变，直线也不变。新残差为 $(1/2+\eta)u$，而 $u\ne0$，故恰好在 $\eta=-1/2$ 时能精确拟合。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 由 $\alpha$ 的符号选择知 $|a_1-\alpha|=|a_1|+\|a\|_2>0$，所以 $v$ 的第一项非零。令 $S=vv^\top/(v^\top v)$。直接相乘得 $S^\top=S$、$S^2=S$，于是
$$
P^\top P=(I_k-2S)^2=I_k-4S+4S^2=I_k.
$$
又因为 $\alpha^2=\|a\|_2^2$，所以
$$
v^\top v=\|a\|_2^2-2\alpha a_1+\alpha^2
=2(\|a\|_2^2-\alpha a_1)=2v^\top a.
$$
因此 $Pa=a-2v(v^\top a)/(v^\top v)=a-v=\alpha e_1$。

对一个有 $m$ 行的矩阵，在第 $j$ 步取 $a$ 为第 $j$ 列从第 $j$ 行到第 $m$ 行的子向量。若 $a=0$ 就不用变换；否则按上式构造 $P$，对每列的这一段左乘 $P$，而前 $j-1$ 行不动。这把当前列的子向量变为 $(\alpha,0,\ldots,0)^\top$。对任何先前的第 $i$ 列（$i<j$），从第 $j$ 行起的分量都已是零，因为这些行全在第 $i$ 个对角元以下。$P$ 把零向量仍映成零向量，所以不会破坏此前的消元结果。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 直接计算得
$$
A_\rho^\top A_\rho=\begin{pmatrix}1&\rho\\\rho&1\end{pmatrix}.
$$
单位向量 $(1,1)^\top/\sqrt2$ 和 $(1,-1)^\top/\sqrt2$ 分别是特征值 $1+\rho$ 和 $1-\rho$ 的特征向量。若 $0\le\rho<1$，第二列在第二行的分量为正，与第一列线性无关，两特征值也都为正。按命题 1.7 的证明，$A_\rho$ 的极端伸缩量是这两个特征值的平方根，因而
$$
\kappa_2(A_\rho)=\sqrt{\frac{1+\rho}{1-\rho}},\qquad
\kappa_2(A_\rho^\top A_\rho)=\frac{1+\rho}{1-\rho}.
$$
在 $\rho=0$ 时，两列正交，两个条件数都为 $1$；当 $\rho$ 从下方趋向 $1$，虽然列长不变，两个条件数都趋于无穷大。

当 $\rho=1$ 时，两列同为 $(1,0,0)^\top$，秩为 $1$。对 $b=(b_1,b_2,b_3)^\top$，误差平方和为 $(b_1-x_1-x_2)^2+b_2^2+b_3^2$，故全体最小二乘解恰为 $\{x\in\mathbb R^2:x_1+x_2=b_1\}$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 按命题 1.4 取薄 QR 分解 $A=QR$，记 $\Delta x=x(b+\Delta b)-x(b)$。两个三角系统相减，得到 $R\Delta x=Q^\top\Delta b$。向量 $\Delta b-QQ^\top\Delta b$ 垂直于 $Q$ 的列空间，而 $\|QQ^\top\Delta b\|_2=\|Q^\top\Delta b\|_2$。将两部分的长度平方相加可知 $\|Q^\top\Delta b\|_2\le\|\Delta b\|_2$。再由定义 1.6 和命题 1.7 证明中的 $\sigma_{\min}(R)=\sigma_{\min}(A)$，有
$$
\sigma_{\min}(A)\|\Delta x\|_2
\le\|R\Delta x\|_2
=\|Q^\top\Delta b\|_2
\le\|\Delta b\|_2.
$$
取单位向量 $v$ 使 $\|Av\|_2=\sigma_{\min}(A)$，令 $\Delta b=Av$。由于 $A$ 满列秩，$\Delta b\ne0$；又因为 $Q^\top\Delta b=Rv$，所以 $\Delta x=v$。这时原不等式两边都等于 $1$。

若 $b=Ax(b)\ne0$，则 $\|b\|_2\le\sigma_{\max}(A)\|x(b)\|_2$。用绝对误差界除以 $\|x(b)\|_2$，再用这个不等式，就得到所求的相对误差界。

反过来，取 $A=(1,0)^\top$，$b=(\varepsilon,1)^\top$，$\Delta b=(\varepsilon,0)^\top$，其中 $\varepsilon>0$。由命题 1.2，$x(b)=\varepsilon$，而 $x(b+\Delta b)=2\varepsilon$。此时 $\kappa_2(A)=1$，相对系数变化为 $1$，但所要求的右端上界只有 $\varepsilon/\sqrt{1+\varepsilon^2}<1$。当 $\varepsilon$ 趋于零时，观测的相对变化趋于零，系数的相对变化却仍为 $1$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 按例题 1.9 的薄 QR 分解，三角系统的右端为 $(1,s\delta)^\top$，故精确解为 $x_s=(1-s,s)^\top$。正规方程的精确右端为
$$
g_s=A_\delta^\top b_s=\begin{pmatrix}1\\1+s\,2^{-54}\end{pmatrix}.
$$
在形成右端时，出现的乘积 $s\,2^{-54}$ 都可精确表示。按例题 1.9，$1$ 上方的间距为 $2^{-52}=4\cdot 2^{-54}$，所以 $s=0,1$ 时第二项舍入为 $1$。$s=2$ 时正好在中点；$1$ 的有效数字末位为零，而 $1+2^{-52}$ 的末位为一，因此仍取 $1$。$s=3$ 时更接近上方的可表示数，取 $1+2^{-52}$。于是
$$
\widehat g_s=
\begin{cases}
(1,1)^\top,&s=0,1,2,\\
(1,1+2^{-52})^\top,&s=3.
\end{cases}
$$

四种情况下，舍入后的矩阵都是例题 1.9 中两行全为 $(1,1)$ 的矩阵。$s=0,1,2$ 时，方程组只有一条独立约束 $x_1+x_2=1$，有无穷多解。$s=3$ 时，同一个 $x_1+x_2$ 被要求等于两个不同的数，因而无解。只接收舍入后系统的程序不能在四种情况下都恢复精确解：例如 $s=0$ 与 $s=2$ 给它的输入完全相同，但所需的精确解分别是 $(1,0)^\top$ 与 $(-1,2)^\top$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** $r=5$，而 $x_1=-3<0$，故式（2.1）取 $s=-1$、$\alpha=5$、$v=(-8,0,4)^T$。由 $v^Tv=80$ 和定义 2.2，
$$
H(v)=I_3-\frac1{40}vv^T
=\frac15\begin{pmatrix}-3&0&4\\0&5&0\\4&0&3\end{pmatrix}.
$$
直接计算得
$$
H(v)x=\frac15(9+16,0,-12+12)^T=(5,0,0)^T.
$$
取 $e_2=(0,1,0)^T$，则 $v^Te_2=0$，因此 $H(v)e_2=e_2$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 由式（2.1），$|v_1|=r+|x_1|>0$，故 $w$ 有定义。把 $v=v_1w$ 代入定义 2.2，分子与分母的因子 $v_1^2$ 约去，得到 $H(v)=I_d-\tau ww^T$。

$w_1=1$，并且 $v$ 的第 $2$ 到第 $d$ 个坐标与 $x$ 相同，因此
$$
\|w_{2:d}\|_2
=\frac{\sqrt{r^2-x_1^2}}{r+|x_1|}\le 1.
$$
这里分子不超过 $r$，分母, 不小于 $r$；等号恰在 $x_1=0$ 时成立。若 $d=1$，尾部为空，范数取零。于是
$$
\tau=\frac{2}{1+\|w_{2:d}\|_2^2}\in[1,2].
$$
$\tau=1$ 当且仅当 $x_1=0$；$\tau=2$ 当且仅当 $x$ 的尾部全为零。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** $p=\min(2,3)=2$。第一步取到 $(0,0)^T$，所以 $P_1=I_2$，矩阵不变。第二步只取第二列的最后一个坐标 $2$。式（2.1）给出 $\alpha_2=-2$，一维反射是乘 $-1$，故 $P_2=\operatorname{diag}(1,-1)$。定理 2.5 给出
$$
Q=P_1P_2=\begin{pmatrix}1&0\\0&-1\end{pmatrix},
\qquad
R=P_2A=\begin{pmatrix}0&1&1\\0&-2&0\end{pmatrix}.
$$
尽管 $R_{11}=0$，$R$ 的第二、第三列组成的方阵的行列式为 $2$，所以这两列线性无关。由定理 2.5 的秩等式，$\operatorname{rank}A=\operatorname{rank}R=2$，即 $A$ 满行秩。命题 2.7 的对角判据要求 $m\ge n$，不能用来判断这里的满行秩。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 第一步的活动向量为 $(3,4,0)^T$，和例 2.6 相同。用法向 $(8,4,0)^T$ 得
$$
P_1=\frac15\begin{pmatrix}-3&-4&0\\-4&3&0\\0&0&5\end{pmatrix}.
$$
它把第一列变成 $(-5,0,0)^T$。第二列是第一列的两倍，因此变成 $(-10,0,0)^T$。第二步的活动向量全为零，故 $P_2=I_3$。于是
$$
Q=P_1,\qquad
R=\begin{pmatrix}-5&-10\\0&0\\0&0\end{pmatrix},
\qquad Q^Tb=(-3,1,2)^T.
$$
由命题 2.9，
$$
\|Az-b\|_2^2=(-5z_1-10z_2+3)^2+1^2+2^2.
$$
平方项可取到零，所以最小残差范数是 $\sqrt5$，全部最小二乘解为
$$
z=(3/5-2t,t)^T,\qquad t\in\mathbb R.
$$
变换后的方程 $Tz=c$ 是 $-5z_1-10z_2=-3$ 与 $0=1$，因而无解。这里 $c$ 的第二个坐标在 $T$ 的列空间之外，不能通过选择 $z$ 消去。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 因为 $A=QR$、$Q$ 正交且 $R$ 在前 $n$ 行以下全为零，所以对每个 $z\in\mathbb R^n$，
$$
\|Az\|_2=\|Rz\|_2=\|Tz\|_2.
$$
$A$ 满列秩，命题 2.7 保证 $T$ 可逆。两个矩阵在单位球面上的伸长率逐点相等；由连续性和单位球面的紧性，最大值与最小值都能取到，且最小值为正。取两者之比即得 $\kappa_2(A)=\kappa_2(T)$。

对每个 $i$，单位向量 $e_i$ 满足 $\|Te_i\|_2\ge |T_{ii}|$，所以最大伸长率不小于最大的 $|T_{ii}|$。另一方面，解 $Ty=e_i$。从最后一行向上回代，第 $i$ 行以下的未知量全为零，第 $i$ 行给出 $y_i=1/T_{ii}$。于是对单位向量 $y/\|y\|_2$，
$$
\left\|T\frac{y}{\|y\|_2}\right\|_2
=\frac{1}{\|y\|_2}\le |T_{ii}|.
$$
这对每个 $i$ 都成立，所以最小伸长率不大于最小的 $|T_{ii}|$。将两个估计相除，便得所求下界。

最后，取 $T_t=\begin{pmatrix}1&t\\0&1\end{pmatrix}$，其中 $t\ge 0$。它对单位向量 $(0,1)^T$ 的伸长率为 $\sqrt{1+t^2}$，对单位向量 $(-t,1)^T/\sqrt{1+t^2}$ 的伸长率为 $1/\sqrt{1+t^2}$。因此 $\kappa_2(T_t)\ge 1+t^2$，可以任意大，而对角元之比始终为 $1$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 第一列是 $(0,3,4)^T$，首分量为零，按命题 3.2 取目标 $(-5,0,0)^T$。令 $v=(5,3,4)^T$，则 $H_1=I_3-vv^T/25$，且
$$
H_1[A\mid b]=
\left[\begin{array}{rr|r}
-5&1&0\\
0&0&-3\\
0&5&-4
\end{array}\right].
$$
第二列的活动尾段为 $(0,5)^T$，反射目标为 $(-5,0)^T$。所需的反射块是 $\begin{bmatrix}0&-1\\-1&0\end{bmatrix}$，因此
$$
H_2H_1[A\mid b]=
\left[\begin{array}{rr|r}
-5&1&0\\
0&-5&4\\
0&0&3
\end{array}\right].
$$
前两行取反，得 $R=\begin{bmatrix}5&-1\\0&5\end{bmatrix}$，$c=(0,-4)^T$，$d=(3)$。从 $Q=H_1H_2\operatorname{diag}(-1,-1,1)$ 取前两列，得
$$
Q_1=\begin{bmatrix}
0&-4/5\\
3/5&-12/25\\
4/5&9/25
\end{bmatrix}.
$$
按命题 3.4 回代，$x_2=-4/5$，$x_1=x_2/5=-4/25$。将 $\binom{0}{d}=(0,0,3)^T$ 变回原坐标，先过 $H_2$ 得 $(0,-3,0)^T$，再过 $H_1$ 得残差
$$
r_*=(45,-48,36)^T/25.
$$
它的范数等于尾坐标的绝对值，即 $3$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 全部完整分解由
$$
\widetilde Q=[\,Q_1D\ \ Q_2W\,],\qquad
\widetilde R=DR
$$
给出，其中 $D$ 是任意对角元为 $\pm1$ 的 $n$ 阶对角矩阵，$W$ 是任意 $m-n$ 阶正交矩阵。当 $m=n$ 时省去 $Q_2W$。

先验证这组公式确实给出分解：两组列各自正交归一，且相互垂直，所以 $\widetilde Q$ 正交；又因 $D^2=I_n$，有 $(Q_1D)(DR)=A$，而 $DR$ 仍是上三角矩阵。

反过来，任取一个完整分解，写 $\widetilde Q=[\,\widetilde Q_1\ \widetilde Q_2\,]$。由 $A$ 满列秩知 $\widetilde R$ 可逆，其对角元均非零。以这些对角元的符号组成 $D$，则 $(\widetilde Q_1D,D\widetilde R)$ 是规范薄分解。由命题 3.2 的唯一性，$\widetilde Q_1D=Q_1$，$D\widetilde R=R$，从而 $\widetilde Q_1=Q_1D$，$\widetilde R=DR$。其余列都在 $Q_1$ 的列空间的正交补中，而 $Q_2$ 的列是该空间的一组正交归一基。因此令 $W=Q_2^T\widetilde Q_2$，便有 $\widetilde Q_2=Q_2W$。由 $\widetilde Q_2^T\widetilde Q_2=I_{m-n}$ 得 $W^TW=I_{m-n}$。这证明没有遗漏。

当 $m=n$ 时，只有 $D$ 可选。每个不同的 $D$ 都给出不同的 $\widetilde R$，因为 $R$ 可逆。因此共有 $2^n$ 个分解。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** $A$ 的秩为一，列空间由 $a$ 张成。按命题 3.6，拟合向量是 $b$ 在这个空间上的投影。取单位列 $U=a/3$，得
$$
UU^Tb=\frac{a^Tb}{a^Ta}a=\frac23a.
$$
任意 $x$ 都满足 $Ax=(x_2-2x_3)a$，故全部最小二乘解为
$$
x=(s,\,2/3+2t,\,t)^T,\qquad s,t\in\mathbb R.
$$
公共残差是 $b-\frac23a=(10,4,-1)^T/3$，范数为 $\sqrt{13}$。

令 $w=(0,1,-2)^T$。解的约束是 $w^Tx=2/3$。向量 $x_0=\frac{2}{15}w$ 满足该约束，因为 $w^Tw=5$。对任一其他解 $x$，有 $w^T(x-x_0)=0$，从而 $x-x_0$ 与 $x_0$ 垂直。因此
$$
\|x\|_2^2=\|x_0\|_2^2+\|x-x_0\|_2^2,
$$
等号 $\|x\|_2=\|x_0\|_2$ 只在 $x=x_0$ 时成立。唯一的范数最小解是 $(0,2/15,-4/15)^T$。把 $x_1,x_3$ 都设为零会得到 $(0,2/3,0)^T$，不是这个解。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 写规范薄分解 $A=Q_1R$，令 $P=Q_1Q_1^T$。由命题 3.4，拟合向量的改变量为 $Ph$，残差向量的改变量为 $(I_m-P)h$，且二者分别在列空间和它的正交补中。因此
$$
\|h\|_2^2=\|Ph\|_2^2+\|(I_m-P)h\|_2^2.
$$
两项各自的范数都不超过 $\|h\|_2$。拟合向量的改变量取等号，当且仅当 $(I_m-P)h=0$，即 $h$ 在列空间中；残差的改变量取等号，当且仅当 $Ph=0$，即 $h$ 与列空间垂直。这些条件也包括 $h=0$。

参数改变量由 $R\Delta x_*=Q_1^Th$ 确定，且 $A\Delta x_*=Ph$。按定义 1.6，
$$
\sigma_{\min}(A)\|\Delta x_*\|_2
\le \|A\Delta x_*\|_2
=\|Ph\|_2
\le\|h\|_2.
$$
取一个使 $\|Az\|_2=\sigma_{\min}(A)$ 的单位向量 $z$，并令 $h=Az$。由于 $A$ 满列秩，$h\ne0$。又因 $h$ 在列空间中，有 $A\Delta x_*=Ph=h=Az$，从而 $\Delta x_*=z$。此时上界恰好等于 $1$，正是 $\|\Delta x_*\|_2$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 原来的解是 $x=(1,0)^T$，因为 $Ax=b$ 且 $A$ 满列秩。直接计算得
$$
B=\operatorname{diag}(25,25\varepsilon^2),\qquad g=(25,0)^T.
$$
所以 $\|x\|_2=1$、$\|b\|_2=5$、$\|g\|_2=25$。从 $B$ 的两个特征值及命题 1.7 的证明可知 $\sigma_{\min}(A)=5\varepsilon$。

1. 由练习 3.4 的界，$\|\Delta x\|_2\le 5\delta/(5\varepsilon)=\delta/\varepsilon$。取 $h=(0,0,5\delta)^T$，则 $A^Th=(0,25\varepsilon\delta)^T$。两次正规方程相减给出 $B\Delta x=A^Th$，所以 $\Delta x=(0,\delta/\varepsilon)^T$。最大的相对解变化为 $\delta/\varepsilon$。
2. 此时 $B\Delta x=k$，所以 $\|\Delta x\|_2\le\|B^{-1}\|_2\|k\|_2=\delta/\varepsilon^2$。这里 $\|B^{-1}\|_2=1/(25\varepsilon^2)$，因为这是 $B^{-1}$ 对角元中的较大者。取 $k=(0,25\delta)^T$，就有 $\Delta x=(0,\delta/\varepsilon^2)^T$，达到这个最大值。

要从原始右端产生第 2 问的 $k$，必须有 $3h'_1+4h'_2=0$ 和 $5\varepsilon h'_3=25\delta$。第三个分量已被固定为 $5\delta/\varepsilon$，前两个分量取零时范数最小，因此最小相对扰动为 $\delta/\varepsilon$，而不是 $\delta$。所以，直接给正规方程右端一个相对大小为 $\delta$ 的扰动，与给原始右端一个同样相对大小的扰动，并不是同一件事。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1。** 定义 4.1 中的矩阵正交，因而 $\lambda^2=u^2+v^2$。由 $\lambda\ge0$ 得 $\lambda=r$。当 $r>0$ 时，左乘旋转的转置得到

$$
\begin{bmatrix}u\\v\end{bmatrix}
=G(c,s)^{\mathsf T}\begin{bmatrix}r\\0\end{bmatrix}
=\begin{bmatrix}cr\\sr\end{bmatrix}.
$$

所以只能取 $c=u/r$、$s=v/r$，而命题 4.2 已证明这组取值可行。当 $r=0$ 时，任意满足 $c^2+s^2=1$ 的旋转都把零向量变成零向量，恒等变换只是其中一个选择。

数值上，$t=4\cdot10^{200}$，缩放后的两个分量为 $-3/4,1$，所以 $\eta=5/4$。因此 $c=-3/5$、$s=4/5$、$r=5\cdot10^{200}$，且

$$
G(c,s)\begin{bmatrix}4\\3\end{bmatrix}
=\begin{bmatrix}(-12+12)/5\\(-16-9)/5\end{bmatrix}
=\begin{bmatrix}0\\-5\end{bmatrix}.
$$

$r$ 的量级未超出表示范围，但直接平方会得到 $9\cdot10^{400}$ 和 $16\cdot10^{400}$，两项在求和之前就已经上溢。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2。** 初始的第 $2,3$ 行分别为 $(0,1\mid1)$ 和 $(1,1\mid6)$。若先消末行第二列，则 $c=s=1/\sqrt2$，两行变为

$$
(1/\sqrt2,\sqrt2\mid7/\sqrt2),
\qquad
(1/\sqrt2,0\mid5/\sqrt2).
$$

第 $2$ 行第一列本应为零，现在却成了 $1/\sqrt2$。再用第 $1,3$ 行消末行第一列时，$u=2$、$v=1/\sqrt2$，故 $r=3/\sqrt2$、$s=1/3$。第 $1$ 行第二列仍为 $2$，所以末行第二列又变为 $-2/3$。这一步也没有改回第 $2$ 行第一列。

按正确次序，第一步取 $c=2/\sqrt5$、$s=1/\sqrt5$。第 $1$ 行的新系数是 $(\sqrt5,\sqrt5)$，右端为 $(4+6)/\sqrt5=2\sqrt5$；末行变成 $(0,0\mid2\sqrt5)$。第二步面对的分量是 $(1,0)$，故取恒等变换。于是

$$
R_+=\begin{bmatrix}\sqrt5&\sqrt5\\0&1\end{bmatrix},
\qquad
z_+=\begin{bmatrix}2\sqrt5\\1\end{bmatrix},
\qquad
\delta=2\sqrt5.
$$

回代得 $x_2=1$、$x_1=1$。由于 $w$ 为空，且 $R_+$ 可逆，由（4.2）得最小残差范数为 $2\sqrt5$。直接代回原数据，残差向量是 $(-2,0,4)^{\mathsf T}$，也得到同一范数。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3。** 由秩与零度之和等于列数，$\ker A$ 是一维的，其中每个向量都可写成 $tv$，$t\in\mathbb R$。追加后留在零空间的向量恰好还满足 $t a^{\mathsf T}v=0$。若 $a^{\mathsf T}v\ne0$，只能取 $t=0$，所以新矩阵满列秩；若 $a^{\mathsf T}v=0$，则非零的 $v$ 仍在零空间中。若旧秩至多为 $n-2$，旧零空间至少二维，而线性映射 $x\mapsto a^{\mathsf T}x$ 在该空间上的秩至多为一。它在旧零空间中的核至少还有一维，故一行不足以补足秩。

给定的数值问题中，旧零空间由 $(1,0)^{\mathsf T}$ 张成，新行在它上的取值为 $1$，所以更新后应当满列秩。第一步的两个分量为 $(0,1)$，取 $c=0,s=1$。第 $1$ 行得到 $(1,3\mid4)$，原第 $1$ 行取反后成为末行 $(0,-2\mid-2)$。第二步的两个分量为 $(0,-2)$，取 $c=0,s=-1$。第 $2$ 行得到 $(0,2\mid2)$，末行变成 $(0,0\mid1)$。因此

$$
R_+=\begin{bmatrix}1&3\\0&2\end{bmatrix},\qquad
z_+=\begin{bmatrix}4\\2\end{bmatrix},\qquad
\delta=1.
$$

回代得 $x_2=1$、$x_1=1$。旧零行块为空，最小残差范数由（4.2）得 $1$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4。** 旧矩阵满列秩，所以 $R$ 可逆，$Rx_0=z$。变量 $y=R(x-x_0)$ 可以遍历 $\mathbb R^n$。旧残差平方由旧的正交变换写成 $\|w\|_2^2+\|y\|_2^2$，新观测的误差则是

$$
\beta-a^{\mathsf T}x=e-v^{\mathsf T}y,
$$

因为 $a^{\mathsf T}(x-x_0)=v^{\mathsf T}R(x-x_0)$。故只需最小化 $f(y)=\|y\|_2^2+(e-v^{\mathsf T}y)^2$。

取 $y_* = ev/(1+\|v\|_2^2)$。它满足 $y_*=(e-v^{\mathsf T}y_*)v$。对任意 $d\in\mathbb R^n$，展开 $f(y_*+d)$ 时，交叉项 $2y_*^{\mathsf T}d-2(e-v^{\mathsf T}y_*)v^{\mathsf T}d$ 相消，因而

$$
f(y_*+d)=f(y_*)+\|d\|_2^2+(v^{\mathsf T}d)^2 .
$$

等号达到最小值只能在 $d=0$，所以新解是 $x_+=x_0+R^{-1}y_*$。又因 $e-v^{\mathsf T}y_*=e/(1+\|v\|_2^2)$，代入得 $f(y_*)=e^2/(1+\|v\|_2^2)$。旧的最小残差平方为 $\|w\|_2^2$，故 $f(y_*)$ 正是所求的差。

最小残差范数不增加当且仅当 $e=0$。若 $e\ne0$，新解改变当且仅当 $v\ne0$，也就是 $a\ne0$。特别地，系数行全为零而读数非零时，这条观测增加了无法拟合的误差，却不改变解。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 追加 $(1,0)$ 时，第一步把第一列的 $(1,1)$ 变成 $(\sqrt2,0)$，被混合的两行在第二列都为零；第二步不作改变，所以 $R_+=\operatorname{diag}(\sqrt2,\varepsilon)$，条件数为 $\sqrt2/\varepsilon$。追加 $(0,1)$ 时，第一步不作改变，第二步把第二列的 $(\varepsilon,1)$ 变成 $(\sqrt{1+\varepsilon^2},0)$，所以 $R_+=\operatorname{diag}(1,\sqrt{1+\varepsilon^2})$，条件数为 $\sqrt{1+\varepsilon^2}$。

对任意单位行 $a^{\mathsf T}=(a_1,a_2)$，命题 4.3 的正交变换给出
$$
R_+^{\mathsf T}R_+=\operatorname{diag}(1,\varepsilon^2)+aa^{\mathsf T}.
$$
这正定矩阵的迹恒为 $2+\varepsilon^2$。展开行列式并用 $a_1^2+a_2^2=1$，得到
$$
\det(R_+^{\mathsf T}R_+)=\varepsilon^2+\varepsilon^2a_1^2+a_2^2
=1+\varepsilon^2-(1-\varepsilon^2)a_1^2.
$$
记两个正特征值为 $\lambda_{\max}\ge\lambda_{\min}$。迹固定时，行列式越大，根之间的差 $\sqrt{\operatorname{tr}^2-4\det}$ 越小，故 $\lambda_{\max}/\lambda_{\min}$ 越小。由第一章定义 1.6，$\kappa_2(R_+)^2$ 正是这个比值。因此最佳方向恰为 $a_1=0$，其条件数如上。旋转本身不改变追加后矩阵的奇异值；差别来自新增一行是否提供了原来第二个坐标方向上欠缺的信息，而不是消元顺序或舍入。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解**

正确的行缩放为 $D=\operatorname{diag}(1,2)$，得到 $B=(2,2)^{\mathsf T}$、$d=(1,4)^{\mathsf T}$。所求是
$$
\min_{x\in\mathbb R}\bigl[(2x-1)^2+(2x-4)^2\bigr].
$$
$B$ 的一列非零，所以由命题 5.3（对缩放后的问题取单位权重），最小解唯一，并满足 $B^{\mathsf T}(d-Bx)=0$。解得
$$
x=\frac{2\cdot1+2\cdot4}{2^2+2^2}=\frac54.
$$
原始残差为 $r=(-3/2,3/4)^{\mathsf T}$，所以 $A^{\mathsf T}Wr=2(-3/2)+4(3/4)=0$，验证了带权正交性。

若直接乘以 $W$，则系数列变成 $(2,4)^{\mathsf T}$，右端变成 $(1,8)^{\mathsf T}$。实际最小化的是 $(2x-1)^2+16(x-2)^2$，相当于把第二行的权重误设为 $16$。同样由普通正交条件，唯一最小解为
$$
\frac{2\cdot1+4\cdot8}{2^2+4^2}=\frac{17}{10},
$$
与原题的解不同。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解**

拟合向量为 $(p,q,p+q)^{\mathsf T}$。每一对 $(p,q)$ 都能通过取 $x_3=0$ 实现，所以直接最小化
$$
2(p-1)^2+2(q-2)^2+(p+q-7)^2.
$$
关于 $p,q$ 的系数矩阵前两行组成单位矩阵，因而满列秩，且三个权重均为正。由命题 5.3，最小点由两条正规方程唯一确定：
$$
2(p-1)+(p+q-7)=0,\qquad
2(q-2)+(p+q-7)=0.
$$
相减得 $q=p+1$，代入得 $p=2,q=3$。因此拟合向量为 $(2,3,5)^{\mathsf T}$，全体最小解可写为
$$
x=(2-t,3-t,t)^{\mathsf T},\qquad t\in\mathbb R.
$$
求长度最小等价于求长度平方最小，而
$$
\|x\|_2^2=(2-t)^2+(3-t)^2+t^2
=3(t-5/3)^2+14/3.
$$
所以只有在 $t=5/3$ 时长度最小，对应的解为 $(1/3,4/3,5/3)^{\mathsf T}$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解**

换单位后，残差值 $t$ 变成 $c_i t$。要求 $w_i'c_i^2t^2=w_it^2$ 对每个实数 $t$ 成立，取 $t=1$ 就得到唯一可能的选择 $w_i'=w_i/c_i^2$；代回可知它也充分。因为 $c_i>0$，有 $\sqrt{w_i'}c_i=\sqrt{w_i}$。按命题 5.2 同时缩放系数和右端时，换单位前后的每一行缩放结果完全相同。因此两次得到同一个普通最小二乘问题。

小问题中，设常数为 $x$，原来两行是 $x\approx 1$ 和 $x\approx3$。第二行变成 $2x\approx6$ 后，若仍用权重 $1,1$，目标变为
$$
(x-1)^2+4(x-3)^2.
$$
令导数为零得 $(x-1)+4(x-3)=0$；二次项系数为正，所以最小点为 $x=13/5$。若把第二行权重改为 $1/4$，目标恢复为 $(x-1)^2+(x-3)^2$，唯一最小点为 $x=2$，和换单位前相同。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解**

$A$ 的前两行线性无关，因此 $A$ 满列秩。由命题 5.2，$p,q>0$ 时 $B$ 也满列秩。记 $s=p+q$，直接计算得
$$
B^{\mathsf T}B=\begin{pmatrix}s+1&p-q\\p-q&s\end{pmatrix}.
$$
沿第一条坐标轴，单位向量的伸长平方为 $s+1$；沿第二条坐标轴为 $s$。因此 $\sigma_{\max}(B)^2\ge s+1$，$\sigma_{\min}(B)^2\le s$，从而
$$
\kappa_2(B)^2\ge \frac{s+1}{s}>1.
$$
固定 $s$ 时，取 $p=q=s/2$，对任意单位向量 $z$ 有 $\|Bz\|_2^2=(s+1)z_1^2+sz_2^2$，两条坐标轴分别取到最大值和最小值，所以上述下界恰好达到。

若 $p\ne q$，取单位向量 $z(\theta)=(\cos\theta,\sin\theta)^{\mathsf T}$。$\|Bz(\theta)\|_2^2$ 在 $\theta=0$ 处的导数为 $2(p-q)\ne0$，因此在零点的一侧能取得比 $s+1$ 更大的值。此时 $\sigma_{\max}(B)^2>s+1$，条件数严格大于下界。故固定 $s$ 时唯一的最优分配是 $p=q=s/2$，最小条件数为 $\sqrt{(s+1)/s}$。令 $p=q$ 一起增大，这个条件数趋于 $1$，但任意有限的正权分配都不能取到 $1$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解**

记 $r_i(x)=b_i-a_i^{\mathsf T}x$，令 $e(x)=r_j(x)^2$，$F(x)=\sum_{i\ne j}w_i r_i(x)^2$。两组权重下的目标分别是 $F+\lambda_1e$ 和 $F+\lambda_2e$，由命题 5.3，两者都能取得最小值。记 $F_k=F(x^{(k)})$、$e_k=e(x^{(k)})$。把另一个最小解作为候选点，分别比较两个目标，得到
$$
F_1+\lambda_1 e_1\le F_2+\lambda_1 e_2,\qquad
F_2+\lambda_2 e_2\le F_1+\lambda_2 e_1.
$$
整理为
$$
\lambda_1(e_1-e_2)\le F_2-F_1\le\lambda_2(e_1-e_2).
$$
因为 $\lambda_2>\lambda_1$，这要求 $e_1-e_2\ge0$。再由 $\lambda_1>0$ 得 $F_2-F_1\ge0$，即所需的两个不等式。

若两者同时取等号，$x^{(1)}$ 在权重 $\lambda_2$ 下的目标值也等于最小值，因此它同时满足两组权重下的正规方程。由命题 5.3，每组方程都要求 $\sum_i w_i a_i r_i(x^{(1)})=0$，其中第 $j$ 个权重分别取 $\lambda_1$ 和 $\lambda_2$。两式相减得
$$
(\lambda_2-\lambda_1)a_j r_j(x^{(1)})=0.
$$
故等号的必要条件是 $a_j r_j(x^{(1)})=0$，即这一行的系数向量为零，或它在原最小解处的残差为零。

反过来，若 $a_j r_j(x^{(1)})=0$，增加这一行的权重不改变 $x^{(1)}$ 处的正规方程，所以 $x^{(1)}$ 也是新目标的最小解。由命题 5.3，新目标的所有最小解给出同一个拟合向量，即 $Ax^{(1)}=Ax^{(2)}$。残差逐行相同，两个不等式都取等号。

</div>

## 第六章

[返回第六章正文](06_conjugate_gradients_and_krylov_spaces.md)

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 对坐标 $(u,v)$，二次型是
$$
4u^2+2uv+3v^2=4(u+v/4)^2+\tfrac{11}{4}v^2,
$$
它在 $(u,v)\ne(0,0)$ 时严格为正，且 $A$ 对称。因此可以用算法 6.4。先得 $r_0=p_0=(0,-2)^{\mathsf T}$、$Ap_0=(-2,-6)^{\mathsf T}$，故
$$
\alpha_0=\frac4{12}=\frac13,\qquad
x_1=(0,1/3)^{\mathsf T},\qquad r_1=(2/3,0)^{\mathsf T}.
$$
这时残差非零，有 $\beta_0=(4/9)/4=1/9$，从而
$$
p_1=(2/3,-2/9)^{\mathsf T},\qquad Ap_1=(22/9,0)^{\mathsf T}.
$$
所以 $p_0^{\mathsf T}Ap_1=0$，但 $p_0^{\mathsf T}p_1=4/9\ne0$。由 (6.4)，
$$
\alpha_1=\frac{4/9}{44/27}=\frac3{11},\qquad
x_2=x_1+\alpha_1p_1=(2/11,3/11)^{\mathsf T}.
$$
原方程给出 $Ax_2=(1,1)^{\mathsf T}=b$，故 $r_2=0$，到此停止。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 真解为 $x_*=(1,1,2,1)^{\mathsf T}$，故 $e_0=(0,1,2,1)^{\mathsf T}$。参与计算的不同特征值正好是 $L,L^2$，其中 $L$ 虽重复出现，却只算一次。由推论 6.9，恰在两步后停机。对应的次数二多项式可取
$$
q(\lambda)=(1-\lambda/L)(1-\lambda/L^2).
$$
它满足 $q(0)=1$，在所有含有初始误差的谱分量上为零；次数一不可能同时拥有两个不同零点。只在活动区间 $[L,L^2]$ 作 (6.10) 的估计，取 $\kappa=L^2/L=L$ 即可；若不利用初值信息，则 $[1,L^2]$ 给出 $\kappa=L^2$。改用 $(1,1,2,0)^{\mathsf T}$，误差只在第四坐标非零，活动特征值只剩 $L^2$，故恰一步。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 真解 $x_*=(0,1)^{\mathsf T}$，且 $\|x_*\|_A=1$。取 $\hat x=(\epsilon^{-1/2},1)^{\mathsf T}$，就有
$$
r=b-A\hat x=(-\sqrt\epsilon,0)^{\mathsf T},\qquad
e=x_*-\hat x=(-\epsilon^{-1/2},0)^{\mathsf T}.
$$
因此相对欧氏残差是 $\sqrt\epsilon\to0$，但 $\|e\|_A=1$，而 $\|e\|_2=\epsilon^{-1/2}\to\infty$。

一般地，由 (6.7)，只要 $\|r\|_2\le\tau\sqrt m$，就能保证 $\|e\|_A\le\tau$。这个阈值在只使用最小特征值 $m$ 时是尖锐的：设 $u$ 是属于 $m$ 的欧氏单位特征向量。对任意 $s>0$，点 $x=x_*-(s/m)u$ 有 $r=su$，因此 $\|r\|_2=s$、$\|e\|_A=s/\sqrt m$。如果把阈值增到 $\delta>\tau\sqrt m$，取 $\tau\sqrt m<s<\delta$，则残差通过新阈值，误差却超过 $\tau$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 固定 $j$，记 $\vartheta=j\pi/(n+1)$。把 $u_i=\sin(i\vartheta)$ 补到 $i=0,n+1$，这两端都是零。因此包括首尾行在内，
$$
(A_nu)_i=2\sin(i\vartheta)-\sin((i-1)\vartheta)-\sin((i+1)\vartheta)
=(2-2\cos\vartheta)\sin(i\vartheta).
$$
由于 $0<\vartheta<\pi$，$u_1\ne0$，对应特征值 $\lambda_j=2-2\cos(j\pi/(n+1))$ 为正。它们随 $j$ 严格增大。实对称矩阵中属于不同特征值的向量相互正交（对 $u_i^{\mathsf T}A_nu_j$ 从两边用特征关系），故这 $n$ 个非零向量可以归一化为一组正交基。任意非零向量在此基下的二次型是正特征值与坐标平方的加权和，所以 $A_n$ 正定。

令 $\theta=\pi/(2(n+1))$，最小特征值为 $4\sin^2\theta$、最大特征值为 $4\cos^2\theta$，故 $\kappa_2(A_n)=\cot^2\theta$。此处 $0<\theta<\pi/4$。令 $t=\tan\theta\in(0,1)$，则 (6.10) 中的 $\rho=(1-t)/(1+t)$。函数 $\log((1-t)/(1+t))+2t$ 在 $t=0$ 为零，导数 $-2/(1-t^2)+2\le0$，故 $\rho\le e^{-2t}$。又因 $\tan\theta-\theta$ 从零起不减，$t\ge\theta$。由 (6.10)，
$$
\|e_k\|_{A_n}\le 2\rho^k\|e_0\|_{A_n}
\le 2e^{-2k\theta}\|e_0\|_{A_n}
=2e^{-\pi k/(n+1)}\|e_0\|_{A_n}.
$$
例如在目标相对能量误差为 $\delta\in(0,1)$ 时，$k\ge (n+1)\log(2/\delta)/\pi$ 是这个公式给出的充分步数条件，并非实际需要的步数下界；精确算法也可能已经先行停机。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 记 $C^{-\mathsf T}=(C^{\mathsf T})^{-1}$。 由于 $u^{\mathsf T}Pu=\|C^{\mathsf T}u\|_2^2>0$ 对 $u
e0$ 成立，$P$ 对称正定。把 $x=C^{-\mathsf T}z$ 代入 $Ax=b$，再左乘 $C^{-1}$，即得 $Bz=d$。步骤可逆，两系统等价。因为 $A^{\mathsf T}=A$，有 $B^{\mathsf T}=B$；对非零 $u$，有 $u^{\mathsf T}Bu=(C^{-\mathsf T}u)^{\mathsf T}A(C^{-\mathsf T}u)>0$，故 $B$ 正定。对应的真解为 $z_*=C^{\mathsf T}x_*$，且
$$
\|z_*-z\|_B^2=(x_*-x)^{\mathsf T}CBC^{\mathsf T}(x_*-x)=\|x_*-x\|_A^2 .
$$

把 $B$ 系统的残差和搜索方向分别记作 $\widetilde r_k=d-Bz_k$、$\widetilde p_k$。令 $r_k=b-Ax_k$、$s_k=P^{-1}r_k$、$p_k=C^{-\mathsf T}\widetilde p_k$，则
$$
\widetilde r_k=C^{-1}r_k,\qquad
C^{-\mathsf T}\widetilde r_k=s_k,\qquad
\widetilde r_k^{\mathsf T}\widetilde r_k=r_k^{\mathsf T}s_k,\qquad
\widetilde p_k^{\mathsf T}B\widetilde p_k=p_k^{\mathsf T}Ap_k.
$$
因此 $\widetilde r_0=0$ 等价于 $r_0=0$；否则从 $p_0=s_0$ 起步。将 (6.4) 映回原坐标，得到
$$
\alpha_k=\frac{r_k^{\mathsf T}s_k}{p_k^{\mathsf T}Ap_k},\qquad
x_{k+1}=x_k+\alpha_kp_k,\qquad
r_{k+1}=r_k-\alpha_kAp_k .
$$
若新残差为零就停止；否则解 $Ps_{k+1}=r_{k+1}$，并按 (6.5) 的变换得到
$$
\beta_k=\frac{r_{k+1}^{\mathsf T}s_{k+1}}{r_k^{\mathsf T}s_k},\qquad
p_{k+1}=s_{k+1}+\beta_kp_k.
$$
这里 $r_k^{\mathsf T}s_k=\|C^{-1}r_k\|_2^2>0$ 当 $r_k\ne0$。公式无须显式形成 $B$，也无须显式求 $P^{-1}$；只要能解关于同一个 $P$ 的线性系统。实际代价还取决于这个解算有多便宜。

给定例子中，$B=\begin{pmatrix}1&1/2\\1/2&1\end{pmatrix}$。在方向 $(1,1)^{\mathsf T}$、$(1,-1)^{\mathsf T}$ 上的特征值分别为 $3/2$、$1/2$，所以 $B$ 正定且 $\kappa_2(B)=3$；由 $A=CBC^{\mathsf T}$ 和 $C$ 可逆，$A$ 也正定。沿两条欧氏单位坐标轴计算 Rayleigh 商，第一轴为 $D^2$，第二轴为 $1$。由谱定理，极大特征值不小于 $D^2$，极小特征值不大于 $1$，故 $\kappa_2(A)\ge D^2$。换到新的坐标后，增大 $D$ 不会改变这里供 CG 误差估计使用的条件数 $3$。

</div>

## 第七章

[返回第七章正文](07_symmetric_eigenvalues_and_sturm_bisection.md)

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 因 $w^{\mathsf T}w=20$，反射为
$$
\widetilde H=\begin{pmatrix}3/5&4/5\\4/5&-3/5\end{pmatrix}.
$$
它把 $(3,4)^{\mathsf T}$ 变成 $(5,0)^{\mathsf T}$，并且 $A$ 的右下角两阶方块本来就是零。因此
$$
T=Q^{\mathsf T}AQ=\begin{pmatrix}3&5&0\\5&0&0\\0&0&0\end{pmatrix}.
$$
$Q$ 正交，所以 $A$ 和 $T$ 的特征值一致。$T$ 分成一个两阶块和一个标量块 $[0]$。对两阶块，有 $p_0=1$、$p_1=3-s$、$p_2=s^2-3s-25$；对标量块，只需判断 $-s$ 的符号。

| $s$ | 两阶块的 $(p_1,p_2)$ | 两阶块的严格计数 | 整体严格计数 |
| --- | --- | ---: | ---: |
| $-4$ | $(7,3)$ | 0 | 0 |
| $-3$ | $(6,-7)$ | 1 | 1 |
| $0$ | $(3,-25)$ | 1 | 1 |
| $6$ | $(-3,-7)$ | 1 | 2 |
| $7$ | $(-4,3)$ | 2 | 3 |

所以 $[-4,-3)$ 中有一个特征值，$[6,7)$ 中有一个。阈值 $s=0$ 时，两阶块的末项非零，而标量块的末项为零，故恰有一个特征值等于零。这三个位置已经占满全部重数。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 由 (7.1)，$p_0=1$，$p_1=-s$，$p_2=s^2-1$，$p_3=-s^3+2s$。在 $s=0$ 时得到 $(1,0,-1,0)$，删去两个零后只有一次符号变化，故 $N_{<}(T;0)=1$。末项为零，且该块的两个副对角条目均非零，由定理 7.6 有 $N_{\le}(T;0)=2$。企图计算 $d_2=p_2/p_1$ 会除以零，而 (7.1) 在 $s=0$ 仍然有定义。

在 $s=-1/2$ 时，序列为 $(1,1/2,-3/4,-7/8)$，严格计数为 $1$；在 $s=1/2$ 时，序列为 $(1,-1/2,-3/4,7/8)$，严格计数为 $2$。因此 $[-1/2,1/2)$ 内恰有 $2-1=1$ 个特征值，就是 $s=0$ 处的那个根。内部的 $p_1(0)=0$ 没有额外贡献一个重数。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 对每个两阶块，序列是 $(1,2-s,(2-s)^2-1)$。在 $s=1,2,3$ 处分别为 $(1,1,0)$、$(1,0,-1)$、$(1,-1,0)$。按 (7.3)，这三个阈值的严格计数依次是 $0,1,1$，非严格计数是 $1,1,2$。标量块 $[2]$ 在这些点上的严格计数是 $0,0,1$，非严格计数是 $0,1,1$。把两份两阶块与一份标量块加起来，得到：

| $s$ | $N_{<}(T;s)$ | $N_{\le}(T;s)$ | 等于 $s$ 的重数 |
| --- | ---: | ---: | ---: |
| $1$ | 0 | 2 | 2 |
| $2$ | 2 | 3 | 1 |
| $3$ | 3 | 5 | 2 |

所以全部特征值按顺序为 $1,1,2,3,3$。分块以前，整个矩阵的副对角有零；“末项为零必为单根”的证明要求块内部没有断点，不能用于全长序列。例如 $s=3$ 时，全长序列 $(1,-1,0,0,0,0)$ 删除零后只改变一次符号，而真正的严格计数是 $3$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 因为 (7.1) 对两项线性，使用共同因子 $c$ 得到
$$
(a_j-s)(cp_{j-1})-b_{j-1}^2(cp_{j-2})=cp_j .
$$
此时留下的两项是 $cp_{j-1},cp_j$。如果同时乘以 $\gamma>0$，就成了 $(\gamma c)p_{j-1},(\gamma c)p_j$，仍在同一刻度上；归纳可知每次生成的项与真实项只差一个正因子，符号及是否为零不变。所以可以只保存两项和已得到的符号，而不必固定整个递推的刻度。

对给定的 $T$ 和 $s=0$，真正的序列为 $p_0=1$、$p_1=4$、$p_2=\tfrac12\cdot4-1=1$，没有符号变化，负特征值数为零。若把两项分别归一成 $1,1$，等于给 $p_0,p_1$ 使用了不同的因子。原式照算会得到 $\tfrac12\cdot1-1=-1/2$，误报一次符号变化。如果真要将 $p_1$ 归一成 $1$，则 $p_0$ 应同时变成 $1/4$，从而下一项为 $1/2-1/4=1/4$，恰是 $p_2$ 的同倍缩放。共同正缩放只保证精确算术下的符号一致，不会消除近零项中的浮点消去误差。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 令 $v=2-s$。递推给出
$$
p_0=1,\qquad p_1=v,\qquad p_2=v^2-1,\qquad
p_3=v^3-2v,\qquad p_4=v^4-3v^2+1.
$$
在 $s=1$ 时，序列 $(1,1,0,-1,-1)$ 删除零后改变一次符号；在 $s=2$ 时，序列 $(1,0,-1,0,1)$ 删除零后改变两次。所以 $N_{<}(T;1)=1$、$N_{<}(T;2)=2$，从而 $\lambda_2\in[1,2)$。每个二分点都在 $(1,2)$ 内，故 $0<v<1$，前四项的符号固定为 $+,+,-,-$。只要再判断 $p_4$ 的符号：若它为正，计数为 $2$；若它为负或零，计数为 $1$。

| 第几次 | 中点 $s$ | $p_4(s)$ | 严格计数 | 保留的区间 |
| --- | --- | --- | ---: | --- |
| 1 | $3/2$ | $5/16$ | 2 | $[1,3/2)$ |
| 2 | $5/4$ | $-95/256$ | 1 | $[5/4,3/2)$ |
| 3 | $11/8$ | $-79/4096$ | 1 | $[11/8,3/2)$ |
| 4 | $23/16$ | $9889/65536$ | 2 | $[11/8,23/16)$ |

第四步之后，区间长为 $1/16$，其中点 $45/32$ 与 $\lambda_2$ 的绝对误差不超过 $1/32$。这只是由区间给出的保证，不需要知道 $\lambda_2$ 在其中的更精确位置。

</div>

## 第八章

[返回第八章正文](08_pivoted_qr_and_rank_deficient_least_squares.md)

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 四列长度依次为 $5,1,10,15$，所以首先选原第 $4$ 列。选定 $a$ 的方向之后，原第 $1,3$ 列在剩余行上的分量都是零，而原第 $2$ 列 $e$ 与 $a$ 正交，剩余长度为 $1$，故下一步选第 $2$ 列。再无非零活动向量，精确秩为 $2$。

用 $e_i^{(4)}$ 表示 $\mathbb R^4$ 中第 $i$ 个标准基向量。交换第一列和第四列后，第二步不再换列，故可取
$$
\begin{aligned}
P&=(e_4^{(4)}\ \ e_2^{(4)}\ \ e_3^{(4)}\ \ e_1^{(4)}),\\
Q&=\begin{pmatrix}3/5&0&-4/5\\4/5&0&3/5\\0&1&0\end{pmatrix},\qquad
R=\begin{pmatrix}15&0&10&5\\0&1&0&0\\0&0&0&0\end{pmatrix}.
\end{aligned}
$$
$Q$ 的三列标准正交，直接相乘给出 $AP=QR$。又有 $Q^{\mathsf T}b=(10,1,5)^{\mathsf T}$。把置换后最后两个坐标置零，在前两行回代得 $z=(2/3,1,0,0)^{\mathsf T}$。按 $x=Pz$ 换回原顺序，基本解为 $(0,1,0,2/3)^{\mathsf T}$，且最小残差范数为 $5$。原列顺序下还可直接检查 $Ax=(6,8,1)^{\mathsf T}$，误差向量 $(6,8,1)^{\mathsf T}-b=(4,-3,0)^{\mathsf T}$ 确有长度 $5$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 在置换后的坐标里，全部最小二乘解为 $(g-Mv,v)^{\mathsf T}$，而基本解取 $v=0$。其范数平方相对于基本解的差为
$$
\|g-Mv\|_2^2+\|v\|_2^2-\|g\|_2^2
=-2v^{\mathsf T}M^{\mathsf T}g+\|Mv\|_2^2+\|v\|_2^2 .
$$
若 $M^{\mathsf T}g=0$，差值对每个非零 $v$ 都严格为正，故基本解最短。反过来，若基本解最短，令 $v=tw$，其中 $w$ 是任意尾部向量，则上式作为 $t$ 的函数在零处取得最小值。其在零处的导数 $-2w^{\mathsf T}M^{\mathsf T}g$ 必须为零，故 $M^{\mathsf T}g=0$。置换不改变范数，因此这个条件也适用于原顺序的解；若尾部空间为零维，条件自动成立。

对单行 $A=(1,2,2)$，优先选第 $2$ 列，换列后 $C=(2,1,2)$。$d_1=3$，基本解在新顺序下为 $(3/2,0,0)^{\mathsf T}$，原顺序是 $(0,3/2,0)^{\mathsf T}$。在第二次 QR 中，$S=3$，$W_1=(2,1,2)^{\mathsf T}/3$，由 $S^{\mathsf T}u=3$ 得 $u=1$。故原顺序下的最短解为 $(1,2,2)^{\mathsf T}/3$，其范数为 $1$。基本解的范数为 $3/2$，所以这两组拟合虽然都完全精确，却不是同一个解。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 第一列长度为 $2$，大于第二列的 $\sqrt2$ 和第三列的 $\sqrt{1+1/2500}$。第一行被固定后，第二列的活动长度为 $1$，大于第三列的 $1/50$，故前两个主元就是原第一、第二列。它们在要消去的位置已有零，可取 $P=Q=I_3$。有
$$
R_{11}=\begin{pmatrix}2&1\\0&1\end{pmatrix},\qquad
R_{22}=(1/50),\qquad
R_{11}^{-1}=\begin{pmatrix}1/2&-1/2\\0&1\end{pmatrix}.
$$
于是 $\|R_{22}\|_2=1/50<1/2$，且 $1/\|R_{11}^{-1}\|_F=\sqrt{2/3}>1/2$。由 (8.6)，阈值 $1/2$ 下的数值秩为 $2$。但 $A$ 的三个对角元均非零，是可逆矩阵，精确秩为 $3$。

在原方程中，回代得到 $x_3=50,\ x_2=2,\ x_1=-49/2$，残差为零。将 $R_{22}$ 置零后，最小二乘解满足 $x_2=2$、$2x_1+x_3=1$，第三行把固定的残差留为 $1$。由 Cauchy–Schwarz，满足 $2x_1+x_3=1$ 的最短向量 $(x_1,x_3)$ 与 $(2,1)$ 平行，故它是 $(2/5,1/5)$。于是近似模型的最小范数解为 $(2/5,2,1/5)^{\mathsf T}$。把它代回原矩阵，前两行仍然完全匹配，但第三行只给出 $(1/50)(1/5)=1/250$，故残差范数是 $249/250$。丢掉尾块造成的矩阵变化只有 $1/50$，但拟合所解决的已是另一个问题。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** $A$ 的列长度是 $1,3/5$，而 $B$ 的两列长度都是 $1$。按并列时取靠前者，两者都先选第一列。它们本来就是上三角，故都可以不再反射，选择 $P=Q=I_2$；其第二主元都是 $3/5$，对角都是 $(1,3/5)$。

$A$ 的奇异值就是 $1,3/5$，都大于 $1/2$，所以数值秩为 $2$。对 $B$，
$$
B^{\mathsf T}B=\begin{pmatrix}1&4/5\\4/5&1\end{pmatrix},
$$
沿 $(1,1)^{\mathsf T}$ 与 $(1,-1)^{\mathsf T}$ 的特征值分别是 $9/5$ 和 $1/5$，所以奇异值为 $3/\sqrt5$ 和 $1/\sqrt5$。只有前一个严格大于 $1/2$，故数值秩为 $1$。主元的对角可以指示剩余列选取时的长度，但没有记录全部非对角耦合；这两个矩阵的耦合不同，恰使结果不同。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 三列长度分别为 $2,\sqrt2,\sqrt2$，第一列先取。去掉第一行后，第二、第三列的活动长度同为 $1$，故优先取第二列。余下第三列与第二列相同，没有新方向。原矩阵已经是所需上梯形，取 $P=Q=I_3$，于是
$$
C=\begin{pmatrix}2&1&1\\0&1&1\end{pmatrix},\qquad
d_1=(3,2)^{\mathsf T}.
$$
对 $C^{\mathsf T}$ 的第一列归一，再将第二列沿第一列单位方向的分量 $\frac2{\sqrt6}$ 扣去，第二列的余量为 $\frac23(-1,1,1)^{\mathsf T}$，长度为 $2/\sqrt3$。因此薄 QR 的两个因子是
$$
W_1=\begin{pmatrix}2/\sqrt6&-1/\sqrt3\\
1/\sqrt6&1/\sqrt3\\1/\sqrt6&1/\sqrt3\end{pmatrix},
\qquad
S=\begin{pmatrix}\sqrt6&2/\sqrt6\\0&2/\sqrt3\end{pmatrix}.
$$
在 $S^{\mathsf T}u=d_1$ 中先得 $u_1=3/\sqrt6$；第二行的第一项为 $1$，于是 $u_2=\sqrt3/2$。故 $x_*=W_1u=(1/2,1,1)^{\mathsf T}$。$A$ 的零空间由 $(0,1,-1)^{\mathsf T}$ 张成，因为齐次条件是 $x_2+x_3=0$、$2x_1+x_2+x_3=0$。所得解和这个基向量的内积为零，与最小范数条件一致；直接乘回 $Ax_*=(3,2,0)^{\mathsf T}$，最小残差范数为 $1$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** $\beta=1$、$v_1=e_2$。$Av_1=(1,1)^{\mathsf T}=v_1+e_1$，所以 $h_{11}=h_{21}=1$、$v_2=e_1$。再算 $Av_2=2e_1=2v_2$，没有第三个方向。两次矩阵分别是
$$
\overline H_1=\begin{pmatrix}1\\1\end{pmatrix},\qquad
H_2=\begin{pmatrix}1&0\\1&2\end{pmatrix}.
$$
第一步最小化 $(1-y)^2+y^2$，故 $y=1/2$、$x_1=(0,1/2)^{\mathsf T}$，从而 $r_1=(-1/2,1/2)^{\mathsf T}$。它与 $Av_1=(1,1)^{\mathsf T}$ 的内积为零，与 $v_1=e_2$ 的内积却为 $1/2$。第二步解 $H_2 y=e_1$ 得 $y=(1,-1/2)^{\mathsf T}$，故 $x_2=v_1-v_2/2=(-1/2,1)^{\mathsf T}$；代回原方程恰得 $b$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 因 $N^3=0$，在 $1$ 处展开多项式，并用 $A-I=N$，得
$$
q(A)=q(1)I+q'(1)N+\tfrac12q''(1)N^2 .
$$
所以 $q(A)e_3=q(1)e_3+q'(1)e_2+\tfrac12q''(1)e_1$。三项分别在不同的坐标上，它们同时消失当且仅当 $q$ 有因子 $(t-1)^3$（这里 $t$ 是多项式变量）。在 $q(0)=1$ 的约束下，最小可能次数为 $3$，且 $q(t)=(1-t)^3$ 达到它；由 (9.6) 首次精确求解在第 $3$ 步。因为 $(I+N)(I-N+N^2)=I+N^3=I$，真解是 $e_3-e_2+e_1$。

若 $b=e_2$，只留下 $q(1)e_2+q'(1)e_1$，需要二重根，最少 $2$ 步。若 $b=e_1$，只留下 $q(1)e_1$，需要一重根，最少 $1$ 步。三个向量面对的是同一个矩阵，但需要消去的广义特征方向层数不同。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** $v_1=e_1$、$Av_1=2e_1+e_2$，故 $v_2=e_2$；$Av_2=e_1+2e_2+e_3$，故 $v_3=e_3$。于是
$$
\overline H_2=\begin{pmatrix}2&1\\1&2\\0&1\end{pmatrix}.
$$
用 $c_1=2/\sqrt5,\ s_1=1/\sqrt5$ 旋转前两行。第一列成为 $(\sqrt5,0,0)^{\mathsf T}$，第二列变成 $(4/\sqrt5,3/\sqrt5,1)^{\mathsf T}$，右端成为 $(2/\sqrt5,-1/\sqrt5,0)^{\mathsf T}$。第一步只有第一列，故残差范数等于 $1/\sqrt5$。

再用 $c_2=3/\sqrt{14},\ s_2=\sqrt5/\sqrt{14}$ 旋转后两行，得到
$$
R_2=\begin{pmatrix}\sqrt5&4/\sqrt5\\0&\sqrt{14}/\sqrt5\end{pmatrix},\qquad
g=\begin{pmatrix}2/\sqrt5\\-3/\sqrt{70}\\1/\sqrt{14}\end{pmatrix}.
$$
第二步残差范数为 $1/\sqrt{14}$。由第二行回代得 $y^{(2)}_2=-3/14$，再由第一行得 $y^{(2)}_1=4/7$；因此 $x_2=(8,-3,0)^{\mathsf T}/14$。代回得 $b-Ax_2=(1,-2,3)^{\mathsf T}/14$，其长度确为 $\sqrt{14}/14=1/\sqrt{14}$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 对当前任一非零残差 $r$，一步改动是 $\alpha r$。由于改动后的残差是 $r-\alpha Ar$，它的长度平方在 $\alpha=(Ar)^{\mathsf T}r/\|Ar\|_2^2$ 处最小。直接相乘得 $(A+A^{\mathsf T})/2=I$、$A^{\mathsf T}A=(1+t^2)I$，故
$$
\alpha=\frac1{1+t^2},\qquad
\|r-\alpha Ar\|_2^2
=\|r\|_2^2-\frac{((Ar)^{\mathsf T}r)^2}{\|Ar\|_2^2}
=\frac{t^2}{1+t^2}\|r\|_2^2.
$$
这与 $r$ 的方向无关。由于 $t\ne0$，每个有限周期残差都非零；经过 $j$ 个周期后，范数是 $(|t|/\sqrt{1+t^2})^j\|r_0\|_2$。全程法的第一步也不会精确，而按定理 9.4 二维可逆系统至多需两步，故恰为两步。或者用矩阵恒等式 $A^2-2A+(1+t^2)I=0$，代入 (9.6) 即得第二步零残差。取 (9.8) 中的 $\mu=1,\ M=\sqrt{1+t^2}$，所得每步收缩因子正是 $|t|/\sqrt{1+t^2}$，在一步重启下每次都达到它。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 左侧新系统的初始残差为 $P^{-1}b=(1,1/2)^{\mathsf T}$，原坐标候选是 $x=\alpha P^{-1}b$。右侧新系统的初始残差为 $b$，第一步试 $y=\alpha b$，变回原坐标也是 $x=\alpha P^{-1}b$。所以两种方法面对同一条原坐标直线，却对不同的残差向量作欧氏投影。

写 $z=P^{-1}b$，则 $Az=(3/2,1)^{\mathsf T}$、$P^{-1}Az=(3/2,1/2)^{\mathsf T}$。右侧最小化 $\|b-\alpha Az\|_2$，故 $\alpha=((Az)^{\mathsf T}b)/\|Az\|_2^2=10/13$；左侧最小化 $\|P^{-1}b-\alpha P^{-1}Az\|_2$，得 $\alpha=((P^{-1}Az)^{\mathsf T}P^{-1}b)/\|P^{-1}Az\|_2^2=7/10$。替回可得
$$
\begin{array}{c|c|c|c}
 & r=b-Ax & \|r\|_2 & \|P^{-1}r\|_2\\ \hline
 \text{右}&(-2/13,3/13)^{\mathsf T}&1/\sqrt{13}&5/26\\
 \text{左}&(-1/20,3/10)^{\mathsf T}&\sqrt{37}/20&\sqrt{10}/20
\end{array}
$$
比较平方可见 $1/13<37/400$，而 $10/400<25/676$。因此右侧给出的原残差较小，左侧给出的加权残差较小。两者各自都优化了自己的目标。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** $r_0=(1,2)^\mathsf T$，$p_0=z_0=(1/4,2/3)^\mathsf T$，$Ap_0=(5/3,9/4)^\mathsf T$。分子 $r_0^\mathsf Tz_0=19/12$，分母 $p_0^\mathsf TAp_0=23/12$，故 $\alpha_0=19/23$。于是
$$
x_1=(19/92,38/69)^\mathsf T,\qquad
r_1=(-26/69,13/92)^\mathsf T.
$$
内积为 $(1/4)(-26/69)+(2/3)(13/92)=-26/276+26/276=0$，与能量最优性的残差正交一致。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 若 $P=A$，$z_0=A^{-1}(b-Ax_0)=x_*-x_0$。非零时 $p_0=z_0$、$Ap_0=r_0$，故 $\alpha_0=1$ 且 $x_1=x_*$。这只是代数 sanity check；若已经准确求出 $A^{-1}r_0$，原系统的主要计算其实已做完。若 $P=cI$，则 $P^{-1}A=A/c,P^{-1}r_0=r_0/c$，Krylov 生成向量只是逐阶乘非零常数，生成的空间与普通 CG 相同。两种算法在同一个仿射空间都取唯一的 $A$ 能量最小者，故每一步的 $x_k$ 都相同。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 预条件残差长度为 $10^{-4}$。由命题 10.2，
$$
\frac{10^{-4}}{\sqrt8}\le\|x_*-x\|_A\le\frac{10^{-4}}{\sqrt2}.
$$
下界约为 $3.54\times10^{-5}$，已经大于所需容差 $10^{-5}$，所以这一步确定还不能停止（不是证书太松、尚不知道能否停止）。若想由上界认证精度，则需要 $\sqrt{r^\mathsf TP^{-1}r}\le\sqrt2\,10^{-5}$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 在 $t=\ell$，因子 $|1-t/\theta|=|1-3|=2$。所以即便 $q_{k-1}$ 的主谱团上界仍然成立，在它上面乘这个消去因子以后，已不能说主谱团上的界不变；在 $t=u$ 时这一因子甚至为 $3u/\ell-1$。原证明要求每个附加因子在主谱团模长不超过一，这是对上侧离群点才有的直接保证。可以另外估计放大的常数，但那是不同的上界。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** $P^{-1}=\begin{pmatrix}1&-3\\0&1\end{pmatrix}$，$z_0=P^{-1}r_0=(-2,1)^\mathsf T$，所以 $r_0^\mathsf Tz_0=-1<0$。在合法的 PCG 中它应是变换后残差的平方范数，却在这里为负；即使 $p_0^\mathsf T A p_0=5$ 保持正，给出的步长也为负，而接下来的比值也没有所需正性。不可用这个非对称 $P$ 做定理 10.1 中的对称正定坐标变换。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** $\alpha_1=v_1^\mathsf TAv_1=(1+2+4)/3=7/3$。因为 $w_1=Av_1-\alpha_1 v_1$ 与 $v_1$ 正交，$\beta_1^2=v_1^\mathsf T A^2v_1-\alpha_1^2=(1+4+16)/3-49/9=14/9$。第一步 $T_1$ 的唯一值为 $7/3$，距离 $2$ 是 $1/3$，比距其他特征值都小，且确有 $1/3\le\sqrt{14}/3=\beta_1$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** $Av_1=2v_1$，故 $\alpha_1=2,\beta_1=0$，算法停在一维空间 $\operatorname{span}\{e_2\}$，唯一可见值为 $2$。残差零只证明发现了一对真正的本征数据。另两个不变方向 $e_1,e_3$ 与起始向量正交，从未进入 Krylov 空间，所以没有找到整个矩阵的最小值 $1$ 或最大值 $3$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 一定有某个特征值在 $\theta$ 的 $0.01$ 邻域内，其他值都至少距 $0.5$，所以只能是 $\lambda_*$，即 $|\theta-\lambda_*|\le0.01$。记对应单位特征向量 $u_*$，将 $q$ 的正交余量在其他正交特征向量上展开。残差平方中这些分量的权重各至少是 $0.5^2$，所以
$$
\|q-(u_*^\mathsf Tq)u_*\|_2
\le\frac{0.01}{0.5}=0.02.
$$
这个结论比较的是到特征方向的距离，不规定 $u_*$ 的正负号。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 由 $Av_1=\alpha_1v_1+w_1$ 与正交性，原矩二阶为
$$
v_1^\mathsf T A^2v_1=\|Av_1\|_2^2=\alpha_1^2+\beta_1^2.
$$
小矩阵 $T_1=[\alpha_1]$，其二阶矩仅为 $\alpha_1^2$，差 $\beta_1^2$。除非首步已经进入不变子空间，此差通常为正；例如习题 11.1 的差是 $14/9$。所以通用结论不包含 $k=1$ 时的二阶矩，不能把次数范围笼统延长至 $2k$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 令 $a=(u+\ell)/2$、$\rho=(u-\ell)/(u+\ell)<1$，在区间上 $|1-t/a|\le\rho$。取 $p(t)=a^{-1}\sum_{j=0}^{2k-1}(1-t/a)^j$，其与 $1/t$ 的误差至多 $a^{-1}\rho^{2k}/(1-\rho)=\rho^{2k}/\ell$。定理 11.4 给所求差的绝对值不超过 $2\rho^{2k}/\ell$。

再设 $x_*=A^{-1}v_1$、$x_k=V_kT_k^{-1}e_1$。因 $V_k^\mathsf T A V_k=T_k$、$V_k^\mathsf T v_1=e_1$，$x_k$ 是子空间中的 Galerkin 解，满足 $V_k^\mathsf T A(x_*-x_k)=0$。记 $e=x_*-x_k$，则
$$
v_1^\mathsf T A^{-1}v_1-e_1^\mathsf T T_k^{-1}e_1
=v_1^\mathsf T e=(e+x_k)^\mathsf T A e=e^\mathsf T A e\ge0.
$$
这里的非负性专门用了正定矩阵的能量投影，不能从任意连续函数的谱求积误差式推得。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 首步校正为 $\zeta b$，应最小化 $\|b-\zeta Ab\|_2$。故
$$
\zeta=\frac{b^{\mathsf T}Ab}{\|Ab\|_2^2}=\frac15,\qquad
r_1=(3/5,6/5)^{\mathsf T},\qquad \|r_1\|_2=3\sqrt5/5.
$$
$b$ 与 $Ab$ 不共线，所以第二步在全平面上选校正，得到精确解 $(1/2,-1)^{\mathsf T}$。若把 CG 的首步系数形式套用为 $\|b\|_2^2/(b^{\mathsf T}Ab)=2$，得到残差 $(-3,3)^{\mathsf T}$，其范数为 $3\sqrt2$，甚至比 $\|b\|_2$ 大。正定性在 CG 推导中不能省略。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** $\ker A$ 为第三坐标轴，所以任何 $x$ 的残差在第三坐标上都等于五；令前两残差为零，得 $x_1=1,x_2=-2$，从而最小残差范数为五。所有最小二乘解为 $(1,-2,z)^{\mathsf T}$，范数平方是 $5+z^2$，故唯一最小范数解为 $(1,-2,0)^{\mathsf T}$。此例 Lanczos 最后看到三个不同特征方向，但就算把整个空间都纳入，也无法消去右端在核上的分量。停止意味着不再增添有用方向，不意味着原方程相容。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 任意第 $k$ 步的残差可以写为 $q(A)r_0$，其中 $\deg q\le k$、$q(0)=1$。若非零特征值 $\lambda_j$ 上的 $r_0$ 投影非零，要使该分量消去，就必须 $q(\lambda_j)=0$。$q(0)=1$ 保证它不是零多项式；非零多项式若有 $d$ 个不同根，次数至少为 $d$。所以 $k<d$ 不可能。若另有零特征分量，$q(0)=1$ 只是使它保持不变，上述根数约束仍成立。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** $r_0=(2,0)^{\mathsf T}$，第一个 Krylov 空间只含第一坐标方向，故校正只改第一坐标。取校正 $(1,0)^{\mathsf T}$ 便解到零残差，得 $x_1=(2,6)^{\mathsf T}$。所有精确解都为 $(2,z)^{\mathsf T}$，最小范数解是 $(2,0)^{\mathsf T}$。这里初值自带的核分量没有出现在残差里，从残差生成的空间无法主动消去它。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 小残差坐标为 $(1-y_2,-y_1,-2y_2)^{\mathsf T}$。范数平方为 $y_1^2+(1-y_2)^2+4y_2^2$，驻点给 $y_1=0,y_2=1/5$；这是严格凸二次式，驻点即唯一极小。剩余向量 $(4/5,0,-2/5)^{\mathsf T}$ 与第一列 $(0,1,0)^{\mathsf T}$ 点积零，与第二列 $(1,0,2)^{\mathsf T}$ 点积也为零。因 Lanczos 扩充基正交归一，真实残差范数就是该向量的长度 $2\sqrt5/5$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 两区间可以取 $\alpha=1,\beta=9$，于是（13.1）给 $2(4/5)^{\lfloor k/2\rfloor}$。要求它不超过 $10^{-3}$，需 $\lfloor k/2\rfloor\ge\lceil\log(2000)/\log(5/4)\rceil=35$，所以该统一界给出七十步。实际谱只有四个点，对 $p(s)=\prod_{\lambda\in\{-9,-1,2,8\}}(1-s/\lambda)$，$p(0)=1$ 且 $p(A)=0$，故精确算术下至多四步。前者只使用区间位置，并未利用谱点的有限个数，所以更保守。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 欧氏相对残差为一。变换后的向量为 $M^{-1/2}r=(0,1/10)^{\mathsf T}$、$M^{-1/2}b=(1,0)^{\mathsf T}$，相对残差为 $1/10$。对任意非零 $b$，用
$\|r\|_2\le\sqrt{\lambda_{\max}(M)}\|M^{-1/2}r\|_2$ 与
$\|b\|_2\ge\sqrt{\lambda_{\min}(M)}\|M^{-1/2}b\|_2$，
得到 $\|r\|_2/\|b\|_2\le\sqrt{\lambda_{\max}(M)/\lambda_{\min}(M)}\|M^{-1/2}r\|_2/\|M^{-1/2}b\|_2$。本例中两个向量分别位于对应的极端特征方向，两条不等式均取等。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** $|A|=\operatorname{diag}(2,1)$，故
$$
|A|^{-1/2}M|A|^{-1/2}=\begin{pmatrix}1&1/(2\sqrt2)\\1/(2\sqrt2)&1\end{pmatrix}.
$$
其最小、最大特征值恰给最紧 $c=1-1/(2\sqrt2)$、$C=1+1/(2\sqrt2)$。直接计算
$$
\det(A-\lambda M)=(2-2\lambda)(-1-\lambda)-\lambda^2/4
=-2+\tfrac74\lambda^2.
$$
所以变换后的特征值为 $\pm\sqrt{8/7}$。这两个模均在 $[1/C,1/c]$ 内；例如 $1<\sqrt{8/7}<4/3$，而 $1/C<1$、$1/c>4/3$。计算只用了合同与二阶行列式，不曾假定可交换。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 两矩阵皆对角，变换后是 $\operatorname{diag}(-1,\epsilon^{1-p},1)$。包住该谱的最紧正负对称区间的比例为 $\max(1,\epsilon^{1-p})/\min(1,\epsilon^{1-p})$，当 $\epsilon\downarrow0$ 只有 $p=1$ 才保持有界。此时 $M_\epsilon=|A_\epsilon|$，变换后的谱恰为 $\{-1,1\}$，所以 $1-s^2$ 消去所有分量，至多两步。其他 $p$ 在这个三维例子仍最多三步，但不能给只依赖这类谱区间的无参数退化界。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 以 $(p(s)+p(-s))/2$ 代替 $p$，对称集合上的最大模不会增加，且零点取值仍为一。于是只需考虑 $p(s)=q(s^2)$、$\deg q\le j$。当 $j=0$，只能取 $q=1$。当 $j\ge1$，设 $q_*$ 为（13.2）的候选；它在区间上有 $j+1$ 个依次排列的交替极值点（仿射拉回 $T_j(\cos\theta)$ 的极值点），极值的绝对值均为同一个最大值。若另一 $q$ 的最大模严格较小，则 $q_*-q$ 在这些点的符号也交替，因而在相邻点之间有至少 $j$ 个不同的根。而 $q_*(0)-q(0)=0$ 在区间外再给一个根。这个非零差多项式次数至多为 $j$，不可能有 $j+1$ 个不同根，矛盾。故 $q_*$ 达到最优。这个论证比较的是全区间上的统一界，不是说对每个具体的有限谱它都是最优候选。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** $A^j$ 把第一列送成 $5^j e_1+e_3$，第二列仍沿 $e_2$。投影到前两个坐标并重新用单位上块表示，得 $T_j=(5^{-j},0)$。最大角的正弦为 $5^{-j}/\sqrt{1+5^{-2j}}$。通用率为 $1/3$，较宽；初值的误差只耦合到优势块中较强的特征值五，故实际是 $1/5$ 的速率。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 原初值与 $e_1$ 正交，而这个正交补被对角矩阵保持。因此 $A^j(e_2+e_3)=2^j e_2+e_3$，归一化后趋向 $e_2$，没有任何 $e_1$ 分量。假设中的 $U^\top Q_0$ 在这里等于零，不可逆。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 列向量的第二坐标与第一坐标之比为 $t_j=(4/3)4^{-j}$，所以角误差的正弦是 $t_j/\sqrt{1+t_j^2}$。归一后的 Rayleigh 商为 $(4+t_j^2)/(1+t_j^2)$，距四的差恰为 $3t_j^2/(1+t_j^2)$：前一种误差是一阶小量，后一种是二阶。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 模最大特征值是 $-5$，目标直线为 $\mathbb R e_1$。$A^j(e_1+e_2)=(-5)^j e_1+3^j e_2$，图坐标为 $((-3/5)^j,0)^\top$。符号隔步改变，距离只依赖 $|(-3/5)^j|$；即使归一化向量可能在 $\pm e_1$ 两端交替，直线仍收敛。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 两条初始列经过 $A^j$ 后为 $5^j e_1+2^j e_3$ 与 $5^j e_2+e_4$，故 $T_j=\operatorname{diag}((2/5)^j,(1/5)^j)$，范数是 $(2/5)^j$。目标空间内部任意正交基都是特征向量组，不能要求选出指定的某一条方向；整个优势空间和外块仍有严格的模间隔，空间收敛证明不受重根影响。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 记 $c=\cos\theta,s=\sin\theta$。$B=4c^2+s^2$，外谱是 $1$，故间隔 $B-1=3c^2>0$。残差为 $(3cs^2,-3c^2s)^\top$，范数 $3cs$。于是证书给 $\|(I-e_1e_1^\top)q\|_2\le s/c$，而实际是 $s$。当 $\theta$ 小时两者首阶相同；靠近直角时证书变得很宽。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** $Aq=q$，所以残差确为零。但若目标为 $e_1$，外谱是 $3,1$，内部模型 $B=1$ 就与外谱重合，故 $\delta=0$，两条间隔证书都不能用。这个向量准确地找到了另一块谱；它到 $e_1$ 直线的距离是一。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** $B=-27/25$，外谱为 $-3,4$，与 $B$ 的距离分别是 $48/25,127/25$，故 $\delta=48/25$。残差为 $(-144/125,108/125,0)^\top$，范数 $36/25$。按 (15.2)，最大角正弦不超过 $(36/25)/(48/25)=3/4$。实际离 $e_2$ 的正交分量范数是 $3/5$。两个外值在两侧，不能套用单侧判据。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 截断处间隔 $\gamma=5-1=4$，而 $\epsilon\le1/2<\gamma/2$。扰动后间隔至少为 $4-2(1/2)=3$，故前两维仍唯一从剩余谱分出。最大角正弦的上界是 $(1/2)/(4-1/2)=1/7$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 设 $B_0=Q^\top AQ$。$R_0=AQ-QB_0$ 满足 $Q^\top R_0=0$，故 $R_0$ 与 $Q(B_0-B)$ 在 Frobenius 内积下正交。于是
$$
\|AQ-QB\|_F^2=\|R_0\|_F^2+\|Q(B_0-B)\|_F^2
=\|R_0\|_F^2+\|B_0-B\|_F^2 ,
$$
唯一极小点是 $B_0$。这只在固定的候选空间里选择了最佳内部模型，没有提供它的谱块归属；若 $Q$ 本来张成另一块不变空间，极小残差依然可以是零。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 初始化给 $\beta_1=\sqrt2$、$u_1=(1,1)^\mathsf T/\sqrt2$、$\alpha_1=\sqrt{5/2}$、$v_1=(2,1)^\mathsf T/\sqrt5$。然后
$$
Av_1-\alpha_1u_1=\frac{3}{2\sqrt5}(1,-1)^\mathsf T,\qquad
A^\mathsf T u_2-\beta_2 v_1=\frac{4}{5\sqrt2}(1,-2)^\mathsf T.
$$
所以 $\beta_2=3/\sqrt{10}$、$u_2=(1,-1)^\mathsf T/\sqrt2$、$\alpha_2=4/\sqrt{10}$、$v_2=(1,-2)^\mathsf T/\sqrt5$。小问题的列为 $(\alpha_1,\beta_2)^\mathsf T$，故 $y_1=\alpha_1\beta_1/(\alpha_1^2+\beta_2^2)=5\sqrt5/17$，得 $x_1=(10,5)^\mathsf T/17$。直接算 $b-Ax_1=(-3,12)^\mathsf T/17$，长度 $3/\sqrt{17}$；乘 $A^\mathsf T$ 后是 $(-6,12)^\mathsf T/17$，长度 $6\sqrt5/17$。未旋转的小残差第二坐标为 $-\beta_2y_1=-15/(17\sqrt2)$，乘 $\alpha_2$ 的绝对值正是后一长度。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** $\beta_1=\sqrt2$、$u_1=(1,1,0)^\mathsf T/\sqrt2$、$\alpha_1=\sqrt2$、$v_1=(1,0)^\mathsf T$。第一步求出 $p_1=(1,-1,0)^\mathsf T$，因此 $\beta_2=\sqrt2$、$u_2=(1,-1,0)^\mathsf T/\sqrt2$。接下来 $A^\mathsf T u_2=\sqrt2\,v_1$，所以 $\alpha_2=0$。小列为 $(\sqrt2,\sqrt2)^\mathsf T$，拟合 $(\sqrt2,0)^\mathsf T$ 得 $y_1=1/2$。解为 $(1/2,0)^\mathsf T$，数据残差为 $(0,1,0)^\mathsf T$，正规残差为零；最小二乘解的第二个坐标任意，置零才取最小范数。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** $u_1=b/\|b\|$，正特征值假设给 $\|A^\mathsf T u_1\|^2=\sigma^2$，所以 $\alpha_1=\sigma$、$v_1=A^\mathsf T u_1/\sigma$。于是 $Av_1=AA^\mathsf Tu_1/\sigma=\sigma u_1$，故 $\beta_2=0$。小方程给 $y_1=\|b\|/\sigma$，从而 $x_1=A^\mathsf T b/\sigma^2$；它解出 $Ax=b$，且在 $\operatorname{range}(A^\mathsf T)$，所以范数最小。若特征值为零，则 $\|A^\mathsf Tu_1\|^2=0$，在初始化的 $\alpha_1=0$ 停止；最小范数解是零，剩余数据残差为 $b$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 小问题的正规矩阵为 $\left(\begin{smallmatrix}5&3\\3&13\end{smallmatrix}\right)$，右端 $(8,0)^\mathsf T$，解得 $y_2=(13,-3)^\mathsf T/7$。压缩前的残差为 $(2,-4,6)^\mathsf T/7$，长度 $2\sqrt{14}/7$。向量 $w=(1,-2,3)^\mathsf T$ 与两列都正交，单位方向为 $w/\sqrt{14}$，它与右端 $4e_1$ 的内积绝对值为 $4/\sqrt{14}=2\sqrt{14}/7$。正交旋转后的最后一行必平行于该方向（只会差一个符号），故核对了最后一个坐标的读数。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 对修正量的初始从零开始，因此每一步修正均在 $\operatorname{range}(A^\mathsf T)=(\ker A)^\perp$，看不见也改不动 $x_0$ 的 $\ker A$ 分量。若正规残差为零，最终解已是全空间最小二乘解；设其中最小范数解为 $x^\dagger$，写 $x_0=x_{\parallel}+x_{\perp}$，其中 $x_{\perp}\in\ker A$。最终解只能为 $x^\dagger+x_{\perp}$。正交分解给范数平方 $\|x^\dagger\|^2+\|x_{\perp}\|^2$，所以恰在 $x_{\perp}=0$ 时是原问题的最小范数解。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 第一个空间由 $A^\mathsf Tb=(3,1)^\mathsf T$ 张成，令 $x=t(3,1)^\mathsf T$。拟合问题是用 $(9,1)t$ 逼近 $(1,1)$，故 $t=10/82=5/41$，得 $x_1=(15,5)^\mathsf T/41$，数据残差 $(-4,36)^\mathsf T/41$。归一的首列 $w_1=(3,1)^\mathsf T/\sqrt{10}$，所以 $J_1=w_1^\mathsf T\operatorname{diag}(9,1)w_1=41/5$。从 $q_1(z)=1-5z/41$ 读出 $(q_1(9),q_1(1))=(-4,36)/41$，与直接计算相同。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 阈值为 $2\delta=1/5$，零步残差为 $\sqrt{1+\delta^2}>1/5$。第一步空间的候选 $t=1$ 已有残差 $\delta(1-\varepsilon^2)<1/10$，所以真正的第一步也过阈值。由 (17.3)，$0\le t-1\le\varepsilon^2\delta^2=10^{-6}$，$t\varepsilon\delta\le (1+10^{-6})10^{-3}$，故第一步参数误差长度小于 $0.00101$。第二步的参数误差长度为 $\delta/\varepsilon=10$，尽管第二步的数据残差严格更小（为零）。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 固定 $V$ 后，噪声经 $AV$ 的每个左奇异向量方向的倍率为 $s/(s^2+\gamma)$。当且仅当 $s=\sqrt\gamma$，分母的不等式 $s^2+\gamma\ge2s\sqrt\gamma$ 取等；对非零噪声，要让整个向量范数也取等，它应完全落在这些奇异值对应的左奇异子空间中。当 $AV=(1/2)$、$\gamma=1/4$，倍率为 $(1/2)/(1/4+1/4)=1$，恰等于 $1/(2\sqrt\gamma)$。这个验算不要求重新选择方向。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 写 $x=t(2,1)^\mathsf T$，则投影目标为 $2-10t+22t^2$，极小在 $t=5/22$，故 $x_{1,\gamma}=(5/11,5/22)^\mathsf T$、目标值为 $19/22$。全空间正规方程为 $\operatorname{diag}(5,2)x=(2,1)^\mathsf T$，所以 $x_\gamma=(2/5,1/2)^\mathsf T$、目标值 $7/10$。正则化误差平方（即目标值差）为 $19/22-7/10=9/55$。另一方面误差向量为 $(3/55,-3/11)^\mathsf T$，按 (17.5) 计算得 $5(3/55)^2+2(3/11)^2=9/55$，吻合。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 第一步方向为 $a_h=A^\mathsf T b_h=(h,1/2)^\mathsf T$。令 $x=t a_h$，则由二次目标的一阶条件
$$
t(h)=\frac{a_h^\mathsf Ta_h}{a_h^\mathsf T(A^\mathsf TA+I)a_h}
=\frac{h^2+1/4}{2h^2+5/16},\qquad t(0)=4/5.
$$
在 $h=0$ 时解的第一个坐标是零；在 $h\ne0$ 时它是 $h t(h)$，所以
$$
\frac{\|x_{1,\gamma}(b_h)-x_{1,\gamma}(b_0)\|_2}{\|b_h-b_0\|_2}\ge |t(h)|\longrightarrow4/5>1/2 .
$$
这是因方向随数据变化产生的差，和固定子空间的证明并不矛盾。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 更新矩阵是 $\begin{pmatrix}0&2\\2&6\end{pmatrix}$，特征方程 $\lambda^2-6\lambda-4=0$，根为 $3\pm\sqrt{13}$。小根 $\lambda=3-\sqrt{13}$ 在 $(-1,2)$。按 (18.4) 的方向是 $\bigl(1/(-1-\lambda),2/(2-\lambda)\bigr)^\mathsf T$；其第一分量非零，由无残差方程的第一行，归一到第一分量为 $2$ 即得 $(2,\lambda)^\mathsf T$。直接相乘得到 $(2\lambda,4+6\lambda)^\mathsf T=(2\lambda,\lambda^2)^\mathsf T$，与要求吻合。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 旧 $1$ 空间内只有 $z$ 的方向被更新，得到 $1+25\rho$，其余两个 $1$ 不动；第四坐标的 $4$ 也不动。因此重数变化只发生在 $1+25\rho=4$，即 $\rho=3/25$。一组所求特征向量是
$$
(-4,3,0,0)^\mathsf T/5,\quad e_3,\quad
(3,4,0,0)^\mathsf T/5,\quad e_4 .
$$
前两者特征值为 $1$，后两者为 $4$。同组单位向量内积 $(-4)3+3\cdot4=0$，各组其余内积也为零，故这是正交单位基。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 由严格交错 $0<\tau<2$。代入 $f(1+\tau)=0$ 得
$$
\tau=\frac{\varepsilon^2}{1+1/(2-\tau)}
=\varepsilon^2\frac{2-\tau}{3-\tau}.
$$
因 $\tau>0$，右端比例小于 $2/3$，故 $\tau<2\varepsilon^2/3\le2/3$。于是 $2-\tau>4/3$，上式第一种分母小于 $1+3/4=7/4$，给 $\tau>4\varepsilon^2/7$，强于所求弱不等式。上界同时证明 $\tau\to0$，故比例 $(2-\tau)/(3-\tau)$ 趋于 $2/3$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 这里 $f(t)=1-1/t+1/(2-t)$，所以 $f(1/2)=-1/3$、$f(3/4)=7/15$，符号相反，且区间中没有极点。$f(3/5)=1/21$。两极点到区间的最大距离为 $3/4,3/2$，故 $m_{[a,b]}=16/9+4/9=20/9$，小根距 $3/5$ 不超过 $3/140$。另有 $w(3/5)=(-5/3,5/7)^\mathsf T$、$\|w\|_2=5\sqrt{58}/21$，因此归一化残差为 $1/(5\sqrt{29})$。它先保证至少一个特征值与所取标值的距离不超过该数；本例可再排除离 $3/5$ 超过 $7/5$ 的大根，故也能指向小根，但它较导数界宽。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** $-S$ 是在旧谱 $-2,0$ 上做正更新，且两方向均活跃。其根分别在 $(-2,0)$ 与 $(0,2]$；翻回后 $S$ 的小根在 $[-2,0)$，大根在 $(0,2)$。直接用 $S=\begin{pmatrix}-1&-1\\-1&1\end{pmatrix}$ 求特征方程 $\lambda^2-2=0$，得到 $\pm\sqrt2$。改用 $z=(0,1)^\mathsf T$ 且 $\rho=-2$ 时，$S=\operatorname{diag}(0,0)$。零分量意味着旧 $0$ 方向不活跃，不再满足严格交错的非零分量条件。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** $\rho=2,\ s=1$，故 $T_L=(0)$、$T_R=\begin{pmatrix}3&1\\1&5\end{pmatrix}$。其三个旧极点按序为 $0,\,4-\sqrt2,\,4+\sqrt2$。在右块上若某非零特征向量首分量为零，第一行的非零副对角元强迫第二分量也为零，矛盾。左一维权重也非零，于是新根分别在
$$
(0,4-\sqrt2),\quad(4-\sqrt2,4+\sqrt2),\quad
(4+\sqrt2,8+\sqrt2].
$$
旧迹为 $8$；回补增加 $\rho\|v\|_2^2=4$，故新迹为 $12$，与直接加 $2+5+5$ 一样。上界中的 $4$ 也就是这个秩一更新的谱范数。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 此时左块为 $\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$、右块为 $(0)$；在左侧单位零模、左侧单位高频模、右侧原坐标的次序下，接缝 $e_2-e_3$ 的分量分别为 $1/\sqrt2,-1/\sqrt2,-1$。所以零极点总权重平方 $1/2+1=3/2$，极点 $2$ 的权重平方为 $1/2$，和正文相同。活跃根仍为 $1,3$，还有一个留下的零。直接相乘可核对
$$
T(1,1,1)^\mathsf T=0,\quad
T(1,0,-1)^\mathsf T=(1,0,-1)^\mathsf T,\quad
T(1,-2,1)^\mathsf T=3(1,-2,1)^\mathsf T.
$$
这三方向的内积两两为零，对应完整的正交特征基。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 保留 $z'=(3,0)^\mathsf T$，于是 (19.3) 的右端为
$$
\frac2{25}\bigl(\sqrt{9+1/625}+3\bigr)
 <\frac2{25}(3.01+3)=0.4808<\frac12.
$$
不需要假设 $D$ 的谱有间隔。可是 $M=\operatorname{diag}(0,\varepsilon)$ 与 $N=\operatorname{diag}(\varepsilon,0)$ 的距离为 $\varepsilon$，各自的最小特征值仍都是 $0$，对应方向却分别是 $e_1,e_2$。可令 $\varepsilon$ 任意小；如果低谱间隔也一起缩小，绝对扰动小不足以证明单个方向接近。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** $R=\operatorname{diag}(0,-101/5000)$，且 $d=(101/100)^2-1=201/10000$，故可取
$$
h=1-\sqrt{9799/10000}.
$$
当 $c=0$，两范数之和为 $4+201/50=401/50$；当 $c=5/2$ 时变为 $3/2+76/50=151/50$。两个保证值分别是 $101/5000+(401/50)h$ 与 $101/5000+(151/50)h$，约为 $0.10121$、$0.05070$；同样的残差与正交误差，平移后的保证较紧。直接读出真实同编号误差是 $0$ 与 $1/50$，两种保证都保守。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 令 $\widehat Q=(e_1,e_1)$、$\widehat\Lambda=\operatorname{diag}(0,0)$。两列单位且每列均满足 $Te_1=0$，但真实谱还有 $4$。此时 $\widehat Q^\mathsf T\widehat Q=\begin{pmatrix}1&1\\1&1\end{pmatrix}$，故 $I-\widehat Q^\mathsf T\widehat Q$ 的谱为 $-1,1$，谱范数是 $1$，未过正交关。把第二列改为 $e_2$、对应标值改为 $4$，有 $\widehat Q=I$ 及 $R=0$，(19.4) 的误差界为零。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1。** $A(1,1)^{\mathsf T}=3(1,1)^{\mathsf T}$，故主特征值为三。$A(2,1)=(5,4)$，在 $x$ 的两个比值为 $5/2,4$，区间 $[5/2,4]$。下一步 $A(5,4)=(14,13)$，得区间 $[14/5,13/4]$，确实变窄且仍含三。元素最大二、最小一，所以射影收缩上界 $q=1/2$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2。** $Ax=u(v^{\mathsf T}x)$，对正 $x$ 后一个因子严格正，所以一轮后就落在 $[u]$。$Au=(v^{\mathsf T}u)u$，故特征值 $\lambda=v^{\mathsf T}u>0$。除这条线外，矩阵的像没有其他方向；实际射影距离是一轮变零。若 $u,v$ 的坐标不全相等，$a_-/a_+$ 一般小于一，所以 (20.2) 的统一估计会留出并不需要的余量。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3。** 右方向为 $u=(1,1)$，因行和为五；左方向 $w=(2,1)$ 满足 $A^{\mathsf T}w=5w$，共同值为五。对 $x=(1,2)$，$Ax=(6,8)$，比值为 $6,4$，区间 $[4,6]$。左权重 $w_ix_i$ 恰都是二，故 $5=(2\cdot6+2\cdot4)/(2+2)$。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4。** 令 $a=\min_i x_i/u_i,b=\max_i x_i/u_i$。由权重 $u_i$ 加权后的比值均值为 $\sum_i x_i=1$，故 $a\le1\le b$。又 $b/a=e^{d_H(x,u)}\le e^h$，于是 $a\ge b e^{-h}\ge e^{-h}$、$b\le a e^h\le e^h$。因此每个 $|x_i-u_i|\le u_i(e^h-1)$（负偏差最多 $1-e^{-h}\le e^h-1$），加总得 $\|x-u\|_1\le e^h-1$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5。** 用 $(1,1)$ 与 $(1,-1)$ 作基，两个特征值为 $1+\varepsilon$ 与 $1-\varepsilon$。若初始 $x=(a,b)>0$，和归一化后第 $m$ 次的坐标差为
$$
\frac{a-b}{a+b}\left(\frac{1-\varepsilon}{1+\varepsilon}\right)^m.
$$
因此非平衡初值方向误差的精确谱倍率是 $(1-\varepsilon)/(1+\varepsilon)$；(20.2) 的一般射影上界是 $1-\varepsilon$。两者度量不同，不过接近固定线时对数比值与坐标差同阶；这也显示通用上界不必尖锐。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1。** $A(2,1)^{\mathsf T}=2(2,1)^{\mathsf T}$，主正线为 $(2,1)$。起点归一为 $(1/2,1/2)$，一轮为 $(4/5,1/5)$，因为 $A^2=4I$，下轮回到起点。对 $(1,1)$ 两行比值为 $4,1$；对 $(4,1)$ 两行比值为 $1,4$。故区间一直是 $[1,4]$，虽然包含 $\lambda=2$，并不缩成一点。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2。** $A$ 左下和右上皆正但右下为零，平方 $A^2=\begin{pmatrix}2&1\\1&1\end{pmatrix}$ 严格正，所以最小 $k=2$。平方的元素极值为二和一，故 $d_H(A^m x,u)\le2^{-\lfloor m/2\rfloor}d_H(x,u)$。特征方程 $\lambda^2-\lambda-1=0$，正根 $\lambda=(1+\sqrt5)/2$，其正向量可取 $(\lambda,1)$，因为 $\lambda+1=\lambda^2$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3。** 原来的特征值 $2,-2$，平移后的模比是 $|\tau-2|/(\tau+2)$，最小零在 $\tau=2$ 达到。这时 $B=\begin{pmatrix}2&4\\1&2\end{pmatrix}=(2,1)^{\mathsf T}(1,2)$，其像就是主线，正初值的倍率不会为零。另一方面若取很大 $\tau$，该模比反而接近一。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4。** $P^3=I$，$B$ 还缺一批非对角元素，但 $B^2=\tau^2I+2\tau P+P^2$ 三项的支撑共同覆盖所有元素且系数正，故最小阶为二。令 $\omega=e^{2\pi i/3}$，特征值为 $\tau+1,\tau+\omega,\tau+\bar\omega$。模比平方为
$$
\frac{\tau^2-\tau+1}{(\tau+1)^2}=1-\frac{3\tau}{(\tau+1)^2}.
$$
由 $(\tau+1)^2\ge4\tau$ 知在 $\tau=1$ 取最小平方 $1/4$，故最佳模比是 $1/2$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5。** $A+\tau I$ 始终为对角，所有幂也没有非对角项，所以不本原。对 $x_0=(x_1,x_2)>0$，$(A+\tau I)^m x_0=((2+\tau)^m x_1,(1+\tau)^m x_2)$，归一射线趋向边界线 $\mathbb R e_1$，而非严格正线。原矩阵在任意正向量上的行比值恒为二和一，区间 $[1,2]$ 不缩；平移后区间是 $[1+\tau,2+\tau]$，减 $\tau$ 仍不缩。失效的是严格正主线的存在和正射线收敛读数，不是谱半径二的计算。

</div>

## 第二十二章　全最小二乘：最小奇异方向何时给出有限解

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

$C^{\mathsf T}C=\begin{pmatrix}4&2\\2&2\end{pmatrix}$，特征值为 $3\pm\sqrt5$。因此 $\lambda=3-\sqrt5<4=\underline\sigma(A)^2$，解唯一：
$$
x=\frac{2}{4-\lambda}=\frac{\sqrt5-1}{2}.
$$
最小代价是 $\sqrt{3-\sqrt5}$。由（22.2），最佳数据校正为 $-(2x-1,-1)^{\mathsf T}(x,-1)/(1+x^2)$。这里最小代价不是原未改数据上的 $\|Ax-b\|$，而是联合数据校正的范数。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

对标量 $x$，固定后的平方代价为 $(x^2+\gamma^2)/(1+x^2)=1+(\gamma^2-1)/(1+x^2)$。$\gamma<1$ 时分子修正为负，最小值为 $\gamma^2$，唯一在 $x=0$ 取到；$\gamma=1$ 时恒等于一，每个实数都是解；$\gamma>1$ 时始终大于一，但 $x_j=j$ 趋无穷时趋向一。最后一种情形就是最低奇异方向的最后一坐标为零。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

若相容，取一个解并令 $E=0$ 即达到代价零，非负性保证不能再小；任何代价为零的解必须有 $E=0$，故也满足原方程。题给矩阵的方程只要求 $x_1+x_2=2$，所以全部有限解是 $(t,2-t)$，$t\in\mathbb R$，最小改动恒为零。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

$H=\operatorname{diag}(1,4)$、$c=(0,2)^{\mathsf T}$、$d=7/3$。在候选值 $\lambda=1$ 上，$S=\operatorname{diag}(0,3)$，$c$ 在其像内，且
$$
d-1-c^{\mathsf T}S^\dagger c=7/3-1-4/3=0 .
$$
完成平方或者直接将第二、三坐标组成的块写成秩一正半定矩阵，知 $C^{\mathsf T}C-I$ 半正定；第一基向量又在核内，证实最小特征值是一。有限解为 $S^\dagger c+\ker S=\{(t,2/3):t\in\mathbb R\}$。最低特征空间虽含末坐标零的向量，也含末坐标非零的方向，所以不是不取到的情形。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

此时 $H=9,c=3,d=5$，故 $\phi(t)=5-t-9/(9-t)$。有 $\phi(3)=1/2>0,\phi(4)=-4/5<0$，且 $t<9$ 时导数严格负，因而该段有唯一根。乘以 $9-t$ 得 $t^2-14t+36=0$，位于该段的根为 $\lambda=7-\sqrt{13}$。消去首块时 $H-t$ 始终正，所以此根对应最低特征值。系数为 $x=3/(9-\lambda)=3/(2+\sqrt{13})$。

</div>

## 第二十三章　行列缩放、全最小二乘的普通极限与扰动裕量

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

缩放增广阵为 $\operatorname{diag}(\sqrt\alpha,2)$，最小平方代价是 $\min(\alpha,4)$。若 $\alpha<4$，唯一的最低方向沿第一轴，末坐标零，没有有限解；下确界代价 $\sqrt\alpha$ 可由 $|x|\to\infty$ 逼近。若 $\alpha=4$，全平面都是最低特征空间，所有有限系数都达到代价二。若 $\alpha>4$，唯一最低方向是第二轴，归一化给 $x=0$，代价二。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

普通解为 $x_{\rm LS}=1$，残差平方 $r_*^2=4$。当 $\alpha=8$，缩放 Gram 矩阵是 $\begin{pmatrix}8&\sqrt8\\ \sqrt8&5\end{pmatrix}$，迹十三、行列式三十二，故 $\rho_8=(13-\sqrt{41})/2$。移位方程 $(1-\rho_8/8)x_8=1$ 给 $x_8=16/(3+\sqrt{41})$。它介于一与二之间，符合界 $|x_8-1|\le4/(8-4)=1$。一阶极限是 $\alpha(x_\alpha-1)\to4$，因为 $A^{\mathsf T}A=1$ 且 $r_*^2=4$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

缩放数据为 $C'=\begin{pmatrix}1&1\\2&6\end{pmatrix}$，因此 Gram 主块五、交叉项十三、末项三十七。迹四十二、行列式十六，最小特征值为 $21-5\sqrt{17}<5$，是最佳加权平方代价。没有列缩放，系数可直接从 $(5-\lambda)x=13$ 得
$$
x=\frac{13}{5\sqrt{17}-16}.
$$
这里加权范数的平方把第二行计为原平方误差的四倍；否则不是题设的行变换。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

Gram 矩阵为 $\begin{pmatrix}1&t\\ t&4+t^2\end{pmatrix}$。若 $t\ne0$，在 $1$ 处移位后的行列式为 $-t^2<0$，故最小特征值 $\lambda_t<1$。由严格间隔解唯一，且 $x_t=t/(1-\lambda_t)$。特征方程给 $(1-\lambda_t)(4+t^2-\lambda_t)=t^2$，所以 $t x_t=4+t^2-\lambda_t$。由对称矩阵最小 Rayleigh 商的连续性，$\lambda_t\to1$，因此 $t x_t\to3$。代价 $\sqrt{\lambda_t}$ 连续趋向一，但 $t=0$ 时最低方向末坐标为零；有限系数依赖将该坐标除到负一，故可爆大而代价不爆大。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

原最小奇异值分别为 $a=2,s=1$，解 $x=0$。取 $\varepsilon=1/10$，有 $2\varepsilon=1/5<a-s$，所以一切满足该误差界的数据都有唯一有限解。代入（23.3），分母为 $(1-1/5)\cdot3=12/5$，分子为 $(1/10)(2+1+1/10)=31/100$，故
$$
\|\widetilde x-x\|_2\le\frac{31}{240}.
$$

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 固定 $B$ 时，$Z_k=B V_k$，每次参与正交化的列是 $A z_j=AB v_j$。故 (24.1) 化为 $AB V_k=V_{k+1}\overline H_k$，正是固定算子 $AB$ 的 Arnoldi 关系。求小问题后，
$$
                      x_k=x_0+Z_k y_k=x_0+B(V_k y_k).
$$
固定矩阵的线性允许把它提出整串求和；可变 $B_j$ 则必须保留 $Z_k$ 或至少保留每一步原方向的准确重建办法。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 第一步 $v_1=e_1,z_1=e_1+e_2$ 给 $\overline H_1=(1,1)^{\mathsf T}$ 和 $v_2=e_2$。第二步 $z_2=e_1+e_2$，没有第三个方向，且
$$
                  H_2=\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
平方残差为 $(1-y_1-y_2)^2+(y_1+y_2)^2$，当且仅当 $y_1+y_2=1/2$ 取得最小值。系数有一整条直线，不过对每个这样的系数，$Z_2y=(e_1+e_2)/2$。原坐标候选唯一，残差是 $(e_1-e_2)/2$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** $\beta=\sqrt2$，$v_1=(1,1)^{\mathsf T}/\sqrt2$，$z_1=(1/2,1)^{\mathsf T}/\sqrt2$；乘 $A$ 得 $(1,3)^{\mathsf T}/\sqrt2$。投影余量就是 $v_2=(-1,1)^{\mathsf T}/\sqrt2$，故第一列是 $(2,1)^{\mathsf T}$。第二步 $z_2=(-1,1/3)^{\mathsf T}/\sqrt2$、$A z_2=(-2,1)^{\mathsf T}/\sqrt2$，于是
$$
                  H_2=\begin{pmatrix}2&-1/2\\1&3/2\end{pmatrix},\qquad
                  (y_1,y_2)=\frac{\sqrt2}{7}(3,-2).
$$
第二步无第三个方向，但 $H_2$ 非奇异。原候选为 $(1/2,1/3)^{\mathsf T}$，代回恰得 $(1,1)^{\mathsf T}$，所以这次确是幸运停步。第一步的系数为 $2\sqrt2/5$，候选 $(1/5,2/5)^{\mathsf T}$，残差非零。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 第一步在原残差空间里求 $\min_y\|\beta v_1-yw\|_2$。正交投影给 $y=\beta\langle v_1,w\rangle/\|w\|_2^2$，从勾股分解得到题中根式。若已有 $\|v_1-w\|\le\rho$，只用候选 $y=\beta$ 就使残差达到至多 $\beta\rho$；最小二乘的选择不会比它差。不必知道精确的预条件逆才能用这个保证。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 真正的条件是 $r_k\perp A\operatorname{range}Z_k$，即正交于在残差空间中能被消掉的方向。24.3 的第一步残差为 $r_1=(3/5,-1/5)^{\mathsf T}$。它与 $A z_1=(1,3)^{\mathsf T}/\sqrt2$ 的内积为零，而与 $z_1=(1/2,1)^{\mathsf T}/\sqrt2$ 的内积是 $1/(10\sqrt2)\ne0$。即使搜索空间只有一维，两种正交也不同。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 小问题用的是乘积 $1-\epsilon$，所以取 $y=1/(1-\epsilon)$ 时报告残差为零。真残差 $1-y=-\epsilon/(1-\epsilon)$，长度正等于 $\epsilon|y|$，(25.2) 仍取等。误差向量的符号翻转只使真残差转向另一侧，并没有让范数证书变松。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 两份列误差绝对预算之和为 $10^{-3}(3+4)=0.007$，故真残差长度在 $[0,0.009]$。若两列误差正交，则 $E y$ 的范数等于 $10^{-3}\sqrt{3^2+4^2}=0.005$；由同一双向三角不等式，改进区间为 $[0,0.007]$。这里不必再假定 $E y$ 与 $Vg$ 有何夹角；在已经给出的信息下只改进了误差向量自身的界。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** $r=(1/5,0)^{\mathsf T}$，分母为 $2\cdot(2/5)+1=9/5$，故 $\eta_*=1/9$。取 $\Delta A=\operatorname{diag}(2/9,0)$、$\Delta b=(-1/9,0)^{\mathsf T}$。两者的相对预算都恰为 $1/9$，而 $(A+\Delta A)x=((20/9)(2/5),0)^{\mathsf T}=(8/9,0)^{\mathsf T}=b+\Delta b$，确实达到。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** $D=0.0005$。由 (25.4)，下界是 $0.012\sqrt{0.99}-0.0005$，约为 $0.011440$；上界是 $0.012\sqrt{1.01}+0.0005$，约为 $0.012560$。上界低于 $0.013$，故第一容差可以验收。下界已高于 $0.011$，第二容差则确定不合格，不只是「暂未核实」。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 逆矩阵的两行分别是 $(1/2,-1/2)$ 与 $(0,1)$，故 $|y_1|\le3/\sqrt2$、$|y_2|\le3$。令每一项 $\epsilon_j|y_j|$ 至多 $\tau/2$，可取 $\epsilon_1=\tau\sqrt2/6$、$\epsilon_2=\tau/6$，于是两列加起来不超过 $\tau$。若从实际解直接得到更小的 $|y_j|$，可以回算出更紧的间隙，但不能在没有该读数时就把它计入保证。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** $r_0=(b-1)x_0+c\ne0$，故 $x_1=x_0+\beta r_0$ 与 $x_0$ 不同。这两个点的仿射张成就是 $\mathbb R$。残差 $c-(1-b)y$ 在 $y=c/(1-b)$ 处恰为零，所以 $y_1=c/(1-b)$，推进时没有可加的残差，$x_2=y_1$。$\lvert b\rvert<1$ 是基本迭代的压缩条件，不是这里两点混合求根的条件。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** $y_0=x_0=0$，$x_1=\beta e_1$。在第一条仿射线上 $r(te_1)=e_1-te_2$，其最小点 $t=0$，故 $y_1=0$，推进又给 $x_2=\beta e_1$。而 $\mathcal K_2=\mathbb R^2$，故 $g_2=A^{-1}c=-e_2$。$x_1$ 的残差范数为 $\sqrt{1+\beta^2}>1$，不像 $g_1=y_1=0$ 有第一步搜索线上的最小范数 $1$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** $x_1=(1,1)^{\mathsf T}$。令 $y=t(1,1)^{\mathsf T}$，残差平方为 $(1-t)^2+(1-3t)^2$，在 $t=2/5$ 处取最小。所以
$$
 y_1=(2/5,2/5)^{\mathsf T},\qquad
 r(y_1)=(3/5,-1/5)^{\mathsf T},\qquad
 x_2=(1,1/5)^{\mathsf T}.
$$
$x_0=0,x_1,x_2$ 生成整个平面，故 $y_2=A^{-1}c=(1,1/3)^{\mathsf T}$。在第一步附加的 Krylov 方向所给出的 GMRES 近似是 $y_1$，不是 $x_1$ 或 $x_2$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 设 $s_k\ne0$，因 $A$ 可逆，$A s_k\ne0$。沿线的残差平方是一个二次函数，其最优
$$
 t_*=\frac{s_k^{\mathsf T}A s_k}{\|A s_k\|_2^2}
$$
给出 $\|s_k\|_2^2-(s_k^{\mathsf T}A s_k)^2/\|A s_k\|_2^2$。用 $s_k^{\mathsf T}A s_k\ge\gamma\|s_k\|_2^2$ 和 $\|A s_k\|_2\le\|A\|_2\|s_k\|_2$，这一最小值不超过 $(1-\gamma^2/\|A\|_2^2)\|s_k\|_2^2$。下一步 GMRES 还在包含该直线的空间内作最小化，只会进一步降低。若当前残差已为零，结论直接成立。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** $x_1=e_2$；沿 $y=(0,t)^{\mathsf T}$ 的残差为 $(t,1-t)^{\mathsf T}$，所以 $y_1=(0,1/2)^{\mathsf T}$，其残差范数为 $1/\sqrt2$。推进得到 $x_2=(1/2,1)^{\mathsf T}$，映射到 $G(x_2)=(1,1)^{\mathsf T}$，故 $\|r(x_2)\|_2=1/2$。也可用 (26.2) 直接核对 $r(x_2)=B r(y_1)$。残差最小化和映射推进是不同动作，在这个例子中推进还进一步改变了残差的方向和大小。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 两列残差为 $1+\rho,\rho-1$。设 $-1$ 的权重为 $\alpha$，则 $\widehat r=\rho-1+2\alpha=0$ 给 $\alpha=(1-\rho)/2$，$1-\alpha=(1+\rho)/2$。于是 $y=-\alpha+(1-\alpha)=\rho$，而 $z=\alpha G(-1)+(1-\alpha)G(1)=\rho$。由于 $G(y)=\rho^2$，它不等于 $z$；实际残差是 $r(z)=\rho^2-\rho$。故相消发生在残差列上，而不是新点的不动点判据上。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 记 $\alpha_1=t$。目标是
$$
 (3t-1)^2+2\bigl(t^2+(1-t)^2\bigr).
$$
导数为 $6(3t-1)+4(2t-1)=26t-10$，二阶导数为正，故最优 $t=5/13$、$\alpha_2=8/13$，拟合残差为 $3t-1=2/13$。无正则时取 $t=1/3$ 可使拟合残差精确为零；加正则后选择更接近均匀的系数，主动允许一点非零残差以减小系数范数。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** $\omega=\max(4/5,1/2)=4/5$，且由误差关系残差要除以 $1-\rho=1/5$，故保证的误差上界是 $\frac12(4/5)^k$。要求不超过 $10^{-5}$，需要
$$
 k\ge\frac{\log(2\cdot10^{-5})}{\log(4/5)},
$$
取最小整数得 $49$ 步。并非每步都通过候选检查；未通过时退回基本步，理论上只保证以 $4/5$ 的因子缩小残差，所以不能统一用 $1/2$ 计算。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** $y=x$，利用 $\sin(x-t)+\sin(x+t)=2\sin x\cos t$，得到
$$
 G(y)-z=b\sin x(1-\cos t).
$$
绝对值不超过 $|b|t^2/2$，因为 $1-\cos t\le t^2/2$。另一方面 $|G''(x)|=|b\sin x|\le|b|$，所以可取 $L=|b|$。两个等权历史点的平方距离带权和等于 $t^2$，与 (27.6) 的二次项一致。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 历史的映射值是 $0.9,0.95$，故 $z=-3(0.9)+4(0.95)=1.1$，在定义域之外。按规则直接拒绝，不对 $1.1$ 求 $G$。下一点采用 $G(0.9)=0.95$。真实残差从 $0.95-0.9=0.05$ 变为 $G(0.95)-0.95=0.975-0.95=0.025$，恰按压缩因子 $1/2$ 减半。

</div>

## 第二十八章

[返回本章](28_gaussian_randomized_range_and_frobenius_error.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1** 秩至多 $k$ 意味着 $\Sigma_2=0$。由确定性误差式，$\|(I-P)A\|_F^2\le0$，故 $PA=A$，即 $A$ 的每一列都属于 $Y$ 的值域。另一方面 $Y=A\Omega$ 的每一列也都在 $A$ 的值域内，所以两个值域完全相同。$Q^TA$ 此时秩不超过 $k$，截断 SVD 不丢弃任何正奇异值，故 $\widehat A=Q(Q^TA)_k=QQ^TA=A$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2** 代入 $k/(p-1)=10/5=2$ 与 $\tau_k^2=4$，得到平均平方误差上界 $(1+2)\cdot4=12$。记指定的误差范数为 $R$，由 $\mathbb E R^2\le12$，Markov 不等式给
$$
 \mathbb P(R>\sqrt{240})\le\frac{12}{240}=0.05 .
$$
所以以至少 $0.95$ 的概率 $R\le\sqrt{240}$。这是一条保守的保证，不代表通常的误差接近 $\sqrt{240}$，也不把期望平方误差上界当作每一次试验的确定性误差上界。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3** 当 $\ell=k+1$ 时，引理中的投影余维为 $d=\ell-k+1=2$。$\chi_2^2$ 的密度为 $\tfrac12 e^{-x/2}$，其逆的期望为
$$
 \int_0^\infty\frac{e^{-x/2}}{2x}\,dx=\infty
$$
（在零附近对数发散）。因此 $\mathbb E\|\Omega_1^\dagger\|_F^2=\infty$，定理 28.1 中用伪逆控制随机误差的上界可能没有有限期望，不能照搬定理 28.3 的公式。实际投影范数误差始终有 $\|(I-P)A\|_F\le\|A\|_F$，因为 $I-P$ 是收缩投影，所以其期望平方仍有限。本例只是显示所用的分析上界在欠超采样时会失去有效性，不表示算法本身出现无穷误差。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4** 样本向量是 $Y=(\varepsilon,\eta)^T$。取它的单位正交补
$$
 v=\frac{(-\eta,\varepsilon)^T}{\sqrt{\varepsilon^2+\eta^2}},
$$
则 $I-P=vv^T$，残差矩阵秩一，因此谱范数与 Frobenius 范数都等于行向量 $v^TA$ 的 Euclidean 范数。直接计算，
$$
 \|(I-P)A\|_2^2=\|(I-P)A\|_F^2
        =\frac{\eta^2+\varepsilon^2\eta^2}{\varepsilon^2+\eta^2}.
$$
当 $\varepsilon\downarrow0$ 时，误差范数趋于 $1$，而最佳秩一近似的尾奇异值为 $\eta<1$。可见 $\Omega_1=\varepsilon$ 即使一直满行秩，其伪逆 $1/\varepsilon$ 的恶化也可能使测试方向接近完全错失主要值域。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5** 列空间包含在 $Q$ 的任意候选矩阵可写成 $QB$，由 $Q$ 列正交归一，$\operatorname{rank}(QB)=\operatorname{rank}B$。将差分解为 $A-QB=(I-QQ^T)A+Q(Q^TA-B)$，两部分列方向相互正交，故
$$
 \|A-QB\|_F^2=\|(I-QQ^T)A\|_F^2+\|Q^TA-B\|_F^2.
$$
第一项固定，第二项由 $Q^TA$ 的截断 SVD 在秩至多 $k$ 的约束下达到最小，由此得最优性。例如取 $Q=I_2$、$A=\operatorname{diag}(1,2)$、$k=1$。若只保留 $Q$ 的第一列做投影，误差为 $2$；而压缩矩阵就是 $A$，保留其最大奇异值所在第二个方向，误差为 $1$。候选值域包含重要方向并不意味着它们已按重要性顺序排列。

</div>

## 第二十九章

[返回本章](29_randomized_power_iterations_and_gap_bounds.md)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 幂化测试方向为 $Y_q=(1,\eta^{2q+1})^T$。其单位正交补为 $v_q=(-\eta^{2q+1},1)^T/\sqrt{1+\eta^{4q+2}}$。由于残差为 $v_qv_q^T A$，有
$$
 \|(I-P_q)A\|_2^2=\|v_q^T A\|_2^2
       =\frac{\eta^{4q+2}+\eta^2}{1+\eta^{4q+2}} .
$$
当 $q\to\infty$，因 $0<\eta<1$，高次幂趋于零，误差平方趋于 $\eta^2$，即最佳秩一谱误差平方。没有幂迭代时，额外误差来自测试方向的斜置；幂次数增大时，图子空间的尾坐标 $\eta^{2q+1}$ 趋零。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 若 $A=I_n$，则 $(AA^T)^qA=I_n$，故 $Y_q=\Omega$，其值域不随 $q$ 改变。因该值域维数为 $\ell<n$，正交补非零，投影 $I-P_q$ 的谱范数恰为一，所以 $\|(I-P_q)A\|_2=1$ 对所有 $q$ 成立。这已经是严格降秩时能得到的最小谱误差，因为全体奇异值均为一。若 $\Omega_1$ 满行秩以满足定理 29.4 的假设，它给上界 $(1+\|\Omega_2\Omega_1^\dagger\|_2^2)^{1/(4q+2)}$，始终至少为一，且随 $q\to\infty$ 趋近一。上界收紧不代表真实误差需要下降。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** 在给定测试质量下，无间隙谱误差界为 $\sigma_{k+1}10^{1/(4q+2)}$。要使其不超过 $1.1\sigma_{k+1}$（$\sigma_{k+1}>0$ 可以消去），需
$$
 4q+2\ge\frac{\log 10}{\log 1.1},\qquad
 q\ge \frac14\left(\frac{\log10}{\log1.1}-2\right).
$$
因此最小满足该上界要求的整数为 $q=6$；例如 $1.1^{22}<10<1.1^{26}$，排除了 $q=5$ 并核对了 $q=6$。这个次数是从给定的保守上界推得，实际误差可能更早达到目标。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 尾平方和 $\tau_k^2=(n-k)b^2$，而精细式中的两项分别为 $(n-k)b^{4q+2}$ 及 $k a^{-4q}$。因此上界为
$$
 (n-k)b^2+\frac{k(n-k)}{p-1}b^2 \left(\frac ba\right)^{4q}.
$$
此例因两块内部的奇异值分别相同，精细上界与简化谱间隙上界恰好一致。$q$ 每增加一，第二项恰乘 $(b/a)^4<1$；第一项保持不变。它反映了即使近似到最好的秩 $k$ 子空间，其余 $n-k$ 个奇异方向的 Frobenius 误差也仍然存在。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 初始 $Q_0$ 的值域为 $\operatorname{ran}(A\Omega)=\operatorname{ran}Y_0$。若归纳已知 $\operatorname{ran}Q_{j-1}=\operatorname{ran}Y_{j-1}$，则
$$
 \operatorname{ran}W_j=A^T\operatorname{ran}Y_{j-1},
 \qquad
 \operatorname{ran}Q_j=A\operatorname{ran}W_j
                    =AA^T\operatorname{ran}Y_{j-1}
                    =\operatorname{ran}Y_j.
$$
因此在精确算术下，逐步正交化只更换基而不改变目标值域。构造初始 $Q_0$ 需要一次 $A$ 的块乘法；每个后续迭代先做 $A^TQ_{j-1}$，再做 $AW_j$，故总共使用 $q+1$ 次 $A$ 与 $q$ 次 $A^T$，合计 $2q+1$ 次。如果还需要压缩矩阵，可再应用一次 $A^T$ 到 $Q_q$，转置所得 $A^TQ_q$ 即为 $Q_q^T A$。上述计数把一次块乘法作为单位，不把它等同于单根向量的乘法成本。

</div>

## 第三十章

[返回本章](30_gaussian_subspace_embeddings_and_sketch_least_squares.md)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 第 $i$ 个输出分量 $\langle S_{i,:},u\rangle$ 是独立的均值为零、方差为 $\|u\|_2^2/s$ 的高斯变量。因此
$$
 \|Su\|_2^2\ \stackrel{\mathrm d}=\frac{\|u\|_2^2}{s}
           \sum_{i=1}^s Z_i^2,\qquad Z_i\sim N(0,1)\text{ 独立}.
$$
每个 $Z_i^2$ 的期望为一、方差为二，由独立性，
$$
 \mathbb E\|Su\|_2^2=\|u\|_2^2,\qquad
 \operatorname{Var}(\|Su\|_2^2)=\frac{2\|u\|_2^4}{s}.
$$
平方长度是无偏的，但这里并没有声称长度本身是无偏的。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 半径 $a$ 的网点数至多 $(1+2/a)^d$，同时对称误差矩阵的范数至多网点上绝对二次型的最大值除以 $1-2a$。因此只需让每个网点的长度平方误差不超过 $\varepsilon(1-2a)$。由单方向尾界及并集估计，失败概率为
$$
 2(1+2/a)^d\exp\left(-s\varepsilon^2(1-2a)^2/8\right).
$$
使它至多为 $\delta$ 的显式充分条件是
$$
 s\ge \frac{8}{\varepsilon^2(1-2a)^2}
             \left(d\log(1+2/a)+\log(2/\delta)\right).
$$
取 $a=1/4$ 时，$(1-2a)^2=1/4$ 且 $1+2/a=9$，恰好恢复定理的 $32\varepsilon^{-2}(d\log9+\log(2/\delta))$。网更密会增加网点数，但也减轻由网点延到全方向时的误差放大。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 原问题残差 $Ax-b=(x,-1)^T$，其平方范数为 $x^2+1$，在 $x_*=0$ 取得最小值一。但压缩残差为 $S(Ax-b)=x-M$，所以压缩问题在 $\widehat x=M$ 达到零残差。此时原问题的残差范数变成 $\sqrt{1+M^2}$，可随 $|M|\to\infty$ 任意增大。另一方面，对任何原列空间向量 $(t,0)^T$，其压缩为 $t$，长度完全相等。出问题的正是有 $b$ 方向参与的残差空间幾何；在原列空间上保长并不能保证压缩最小二乘解的质量。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 有 $\varepsilon/(1-\varepsilon)=1/9$。代入预测误差界，
$$
 \|A(\widehat x-x_*)\|_2\le\frac29.
$$
利用原残差的正交性，原问题残差范数满足
$$
 \|A\widehat x-b\|_2
 \le 2\sqrt{1+\frac1{81}}=\frac{2\sqrt{82}}9 .
$$
最后系数误差由最小奇异值控制，
$$
 \|\widehat x-x_*\|_2\le\frac{2/9}{0.01}=\frac{200}{9}.
$$
因此即使预测量和残差相对稳定，原矩阵病态方向上的系数误差仍可能得到较宽的统一界。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 由推论中的平方范数上下界，$\varepsilon=1/3$ 时所有奇异值 $\sigma$ 满足
$$
 \sqrt{\frac1{1+\varepsilon}}=\frac{\sqrt3}{2}
       \le \sigma(AR^{-1})\le
       \sqrt{\frac1{1-\varepsilon}}=\sqrt{\frac32}.
$$
于是条件数 $\kappa_2(AR^{-1})\le\sqrt2$。该结论作用于换坐标后的矩阵 $AR^{-1}$，不限制 $R$ 本身的条件数。例如取 $A=\operatorname{diag}(1,\mu)$，$0<\mu<1$，及精确嵌入 $S=I$，则压缩 QR 可取 $R=A$（对角元正）。$AR^{-1}=I$ 的条件数为一，而 $A$ 自身条件数 $1/\mu$ 可任意大。

</div>

## 第三十一章

[返回本章](31_independent_random_residual_estimation_and_confidence.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 设唯一正奇异值为 $\sigma>0$。则 $F^2=\sigma^2$、$V=\sigma^4$，所以 $r_{\mathrm{eff}}=1$，估计量的相对方差为 $2/s$。若有 $r$ 个彼此相等的正奇异值 $\sigma$，则 $F^2=r\sigma^2$、$V=r\sigma^4$，有效数量 $r_{\mathrm{eff}}=r$，相对方差为 $2/(sr)$。因此在相同的总体误差能量和样本数下，能量均摊于较多独立方向时，单个向量探针已经对多方向作了平方和平均；相较于能量集中在一个方向的情况，读数相对方差更小。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** 通用样本数充分条件给
$$
 s\ge\frac8{0.2^2}\log(2/0.05)=200\log40.
$$
右边介于 $737$ 和 $738$ 之间，所以取 $s=738$。若实际平方能量读数为 $10$，则以至少 $0.95$ 的置信覆盖概率报告区间
$$
 F^2\in\left[\frac{10}{1.2},\frac{10}{0.8}\right]
      =\left[\frac{25}{3},\frac{25}{2}\right],\qquad
 F\in\left[\frac5{\sqrt3},\frac5{\sqrt2}\right].
$$
这不把实际读数当作真实平方误差的精确值；覆盖概率是指重复独立抽样时所构造区间具有的保证。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** $s=4$、$\delta=1/16$ 给 $\delta^{1/s}=1/2$，因此 $a=\tfrac12\sqrt{\pi/2}$。以至少 $15/16$ 的概率，
$$
 \|E\|_2\le 2\sqrt{\frac2\pi}\max_{1\le j\le4}\|Eg_j\|_2 .
$$
同时对每个非零探针，算子范数定义给 $\|Eg_j\|_2/\|g_j\|_2\le\|E\|_2$，在已观察的四个比值中取最大者即得到确定性的下界。两边合起来就是一个覆盖概率至少 $15/16$ 的谱范数区间。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 在原探针的张成空间的正交补中选单位向量 $v$，并选单位输出向量 $u$，构造 $E=uv^T$。它只有一个正奇异值一，其余全零，因此 $\|E\|_2=\|E\|_F=1$。原探针均满足 $v^Tg_j=0$，故用它们读出的误差全部为零；这种构造在查看探针后才确定 $E$，违反了独立性条件。若接下来使用与原探针和候选矩阵独立的一批新高斯探针 $g_j'$，条件在于已经确定的 $u,v$ 时，每个 $v^Tg'_j$ 都是标准一维高斯。因此
$$
 \mathbb E\left[\frac1s\sum_{j=1}^s\|Eg'_j\|_2^2
                 \ \middle|\ E,\text{原探针}\right]=1=\|E\|_F^2 .
$$
再取全期望亦为一，新的独立抽样恢复了所要求的无偏性。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 对第 $j$ 次检查，给平方残差区间和谱上界分别分配失败预算 $\delta_j=\delta/2^{j+1}$。每轮使用与过去信息独立的新探针（一轮内两种检查可以共用独立于候选的那批探针，并不要求两个结果之间独立）。由命题 31.4 的条件概率控制，加上并集界，出现任何一条失败结论的概率至多
$$
 \sum_{j=1}^\infty 2\,\frac{\delta}{2^{j+1}}=\delta .
$$
故在概率至少 $1-\delta$ 的同一个成功事件上，所有实际进行的检查都满足各自保证。在此事件上，无论按什么依赖过去读数的规则选择停止时刻，只要该时刻的候选已用新探针正式检查，接受它便不可能违反对应的保证。因此并非必须提前固定迭代轮数；关键是每轮按新抽样条件化并维持总预算。

</div>

## 第三十二章

[返回本章](32_row_leverage_sampling_and_gram_concentration.md)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 由两列标准正交向量得到
$$
 P=\begin{pmatrix}1/2&1/2&0\\1/2&1/2&0\\0&0&1\end{pmatrix}.
$$
其对角元就是杠杆分数 $(1/2,1/2,1)$，所以精确杠杆概率为 $(1/4,1/4,1/2)$。按行范数平方抽样则给 $(1,1,\eta^2)/(2+\eta^2)$。独立抽取 $s$ 次时第三行一次也没出现的概率为
$$
 \left(1-\frac{\eta^2}{2+\eta^2}\right)^s
 =\left(\frac{2}{2+\eta^2}\right)^s.
$$
当 $\eta\downarrow0$ 且样本数固定时，该概率趋于一。对精确杠杆概率则始终为 $2^{-s}$，这说明基底尺度小不等同于列空间贡献小。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 两个杠杆分数都为一。第一种权重的 $R=2$，命题 32.2 给
$$
 \mathbb E\|G-I_2\|_F^2=(2+2-2)/s=2/s.
$$
而第二种权重的 $R=4$，其均方误差为
$$
 (4+4/3-2)/s=\frac{10}{3s}.
$$
所以要达到同一均方误差上限，第二种权重的充分样本数（未取整前）为第一种的 $5/3$ 倍。若以定理 32.3 的谱集中充分条件为准，样本上界参数中的 $R$ 则增加到两倍。这两种误差尺度的影响不必相同。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 因为 $\sum_i\ell_i=d$，最大分数至少为 $d/m$；又有每个 $\ell_i\le1$，故 $1\le\mu\le m/d$。均匀概率下
$$
 R=m\max_i\ell_i=\mu d.
$$
由定理 32.3，取
$$
 s\ge3\mu d\varepsilon^{-2}\log(2d/\delta)
$$
即可。若精确以杠杆分数抽样，则 $R=d$，对应的充分样本量为 $3d\varepsilon^{-2}\log(2d/\delta)$。可见均匀抽样相对这一保证多出相干性因子 $\mu$；当所有行杠杆分数相等时两种抽样恰为同一种方案。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 对任意标量 $x$，$\|Ax\|_2^2=2x^2=\|SAx\|_2^2$，所以长度保持完全精确。原目标函数为
$$
 \|Ax-b\|_2^2=(x-1)^2+(x+1)^2=2x^2+2.
$$
原极小点为 $x_*=0$，其原残差范数为 $\sqrt2$。压缩目标为 $2(x-1)^2$，极小点是 $\widehat x=1$；它在原目标中的残差为 $A\widehat x-b=(0,2)^T$，范数为二。虽然列空间没有损失，压缩却只保留了右端项的一部分，两个不同的最优点因此出现。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 这里 $p_i=1/d$，而 $G$ 是对角矩阵，第 $i$ 个对角元为 $dN_i/s$，其中 $N_i$ 是指标 $i$ 出现的次数。若 $1\le s<d$，至少一个指标没出现，于是 $G$ 有零特征值，$\|G-I_d\|_2\ge1$。即使样本量更大，遗漏任一事先指定的方向（例如第一列）的概率仍为 $(1-1/d)^s$。对任何 $0<\varepsilon<1$，这种遗漏必导致谱界失败。所以
$$
 \mathbb P(\|G-I_d\|_2>\varepsilon)\ge(1-1/d)^s.
$$
若想让失败概率至多 $\delta$，必要条件是 $(1-1/d)^s\le\delta$，即
$$
 s\ge\frac{\log\delta}{\log(1-1/d)} .
$$
两个对数均负，除以负分母时不等号反向。这里并不声称该样本量足以避免所有可能的错误；只看一个遗漏事件就已经得到必要下界，还需要控制其他方向及被重复采样的次数。

</div>

## 第三十三章

[返回本章](33_ridge_leverage_and_regularized_spectral_approximation.md)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 有 $H=\operatorname{diag}(10,2,1)$。因此
$$
 B=\operatorname{diag}(9/10,1/2,0),\quad
 \tau=(9/10,1/2,0),\quad d_\lambda=7/5 .
$$
精确岭杠杆抽样概率为 $(9/14,5/14,0)$。不加正则的列空间为前两个坐标方向，杠杆分数是 $(1,1,0)$，精确概率是 $(1/2,1/2,0)$。这一正则化尺度使较大奇异值对应的第一行具有相对更高的抽样概率。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 直接求特征值平方和，得
$$
 \operatorname{tr}B^2=(9/10)^2+(1/2)^2=53/50.
$$
故最优均方误差由命题 33.2 给出
$$
 \mathbb E\|\widehat B-B\|_F^2
 =\frac{(7/5)^2-53/50}{s}=\frac{9}{10s}.
$$
如果原矩阵秩为一，$B$ 只有一个非零特征值 $d_\lambda$，故 $\operatorname{tr}B^2=d_\lambda^2$，代入精确式得到零均方误差。非负误差量期望为零意味着 $\widehat B=B$ 几乎必然。也可以从构造看出所有非零 $v_i$ 指向同一条直线，而 $p_i=\|v_i\|_2^2/d_\lambda$ 正好使各次秩一矩阵贡献相同。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 原正则化矩阵为 $H=\operatorname{diag}(101,1.01)$，而近似矩阵是 $\widehat H=\operatorname{diag}(101,1)$。故
$$
 E=H^{-1/2}(\widehat H-H)H^{-1/2}
 =\operatorname{diag}(0,-1/101).
$$
它的谱范数 $1/101$ 小于 $0.01$。相反，无正则时原 Gram 数据项是 $\operatorname{diag}(100,0.01)$，而近似项完全失去了第二个方向。对第二个坐标单位向量，原平方长度为 $0.01$，近似平方长度为零，相对误差为一。两种结果没有冲突，误差是针对不同二次型计算的。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 两个解满足 $x_\lambda=c/h$ 与 $\widehat x=c/((1-\varepsilon)h)$，因而
$$
 \|\widehat x-x_\lambda\|_H
 =\sqrt h\left|\frac{\varepsilon}{1-\varepsilon}\frac ch\right|
 =\frac{\varepsilon}{1-\varepsilon}\|x_\lambda\|_H .
$$
右端项误差为零，所以取等。为保证正则项没有被改变，选 $0<\lambda<(1-\varepsilon)h$，定义原平方数据项为 $h-\lambda>0$、近似平方数据项为 $(1-\varepsilon)h-\lambda>0$，则两者分别加上 $\lambda$ 后就是所要求的矩阵。这个构造确实可以在两行一列实矩阵中实现：选 $0<a_1^2<(1-\varepsilon)h-\lambda$，其余平方 $a_2^2=h-\lambda-a_1^2>0$，选 $p_1=a_1^2/((1-\varepsilon)h-\lambda)\in(0,1)$。于是抽到第一行时的重标度平方为所要求的近似数据项。独立保留原右端项 $c$ 即可得到上述取等情形。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 近似概率给 $R\le d_\lambda/\beta=20$。将定理 33.3 的概率前置因子改为 $2d$（限制到行空间），所需充分样本界为
$$
 s\ge\frac{8\cdot20}{3(1/4)^2}\log(200/0.01)
   =\frac{2560}{3}\log 20000.
$$
计算后向上取整得到 $s=8451$。若使用精确无正则杠杆权重，定理 32.3 给
$$
 s\ge\frac{3\cdot100}{(1/4)^2}\log20000
 =4800\log20000,
$$
向上取整为 $47537$。两种充分界不是同一个目标：后一种保持原矩阵所有非零奇异方向上的相对长度，前一种保持正则化后的二次型，允许对原本被正则化掩盖的弱方向有更大的相对数据误差。不能将数值的比例直接看作两个算法解决同一无正则问题的实际加速倍数。

</div>

## 第三十四章

[返回本章](34_nystrom_psd_approximation_and_schur_complements.md)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** 令 $\mathbf1=(1,1,1)^T$，则 $K=\mathbf1\mathbf1^T+e_3e_3^T$，故 $K$ 半正定。选前两列后
$$
 W=\begin{pmatrix}1&1\\1&1\end{pmatrix},\qquad
 C=\begin{pmatrix}1&1\\1&1\\1&1\end{pmatrix}.
$$
$W$ 沿 $(1,1)^T$ 有特征值二，另一特征值为零。所以 $W^\dagger=W/4$。代入求得
$$
 N_J=\mathbf1\mathbf1^T,\qquad R_J=e_3e_3^T .
$$
所选列只有一个独立方向，$N_J$ 的秩为一，剩余的一个未被选取的独立方向让残差也具有秩一。$W$ 奇异并不意味着应当放弃这次近似，只需要正确保留其非零特征方向。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 这里 $W=(2)$、$C=(2,1)^T$，所以
$$
 N_J=\begin{pmatrix}2&1\\1&1/2\end{pmatrix},
 \qquad K-N_J=\begin{pmatrix}0&0\\0&3/2\end{pmatrix}.
$$
可直接取 $M=K$，它半正定且当然插值第一列，而 $M-N_J$ 半正定且非零，故在 Loewner 序意义下严格大于 $N_J$。另一方面，令 $\widetilde M=N_J/2$，则 $0\preceq\widetilde M\preceq N_J\preceq K$，且它的像空间恰为 $C$ 的张成空间，但第一列仅为原第一列的一半，不构成精确插值。因此两种极值的可行域不同。注意任何精确插值的 $M$ 都不能使 $M-N_J$ 严格正定，因为其第一列与第一行必为零。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** 写 $F=K^{1/2}E$，$P$ 投影到 $\operatorname{ran}F$。原残差满足
$$
 (R_J)_{ii}=\|(I-P)K^{1/2}e_i\|_2^2.
$$
故此对角元为零，恰好等价于新平方根列已处于原平方根列空间中。这时扩大指标集合并不改变投影，因而保持同一个 Nyström 矩阵。若其不为零，新增正交投影方向在 $\operatorname{ran}K^{1/2}$ 内（平方根列空间及新列均在此空间内）。该空间上的 $K^{1/2}$ 单射，所以新方向对应的投影增量合同变换后不为零，近似严格改变。

最后，由 $K^{1/2}$ 在 $\operatorname{ran}K^{1/2}$ 上单射，$K^{1/2}e_i\in\operatorname{ran}F$ 当且仅当
$$
 Ke_i\in\operatorname{ran}(K^{1/2}F)=\operatorname{ran}(KE).
$$
这正是原第 $i$ 列已在所选原始列张成空间中的条件。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 选择第一列得到 $N_J=\operatorname{diag}(4,0,0)$、$R_J=\operatorname{diag}(0,1,1/2)$。因此
$$
 H=\operatorname{diag}(17/4,5/4,3/4),\quad
 M=\operatorname{diag}(17/4,1/4,1/4).
$$
预处理后的矩阵为
$$
 M^{-1/2}HM^{-1/2}=\operatorname{diag}(1,5,3).
$$
实际谱条件数是五。定理 34.4 的迹证书为
$$
 1+\frac{\operatorname{tr}R_J}{\lambda}
 =1+\frac{3/2}{1/4}=7,
$$
仍是可靠上界而比实际值保守。若进一步知道 $\|R_J\|_2=1$，该定理的谱范数版本恰好给出五。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 单列情况下 $L=u$、$L^TL=\|u\|_2^2$，代入公式得
$$
 M^{-1}y=\frac1\lambda
       \left(y-\frac{u^Ty}{\lambda+\|u\|_2^2}u\right).
$$
若 $y\perp u$，第二项为零，故 $M^{-1}y=y/\lambda$。若 $y=cu$，则
$$
 M^{-1}y=\frac{cu}{\lambda+\|u\|_2^2}.
$$
因此低秩因子增加的是其像空间方向上的正特征值；正则项保证其他所有方向仍有特征值 $\lambda>0$，即使低秩矩阵本身奇异，预处理器也没有不可逆方向。反过来，如果 $\lambda$ 过小，残差相对尺度可能很大，实际预处理的改善仍需检查。

</div>

## 第三十五章

[返回本章](35_pivoted_cholesky_and_random_trace_decay.md)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 原矩阵的顺序主子式为 $2,3,4$，所以严格正定。选择第一列时
$$
 w_1=(\sqrt2,1/\sqrt2,0)^T,\qquad
 R_1=\begin{pmatrix}0&0&0\\0&3/2&1\\0&1&2\end{pmatrix}.
$$
此时第二个对角元 $3/2>0$，故可选第二列，得到
$$
 w_2=(0,\sqrt{3/2},\sqrt{2/3})^T,\qquad
 R_2=\operatorname{diag}(0,0,4/3).
$$
三个阶段的迹依次为 $6,7/2,4/3$。第一次下降为 $5/2$，等于 $\|w_1\|_2^2=2+1/2$；第二次下降为 $13/6$，等于 $\|w_2\|_2^2=3/2+2/3$。剩余矩阵为秩一，再选第三列将使其完全为零，这和前两步各减少一个秩的结构一致。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 残差迹为四，所以三个指标的概率为 $(3/4,1/4,0)$。选择第一列后得到 $\operatorname{diag}(0,1,0)$，选择第二列后得到 $\operatorname{diag}(3,0,0)$。因此下一步的期望迹是
$$
 \frac34\cdot1+\frac14\cdot3=\frac32.
$$
一般公式给 $t-\operatorname{tr}R^2/t=4-(9+1)/4=3/2$，二者一致。矩阵的条件期望也可直接求得 $(3/4)\operatorname{diag}(0,1,0)+(1/4)\operatorname{diag}(3,0,0)=\operatorname{diag}(3/4,3/4,0)$，等于 $R-R^2/4$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** 因为 $P^2=P$，$R^2=\alpha R$。对于任何正对角元，
$$
 \frac{(R^2)_{ii}}{R_{ii}}=\alpha .
$$
故迹下降为 $\alpha$，而原迹为 $\alpha d$，相对下降为 $1/d$。更进一步，取 $q=Pe_i/\sqrt{P_{ii}}$，这个单位向量属于 $\operatorname{ran}P$。更新矩阵就是
$$
 R'=\alpha(P-qq^T),
$$
其中 $P-qq^T$ 是秩 $d-1$ 的正交投影。于是同一结构被逐步保持，每一步都使迹减少 $\alpha$，直到 $d$ 个正主元后残差为零。这也说明对投影倍数这一特殊类别，虽不同主元的概率可能不同，但每一步的迹下降完全不随机。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** 给定参数使 $2\tau=4$、$t_0-2\tau=16$。定理的迹上界为
$$
 t_k\le4+16(3/4)^k .
$$
确保右边不超过五，需要 $(3/4)^k\le1/16$，即
$$
 k\ge\frac{\log(1/16)}{\log(3/4)}\approx9.64.
$$
所以由这一充分条件可取十步，而九步的这条上界尚未达到目标。实际运行可以更快。如果原矩阵实际秩小于十，在精确算术下正主元消去会更早达到零残差；按约定此后残差仍为零，故无需强行进行没有正主元的更新。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 因为 $R_k\succeq0$，$\|R_k\|_2\le\operatorname{tr}R_k$。若 $a>0$，应用 Markov 不等式，
$$
 \mathbb P\bigl(\|R_k\|_2>a/\delta\bigr)
 \le\mathbb P\bigl(\operatorname{tr}R_k>a/\delta\bigr)\le\delta .
$$
若 $a=0$，非负随机迹的期望为零意味着 $R_k=0$ 几乎必然。若已经取得该次运行残差的真实对角元 $d_i$，则有确定性的界
$$
 \|R_k\|_2\le\operatorname{tr}R_k=\sum_i d_i.
$$
它不依赖概率模型或失败概率；检查到这一确定性上界达到目标后即可停止。在浮点运算中，必须对残差对角元的计算误差作相应核验，不能仅依赖理想精确算术下的非负性。

</div>

## 第三十六章

[返回本章](36_maximum_volume_cross_interpolation.md)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 一阶子块的体积就是对应元素绝对值，最大值为六，位置在第一行第三列。故
$$
 W=(6),\quad C=(6,3,-3)^T,\quad R=(2,4,6),
$$
以及
$$
 X=(1,1/2,-1/2)^T,\quad Z=(1/3,2/3,1).
$$
两组插值系数的绝对值都至多为一。计算外积得到
$$
 XWZ=\begin{pmatrix}2&4&6\\1&2&3\\-1&-2&-3\end{pmatrix}
 =A.
$$
原矩阵只有一个线性独立的列方向，所以也可以由命题 36.1 直接看出这一阶交叉分解必为精确分解。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 选左上角的元素二（也达到最大体积），得到
$$
 \widehat A=
 \begin{pmatrix}2\\1\end{pmatrix}
 \frac12(2,1)=\begin{pmatrix}2&1\\1&1/2\end{pmatrix},
 \qquad A-\widehat A=\operatorname{diag}(0,3/2).
$$
故残差秩为一，逐元素误差为 $3/2$。原矩阵的特征值三和一均为正，亦为奇异值，因而 $\sigma_2(A)=1$。定理 36.3 的上界是 $(1+1)\sigma_2(A)=2$，大于实际的 $3/2$。选定的行列均被精确重构，但秩二矩阵的全部元素无法用这一阶交叉分解精确恢复。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 初始子块只有 $W=(1)$。仅换行得到元素零，仅换列也得到元素零。二者都不能增大体积；若同时替换行列，则选到元素 $M$，才是全局最大体积。此时 $C=(1,0)^T$、$R=(1,0)$，两个插值系数分别是 $(1,0)^T$ 与 $(1,0)$，都不超过一，而
$$
 \widehat A=\operatorname{diag}(1,0),\quad A-\widehat A=\operatorname{diag}(0,M).
$$
原矩阵的第二奇异值为一，当 $M>2$ 时，这种选择的误差 $M$ 已超过全局最大体积情形的界 $2\sigma_2(A)=2$。它不构成定理的反例，因为 $W$ 并不满足 $\gamma=1$ 的全局前提；它实际满足 $\gamma=M$ 的近最大体积保证。这个例子也说明仅凭局部交换系数都不超过一，不能推断全局误差逼近最佳低秩误差。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 至少一半体积给出 $\gamma=2$。从插值系数的块估计，
$$
 \|X\|_2\le\sqrt{1+4\cdot3(8-3)}=\sqrt{61},\qquad
 \|Z\|_2\le\sqrt{1+4\cdot3(12-3)}=\sqrt{109}.
$$
逐元素误差界是 $2(3+1)\sigma_4(A)=8\sigma_4(A)$。当第四奇异值为 $0.01$ 时得到 $0.08$。若还需要 Frobenius 界，可利用只有未选行列间的误差可能非零，其项数最多为 $(8-3)(12-3)=45$，故该范数至多为 $0.08\sqrt{45}$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 对角矩阵的非零行列式要求选定的两个行指标等于两个列指标且都为非零对角元所在位置。故只有选前两行前两列时有非零体积 $\epsilon$。此时 $\operatorname{rank}A=2$，命题 36.1 给 $\widehat A=A$，误差全零。插值系数为
$$
 X=\begin{pmatrix}1&0\\0&1\\0&0\end{pmatrix},\qquad Z=X^T.
$$
它们的谱范数均为一，但 $W=\operatorname{diag}(1,\epsilon)$ 的谱条件数是 $1/\epsilon$。当 $\epsilon\downarrow0$，条件数及逆矩阵范数均发散，而系数范数保持为一、交叉分解的精确算术误差始终为零。因此最大体积原理控制的是相对于该矩阵的选块质量，不是对小主块的绝对最小奇异值下限。

</div>

## 第三十七章

[返回本章](37_cur_optimal_core_and_two_sided_projection.md)

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** 插值核心与最优核心分别为 $1/2$ 与 $14/25$。对应近似矩阵为
$$
 \widehat A_I=\frac12\begin{pmatrix}4&2\\2&1\end{pmatrix},
 \qquad \widehat A_*=\frac{14}{25}\begin{pmatrix}4&2\\2&1\end{pmatrix}.
$$
因为插值仅留下右下角的误差 $3/2$，所以 $\|A-\widehat A_I\|_F^2=9/4$。最优矩阵是 Frobenius 正交投影，故
$$
 \|A-\widehat A_*\|_F^2=\|A\|_F^2-\|\widehat A_*\|_F^2
 =10-\frac{196}{25}=\frac{54}{25}.
$$
两个核心相差 $14/25-1/2=3/50$，外积 $CR$ 的 Frobenius 范数平方为 $25$，所以
$$
 \|\widehat A_*-\widehat A_I\|_F^2
 =25(3/50)^2=\frac9{100}=\frac94-\frac{54}{25}.
$$
恰好等于插值型近似相对全局 Frobenius 最优矩阵的多余误差平方。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 第一种选法给 $P=\operatorname{diag}(1,1,0)$、$Q=\operatorname{diag}(1,0,1)$，故 $PAQ=\operatorname{diag}(3,0,0)$。列侧单独损失对角元一，行侧单独损失对角元二，两个方向不同。因此
$$
 e_C^2=1,\quad e_R^2=4,\quad e_\cap^2=0,\quad e_*^2=5.
$$
这实现了命题的误差上界。第二种选法让 $Q=P$，故 $PAQ=\operatorname{diag}(3,2,0)$。列侧与行侧都只损失最后的对角元一，所以
$$
 e_C^2=e_R^2=e_\cap^2=e_*^2=1.
$$
这里实现下界。若直接把两种单侧误差平方相加，第二个例子就把同一损失重复计算了两次；精确的双侧公式通过减去共同损失避免这种问题。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** 写 $\mathbf1=(1,1)^T$，则 $C=R=A=\mathbf1\mathbf1^T$。其列、行两个空间都是 $\operatorname{span}\mathbf1$，故 $PAQ=A$。对任意 $2\times2$ 核心 $U$，
$$
 CUR=(\mathbf1^TU\mathbf1)\mathbf1\mathbf1^T.
$$
从而全部最优核心恰为四个元素之和为一的矩阵。Cauchy–Schwarz 给
$$
 1=(\mathbf1^TU\mathbf1)^2\le4\|U\|_F^2,
$$
等号当且仅当四个元素都相等。因此范数最小的核心是 $U_*=(1/4)\mathbf1\mathbf1^T$、$\|U_*\|_F=1/2$。与伪逆公式一致，因为 $A^\dagger=A/4$，所以 $C^\dagger A R^\dagger=A^3/16=A/4$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** 对任意标量 $x$，有 $\|S(e_1x)\|_2^2=x^2=\|e_1x\|_2^2$；同样成立于右侧 $T$。于是 $B=D=(1)$，两个核心基均被压缩精确保长。但是
$$
 Z_*=e_1^TAe_1=1,\qquad
 SAT^T=(1,1)\begin{pmatrix}1&0\\0&1\end{pmatrix}(1,1)^T=2.
$$
压缩问题的目标是 $(2-Z)^2$，故 $\widehat Z=2$。原残差 $E=\operatorname{diag}(0,1)$，而 $B^TSET^TD=1$。在定理 37.3 中，分母恰为一，分子也为一，故该界精确达到 $|\widehat Z-Z_*|=1$。原残差在两个子空间以外，但经过双侧压缩混入核心方向，因此长度保持本身不足以解决残差耦合问题。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** 分母下界为 $0.8\cdot0.9=0.72$。若将耦合量记为 $g=\|B^TSET^TD\|_F$，则定理 37.3 给
$$
 \|\widehat Z-Z_*\|_F\le g/0.72 .
$$
由命题 37.2 的正交误差关系，总重构误差平方等于 $4+\|\widehat Z-Z_*\|_F^2$，因而不超过 $4+(g/0.72)^2$。希望这个充分上界不超过五，需要 $(g/0.72)^2\le1$，即 $g\le0.72$。这不是说超过该耦合值一定失败，而是只用题设的分母下界时，该预算就已足以保证目标。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** 第一列的范数为 $\sqrt5$，取 $q_1=(2,1)^T/\sqrt5$、$q_2=(-1,2)^T/\sqrt5$，于是
$$
 Q=\frac1{\sqrt5}\begin{bmatrix}2&-1\\1&2\end{bmatrix},
 \qquad R=Q^TA=
 \frac1{\sqrt5}\begin{bmatrix}5&4\\0&3\end{bmatrix}.
$$
$R$ 的对角为正。交换因子得到
$$
 A_1=RQ=\frac15\begin{bmatrix}14&3\\3&6\end{bmatrix}.
$$
迹为四，行列式为 $(14\cdot6-9)/25=3$，与 $A$ 一致。非对角元素由一降为 $3/5$，且第一个对角值更接近主特征值三。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 由定理 38.1，$S_{k,1}$ 由 $A^ke_1$ 张成：
$$
 A^ke_1=\frac{4^kv_1+v_2}{\sqrt2}.
$$
所以其与主方向的夹角正切为 $4^{-k}$。图坐标在一维情形恰为该值，因此投影距离由引理 38.3 得到
$$
 \frac{4^{-k}}{\sqrt{1+4^{-2k}}}.
$$
它趋于零，且至多为 $4^{-k}$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 因 $A$ 本来就是正对角上三角矩阵，正对角 QR 为 $Q=I,R=A$，每次交换仍得 $A$。按降序选特征基 $v_1=e_2,v_2=e_1$，则在 $j=1$ 时
$$
 W_1=v_1^Te_1=e_2^Te_1=0.
$$
虽然最大特征值与另一个特征值之间有严格间隙，但初始第一列对主特征空间的投影为零，因而不能直接使用有序收敛定理。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 在 $j=2$ 时 $\Lambda_1=5I_2$，$\Lambda_2=2$。若 $W_1$ 可逆，命题 38.2 给出
$$
 G_{k,2}=(2/5)^kW_2W_1^{-1}.
$$
于是投影距离趋于零，二维子空间趋于 $\ker(A-5I)$。但该空间上的算子是五倍单位阵，任意正交基都是同一特征值的特征基，因此谱间隙只区分二维空间和其外方向。它不能区分空间内部两根单独的特征方向；更不能据此指明某个预先选定的特征基。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 定理 38.4 的上界为
$$
 2\cdot5\cdot3\,(1/2)^k=30\cdot2^{-k}.
$$
若希望上界不超过 $0.01$，就须 $2^k\ge3000$。因 $2^{11}=2048<3000$ 而 $2^{12}=4096\ge3000$，最小认证步数为十二。这个数是保证，而不一定是特定矩阵实际达到该误差所需的最小步数。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 多项式为 $p_2(t)=t(t-2)$，其三个值依次为
$$
 p_2(5)=15,\qquad p_2(4)=8,\qquad p_2(1)=-1 .
$$
欲提取第一特征方向时，分子是 $\max(8,1)=8$，分母是十五，比值为 $8/15$；欲提取前二维空间时，分子是一，分母为 $\min(15,8)=8$，比值为 $1/8$。注意最后一个多项式值为负，但子空间界使用绝对值。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** $T-\mu I$ 的两列都为 $(1,1)^T$，所以取
$$
 Q=\frac1{\sqrt2}\begin{bmatrix}1&-1\\1&1\end{bmatrix},
 \qquad
 R=\begin{bmatrix}\sqrt2&\sqrt2\\0&0\end{bmatrix}.
$$
直接相乘可验证 $QR=T-I$，而
$$
 RQ+I=\begin{bmatrix}2&0\\0&0\end{bmatrix}+I
 =\begin{bmatrix}3&0\\0&1\end{bmatrix}.
$$
精确移位一成为孤立的末尾对角值，另一特征值三也随之完全分离。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 写 $(T-\lambda I)x=0$。第一行给出 $b_1x_2=(\lambda-a_1)x_1$；第 $i$ 行（$1<i<d$）给出
$$
 x_{i+1}=\frac{(\lambda-a_i)x_i-b_{i-1}x_{i-1}}{b_i}.
$$
分母均非零，故给定 $x_1$ 就决定全部分量。若 $x_1=0$，递推给出全部分量为零。因此非零特征向量必有非零第一分量，每个特征空间至多一维。作为特征值必有非零特征向量，故恰一维。实对称矩阵可正交对角化，几何重数等于代数重数，所以代数重数也是一。$d=1$ 的情形直接成立。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 分离前后按非降顺序排列的第 $i$ 个特征值之差不超过 $|b|=0.003$，这是所有有序特征值共同的绝对误差保证。同时由残差界，至少有一个原特征值落在
$$
 [2-0.003,2+0.003]=[1.997,2.003].
$$
该区间可能含多个原特征值；若未给定额外谱间隙，不能凭这两条数据断定其中某个特征向量的唯一性或准确方向。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 由于初始两个特征坐标的绝对值相等，固定移位后夹角正切就是滤波比的 $k$ 次幂。无移位时为 $4^{-k}$，要求 $4^k\ge10^5$。$4^8=65536$ 而 $4^9=262144$，故需要九步。移位 $0.9$ 时为 $31^{-k}$，要求 $31^k\ge10^5$。$31^3=29791$ 而 $31^4=923521$，故需要四步。这个比较在精确算术及题给初始坐标下成立，不能代替有限精度误差分析。

</div>

## 第四十章

[回到本章习题](40_lanczos_gauss_radau_inverse_quadratic_bounds.md#习题)

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** $T_1=(2),\beta_1=1$，故 $d_a=1/2+1/(2-1/2)=7/6$，补末矩阵为
$$
 J_1^{(a)}=\begin{pmatrix}2&1\\1&7/6\end{pmatrix}.
$$
真正的 $A^{-1}$ 的首对角元为 $2/3$，而补末矩阵逆的首对角元为 $(7/6)/(2\cdot7/6-1)=7/8$。所以得到 $1/2\le2/3\le7/8$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** $d_a=a+1/(2-a)$，在 $a\downarrow0$ 时趋于 $1/2$。二阶逆的首对角元为 $d_a/(2d_a-1)$。对每个正 $a$，分母严格正；但当 $a\downarrow0$ 时，它趋零而分子趋于 $1/2$，故上界发散。这表现的是读数包围需要信息充足的谱下限，而不是原逆矩阵随这个外部参数变坏。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 设 $e=A^{-1}b-x_k=A^{-1}r_k$。Galerkin 方程保证 $r_k$ 与包含 $x_k$ 的试验空间正交，故
$$
 b^\mathsf T e=(Ax_k+r_k)^\mathsf T A^{-1}r_k
              =x_k^\mathsf T r_k+r_k^\mathsf T A^{-1}r_k
              =r_k^\mathsf T A^{-1}r_k.
$$
再用 $A^{-1}\le a^{-1}I$ 即得上界。由于 $x_k=\|b\|V_kT_k^{-1}e_1$，这里的 $b^\mathsf T x_k$ 正好是 (40.3) 的左端。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** 写 $A b=\lambda b$，则 $v_1=b/\|b\|$ 的第一次三项递推残差为零，$\beta_1=0$，在一阶终止。$A^{-1}b=\lambda^{-1}b$，真实读数为 $\|b\|^2/\lambda$，与 $T_1^{-1}$ 的读数相同。其它本征方向不在 $b$ 生成的可见子空间内。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** $\tilde a>a$ 使 $T_k-\tilde a I<T_k-aI$，且两者仍正定，所以逆矩阵的次序相反。再加上外面的基准参数本身更大，得 $d_{\tilde a}>d_a$。前块 Schur 补 $T_k-\beta_k^2d_a^{-1}e_ke_k^\mathsf T$ 因而增大，故其逆的首对角读数不增；谱下界提高带来不更松的上界。

</div>

## 第四十一章

[回到本章习题](41_monotone_stieltjes_matrix_function_quadratic_bounds.md#习题)

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** 对 $t>0$ 取 $\sigma=t u^2$，有 $d\sigma=2t u\,du$、$\sigma^{-1/2}=t^{-1/2}/u$，故
$$
 \int_0^\infty\frac{\sigma^{-1/2}}{t+\sigma}\,d\sigma
       =2 t^{-1/2}\int_0^\infty(1+u^2)^{-1}\,du
       =\pi t^{-1/2}.
$$
将 $t$ 取为正数 $a$ 就验证了概述中的可积条件；也可分别用零点的 $\sigma^{-1/2}$ 与远端的 $\sigma^{-3/2}$ 界说明。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 左端是 $1/\sqrt2$。$A$ 的特征值为一和三，$b=e_1$ 在其两个单位模态上的平方权重均为 $1/2$，故精确值 $(1+1/\sqrt3)/2$。$J_1^{(a)}$ 的特征值为 $1/2$ 与 $8/3$，首坐标的零阶矩为一、一阶矩为二，所以两权分别为 $4/13$ 与 $9/13$。右端为
$$
           \frac4{13}\sqrt2+\frac9{13}\sqrt{3/8},
$$
数值约 $0.859$，在精确值约 $0.789$ 之上。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 在 Lanczos 递推中加入 $\sigma I$，$A v_j$ 增加 $\sigma v_j$，同时它的对角读数也增加 $\sigma$，所以相减后残差和下一条耦合不变。前块变成 $T_k+\sigma I$、谱下端点变成 $a+\sigma$。在补末公式中 $(T_k+\sigma I)-(a+\sigma)I=T_k-aI$，所以补末对角元也正好增加 $\sigma$，其余项不变。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 原来 $f(t)=t^{-1}$ 时的左端是下界、右端是上界。乘以负一后，正确关系变为
$$
 -\|b\|^2 e_1^\mathsf T(J_k^{(a)})^{-1}e_1
 \le -b^\mathsf TA^{-1}b
 \le -\|b\|^2 e_1^\mathsf TT_k^{-1}e_1 .
$$
负号把两个界的角色互换；不能把负权当成非负混合使用。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 正权和的区间宽度是 $0.012+2(0.002)=0.016$。若以中点报告读数，则绝对误差至多一半，即 $0.008$。继续一层时每个位移下界不减、上界不增，加正权后仍如此，所以区间不会放宽；若已精确终止，就不再需要更多步骤。

</div>
