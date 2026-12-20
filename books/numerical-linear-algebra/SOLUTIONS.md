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
