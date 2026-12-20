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
