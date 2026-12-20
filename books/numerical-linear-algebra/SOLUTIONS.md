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
