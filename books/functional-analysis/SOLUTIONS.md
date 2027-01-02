# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** $\|x\|_*$ 非负。若其为零，则 $x_1=0$ 且 $x_1-x_2=0$，故 $x=0$；反之，$\|0\|_*=0$。由绝对值的齐次性，数乘同时将两项乘以标量的绝对值。对任意 $x,y\in\mathbb R^2$，
$$
\begin{aligned}
\|x+y\|_*
&=|x_1+y_1|+|(x_1-x_2)+(y_1-y_2)|\\
&\le |x_1|+|y_1|+|x_1-x_2|+|y_1-y_2|\\
&=\|x\|_*+\|y\|_* .
\end{aligned}
$$
所以它满足定义 1.1。

一方面，$|x_1|\le\|x\|_*$，而 $|x_2|\le |x_1|+|x_1-x_2|=\|x\|_*$，故 $\|x\|_\infty\le\|x\|_*$。另一方面，
$$
\|x\|_*\le 2|x_1|+|x_2|\le 3\|x\|_\infty.
$$
取 $x=(1,1)$，下界取等；取 $x=(1,-1)$，上界取等。因此最大 $c=1$，最小 $C=3$。

设 $\bigl(x^{(m)}\bigr)$ 在 $\|\cdot\|_*$ 下是 Cauchy 列。将下界用于任意两项之差，按定义 1.4，它也在 $\|\cdot\|_\infty$ 下是 Cauchy 列。由命题 1.7，存在 $x\in\mathbb R^2$ 使 $\|x^{(m)}-x\|_\infty\to0$。再用上界，得到 $\|x^{(m)}-x\|_*\le3\|x^{(m)}-x\|_\infty\to0$。故 $\mathbb R^2$ 在 $\|\cdot\|_*$ 下完备。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 当 $0\le t<1$ 时，$t^m\to0$；当 $t=1$ 时，$t^m=1$。所以逐点极限 $f$ 在 $[0,1)$ 上恒为零，而 $f(1)=1$，它在右端点不连续。

对任意 $t\in[0,1]$，令 $a=t^m\in[0,1]$，则
$$
|t^m-t^{2m}|=a(1-a)=\frac14-\left(a-\frac12\right)^2\le\frac14.
$$
当 $t=2^{-1/m}$ 时，$a=1/2$，等号成立。因此对每个 $m\ge1$，$\|f_m-f_{2m}\|_\infty=1/4$。任给正整数 $N$，取 $m\ge N$，则 $m,2m$ 都不小于 $N$，但两项的距离不小于 $1/4$。按定义 1.4 取 $\varepsilon=1/4$，可知 $(f_m)$ 不是 Cauchy 列。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 零函数属于 $Y$ 和 $Z$。在 $Y$ 中，任意两个函数的线性组合在 $0$ 处仍取零值。在 $Z$ 中，若两个函数分别在 $[0,\delta_1]$ 和 $[0,\delta_2]$ 上恒为零，则任一线性组合在 $[0,\min\{\delta_1,\delta_2\}]$ 上恒为零。这个区间仍有正长度，所以 $Y,Z$ 都是线性子空间，且 $Z\subseteq Y$。

若 $Y$ 中的序列 $(g_m)$ 在 $X$ 中按范数收敛到 $g$，则
$$
|g(0)|=|g(0)-g_m(0)|\le\|g-g_m\|_\infty\longrightarrow0.
$$
故 $g\in Y$。由定义 1.10，$Y$ 在 $X$ 中闭；由定理 1.9 和命题 1.11，$Y$ 完备。上述估计也表明，若 $Z$ 中的序列一致收敛到某个函数，则该函数在 $0$ 处取零值；定理 1.9 证明中的连续性论证保证这个一致极限连续，因而属于 $Y$。

反过来，给定 $f\in Y$，对 $m\ge1$ 令
$$
h_m(t)=f(t)-f\bigl(\min\{t,1/m\}\bigr).
$$
$t\mapsto\min\{t,1/m\}$ 连续且取值于 $[0,1]$，所以 $h_m$ 连续。当 $0\le t\le1/m$ 时，$h_m(t)=0$，故 $h_m\in Z$。并且
$$
\|h_m-f\|_\infty\le \sup_{0\le s\le1/m}|f(s)|.
$$
由于 $f$ 在 $0$ 处连续且 $f(0)=0$，给定 $\varepsilon>0$，当 $1/m$ 充分小时，右侧区间上各点的 $|f(s)|$ 均小于 $\varepsilon/2$，故上确界小于 $\varepsilon$。因此 $h_m$ 一致收敛到 $f$。

取 $f(t)=t$，则 $f\in Y$，但它不在任何 $[0,\delta]$（$\delta>0$）上恒为零，故 $f\notin Z$。由刚才的构造，$Z$ 中有序列在 $X$ 中收敛到这个 $f$。因此 $Z$ 在 $X$ 中不闭；由命题 1.11，$Z$ 不完备。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 记 $A_m=\sum_{j=1}^m\|x_j\|$，并令 $A=\lim_{m\to\infty}A_m$。因为各项非负，$A_m$ 单调递增且 $A_m\le A$。对任意 $k>m$，反复应用定义 1.1 的三角不等式，得到
$$
\|s_k-s_m\|
\le \sum_{j=m+1}^{k}\|x_j\|
=A_k-A_m
\le A-A_m.
$$
给定 $\varepsilon>0$，取 $N$ 使对所有 $m\ge N$ 有 $A-A_m<\varepsilon$。对下标均不小于 $N$ 的任意两项，将其中较小的下标作为上式中的 $m$；下标相同时两项之差为零。故 $(s_m)$ 是 Cauchy 列。由 $X$ 的完备性，存在 $s\in X$ 使 $s_k\to s$。

固定 $m$，由命题 1.2 的逆三角不等式，
$$
\bigl|\|s_k-s_m\|-\|s-s_m\|\bigr|\le\|s_k-s\|\longrightarrow0.
$$
在 $\|s_k-s_m\|\le A-A_m$ 中令 $k\to\infty$，就得到所需的尾项估计 $\|s-s_m\|\le A-A_m=\sum_{j=m+1}^{\infty}\|x_j\|$。

去掉完备性后，可取例题 1.12 中带上确界范数的 $\mathcal P$，并令 $x_k(t)=t^{k-1}/2^k$，其中 $k=1$ 时为常数 $1/2$。每项范数为 $2^{-k}$，所以范数之和收敛。但第 $m$ 个部分和是例题 1.12 的 $p_{m-1}$，它在 $C([0,1])$ 中的极限 $q$ 不属于 $\mathcal P$。若部分和在 $\mathcal P$ 中收敛，则同一个极限也是在 $C([0,1])$ 中的极限，与命题 1.5 的唯一性矛盾。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** $u_m$ 在 $[0,1/2]$ 上为零，在 $[1/2,1/2+1/m]$ 上等于 $m(t-1/2)$，在 $[1/2+1/m,1]$ 上为 $1$。各段在交界处的取值相同，所以 $u_m$ 连续，且 $0\le u_m\le1$。

对 $m,k\ge2$，令 $r=\max\{1/m,1/k\}$。两个函数在 $[0,1/2]$ 上同为零，在 $[1/2+r,1]$ 上同为 $1$，而在其余区间上差的绝对值不超过 $1$。用例题 1.13 中的积分单调性和区间可加性，得到
$$
\|u_m-u_k\|_{\mathrm{int}}\le r.
$$
所以任给 $\varepsilon>0$，只要 $m,k\ge N$ 且 $1/N<\varepsilon$，两项的距离就小于 $\varepsilon$。按定义 1.4，这是积分范数下的 Cauchy 列。

假设存在 $u\in C([0,1])$，使 $\|u_m-u\|_{\mathrm{int}}\to0$。因为 $u_m$ 在 $[0,1/2]$ 上恒为零，
$$
0\le\int_0^{1/2}|u(t)|\,dt\le\|u_m-u\|_{\mathrm{int}}.
$$
令 $m\to\infty$，积分为零。按例题 1.13 对非负连续函数的积分所作的论证，$u$ 在 $[0,1/2]$ 上处处为零。再任取 $a\in(1/2,1)$。当 $m$ 足够大时，$1/2+1/m\le a$，所以 $u_m$ 在 $[a,1]$ 上恒为 $1$。于是
$$
0\le\int_a^1|u(t)-1|\,dt\le\|u_m-u\|_{\mathrm{int}}\longrightarrow0.
$$
同理，$u$ 在 $[a,1]$ 上恒为 $1$。由 $a$ 可任意趋近 $1/2$ 可知，$u(t)=1$ 对所有 $t\in(1/2,1]$ 成立。这与 $u(1/2)=0$ 及 $u$ 在 $1/2$ 处连续矛盾。故 $(u_m)$ 在 $C([0,1])$ 中没有积分范数下的极限，该赋范空间不完备。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。**　记 $A=(a_{ij})$，令 $M=\max_{1\le j\le n}\sum_{i=1}^m|a_{ij}|$。按坐标使用三角不等式，再交换有限求和的次序，得到
$$
\|Ax\|_1
=\sum_{i=1}^m\left|\sum_{j=1}^n a_{ij}x_j\right|
\le\sum_{j=1}^n\left(\sum_{i=1}^m|a_{ij}|\right)|x_j|
\le M\|x\|_1.
$$
由定义 2.1 和命题 2.4，$T_A$ 有界且 $\|T_A\|\le M$。设第 $j_0$ 列的绝对值和为 $M$，取标准坐标向量 $e_{j_0}$。它的 $1$ 范数为 $1$，而 $Ae_{j_0}$ 正是第 $j_0$ 列，所以 $\|Ae_{j_0}\|_1=M$。由定义 2.3，$\|T_A\|=M$。

矩阵 $A_0$ 两列的绝对值和分别为 $1+3=4$ 和 $2+4=6$，故在此范数下的算子范数为 $6$，由 $e_2$ 实现。同一矩阵在例题 2.9 中的范数为 $7$；两种结果对应于不同的定义域和陪域范数。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。**　例题 2.8 保证 $V$ 有界且将连续函数送到连续函数，命题 2.6 保证每次复合仍是有界线性算子。对每个 $n\ge 1$ 和 $t\in[0,1]$，证明
$$
|(V^nf)(t)|\le\frac{t^n}{n!}\|f\|_\infty,
\qquad
(V^n\mathbf 1)(t)=\frac{t^n}{n!}.
$$
当 $n=1$ 时，这就是例题 2.8 中的估计和等式。若两式对 $n$ 成立，则
$$
|(V^{n+1}f)(t)|
\le\int_0^t |(V^nf)(s)|\,ds
\le\frac{\|f\|_\infty}{n!}\int_0^t s^n\,ds
=\frac{t^{n+1}}{(n+1)!}\|f\|_\infty .
$$
对 $\mathbf 1$ 在归纳假设的等式两端积分，得 $(V^{n+1}\mathbf 1)(t)=t^{n+1}/(n+1)!$，归纳得证。

第一式在整个区间上给出上界 $1/n!$；第二式说明单位向量 $\mathbf 1$ 的输出在 $t=1$ 处取到这个值。由命题 2.4 和定义 2.3，
$$
\|V^n\|=\frac{1}{n!}\qquad(n\ge 1).
$$

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。**　两项最大模都有限且非负。若 $\|f\|_*=0$，则 $\|f\|_\infty=0$，所以 $f=0$；反过来，零函数的两项都是零。由求导和最大模范数的绝对齐次性所对应的运算，即 $(\lambda f)'=\lambda f'$ 和 $\|\lambda g\|_\infty=|\lambda|\|g\|_\infty$，得到 $\|\lambda f\|_*=|\lambda|\|f\|_*$。由 $(f+g)'=f'+g'$ 及最大模范数的三角不等式，
$$
\|f+g\|_*
\le \|f\|_\infty+\|g\|_\infty+\|f'\|_\infty+\|g'\|_\infty
=\|f\|_*+\|g\|_*.
$$
因此 $\|\cdot\|_*$ 是范数。

由 $\|Df\|_\infty=\|f'\|_\infty\le\|f\|_*$，命题 2.4 给出 $\|D\|\le 1$。例题 2.10 的 $f_n(t)=t^n/n$ 满足
$$
\|f_n\|_*=\frac1n+1,\qquad
\frac{\|Df_n\|_\infty}{\|f_n\|_*}=\frac{n}{n+1}\longrightarrow 1.
$$
由命题 2.4 的比值公式，$\|D\|=1$。

另一方面，$\|f_n\|_*/\|f_n\|_\infty=n+1$ 没有共同上界，所以不存在题中所说的常数 $C$。虽然 $\|f\|_\infty\le\|f\|_*$ 对所有 $f$ 都成立，却不能用最大模范数的固定倍数反过来控制新范数。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。**　记 $w(t)=2t-1$。乘以固定的 $w$ 和取积分都是线性运算，故 $L$ 线性。由积分的模估计，
$$
|Lf|\le\|f\|_\infty\int_0^1|2t-1|\,dt
=\frac12\|f\|_\infty.
$$
最后一个积分在 $1/2$ 处分开，两半各为 $1/4$。由定义 2.1 和命题 2.4，$L$ 有界且 $\|L\|\le 1/2$。

为了逼近上界，取 $0<\delta<1/2$，令
$$
f_\delta(t)=
\begin{cases}
-1,&0\le t\le \tfrac12-\delta,\\
(t-\tfrac12)/\delta,&\tfrac12-\delta<t<\tfrac12+\delta,\\
1,&\tfrac12+\delta\le t\le 1.
\end{cases}
$$
分段定义在各交界点相容，因此所得函数连续，且 $\|f_\delta\|_\infty=1$。在中间区间之外，$wf_\delta=|w|$；在中间区间内，$0\le wf_\delta\le |w|\le 2\delta$。故
$$
0\le \frac12-Lf_\delta
=\int_0^1 (|w|-wf_\delta)\,dt
\le 4\delta^2.
$$
令 $\delta$ 趋于零，由定义 2.3 得 $\|L\|\ge 1/2$，所以 $\|L\|=1/2$。

若某个单位向量 $f$ 达到此范数，必要时将 $f$ 替换为 $-f$，可设 $Lf=1/2$。此时连续函数 $g=|w|-wf$ 非负且积分为零。若该函数在某点为正，则由连续性，它在该点附近某个正长度区间上有正下界，与积分为零矛盾。故 $g$ 恒为零。因此 $f(t)=-1$ 对 $t<1/2$ 成立，$f(t)=1$ 对 $t>1/2$ 成立，与 $f$ 在 $1/2$ 处连续矛盾。由此可知，单位球上的输出范数以上确界逼近算子范数，但不能达到该值。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。**　由命题 2.5，$\mathcal B(X,Y)$ 是赋范空间。为证其完备，只需证明每个算子范数下的 Cauchy 列均依算子范数收敛于该空间中的元素。

设 $(T_n)$ 为算子范数下的 Cauchy 列。对任意固定的 $x\in X$，由命题 2.4，
$$
\|T_nx-T_mx\|_Y\le\|T_n-T_m\|\|x\|_X.
$$
因此 $(T_nx)$ 是 $Y$ 中的 Cauchy 列。由 $Y$ 的完备性，可令 $Tx=\lim_{n\to\infty}T_nx$，得到映射 $T:X\to Y$。对任意 $x,z\in X$ 及 $\alpha,\beta\in\mathbb F$，由线性和范数的三角不等式，
$$
\begin{aligned}
&\|T_n(\alpha x+\beta z)-(\alpha Tx+\beta Tz)\|_Y\\
&\qquad\le |\alpha|\|T_nx-Tx\|_Y+|\beta|\|T_nz-Tz\|_Y
\longrightarrow 0.
\end{aligned}
$$
按定义，$T_n(\alpha x+\beta z)$ 亦收敛到 $T(\alpha x+\beta z)$。由范数极限的唯一性，$T$ 是线性的。

给定 $\varepsilon>0$，由算子范数下的 Cauchy 条件，存在 $N$，使得当 $m,n\ge N$ 时 $\|T_n-T_m\|<\varepsilon/2$。固定 $n\ge N$ 及任意 $x\in X$，在前述估计中令 $m$ 趋于无穷。由逆三角不等式 $|\|u\|_Y-\|v\|_Y|\le\|u-v\|_Y$，范数连续，故可取极限得到
$$
\|(T_n-T)x\|_Y\le\frac{\varepsilon}{2}\|x\|_X
\qquad(n\ge N,\ x\in X).
$$
这里的 $N$ 不依赖于 $x$。先用 $\varepsilon=1$ 对应的 $N$，得 $\|Tx\|_Y\le(\|T_N\|+1/2)\|x\|_X$，故按定义 2.1，$T$ 有界。再对任意 $\varepsilon>0$ 用命题 2.4，得到 $n\ge N$ 时 $\|T_n-T\|\le\varepsilon/2<\varepsilon$。这就证明了算子范数收敛。论证中需要取极限的向量都在 $Y$ 中，因此不需要 $X$ 完备。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 的解。** 记 $e_1,\ldots,e_d$ 为标准基。令 $a_j=\varphi(e_j)$，则 $x=\sum_{j=1}^d x_je_j$ 与线性性给出
$$
\varphi(x)=\sum_{j=1}^d a_jx_j.
$$
任何这样的表示代入 $x=e_j$ 都必须给出 $a_j=\varphi(e_j)$，故系数唯一。又有
$$
|\varphi(x)|\le\sum_{j=1}^d |a_j||x_j|
\le\left(\sum_{j=1}^d|a_j|\right)\|x\|_\infty.
$$
由命题 3.2，$\varphi$ 连续；由命题 3.4，$\|\varphi\|_*\le\sum_{j=1}^d|a_j|$。

对 $a_j\ne0$ 的坐标取 $x_j=\overline{a_j}/|a_j|$，对 $a_j=0$ 的坐标取 $x_j=0$。所得向量满足 $\|x\|_\infty\le1$，且 $\varphi(x)=\sum_{j=1}^d|a_j|$。由定义 3.3，
$$
\boxed{\|\varphi\|_*=\sum_{j=1}^d|a_j|}.
$$

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 的解。** 若 $s=t$，两泛函之差为零。若 $s\ne t$，由例题 3.5 和对偶范数的三角不等式，$\|E_s-E_t\|_*\le2$。交换 $s,t$ 不改变范数，所以只需考虑 $s<t$。取连续函数
$$
f(u)=
\begin{cases}
1,&0\le u\le s,\\
1-2(u-s)/(t-s),&s\le u\le t,\\
-1,&t\le u\le 1 .
\end{cases}
$$
各段在交界点的取值相同，且 $\|f\|_\infty=1$。由 $(E_s-E_t)(f)=2$ 和定义 3.3，得 $\|E_s-E_t\|_*=2$。

对每个固定的 $f\in C([0,1];\mathbb F)$，由 $f$ 在 $0$ 处连续，有 $E_{1/n}(f)=f(1/n)\to f(0)=E_0(f)$。但对每个 $n$ 都有 $\|E_{1/n}-E_0\|_*=2$。若此泛函序列存在对偶范数极限，由命题 3.4，它也逐点收敛到该极限。因此范数极限只能为 $E_0$，与距离恒为 $2$ 矛盾。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 的解。** 由例题 3.6，
$$
\|\Lambda_w\|_*=\int_0^{1/2}(1-2t)\,dt
+\int_{1/2}^1(2t-1)\,dt=\frac12.
$$
假设有 $\|f\|_\infty\le1$ 且 $|\Lambda_w(f)|=1/2$。令 $z=\Lambda_w(f)$，取 $g=(\overline z/|z|)f$，则 $\|g\|_\infty\le1$，且 $\Lambda_w(g)=1/2$。令 $u=\operatorname{Re}g$；在实数情形下就是 $u=g$。因为 $w$ 实值，$\int_0^1 wu=1/2$，且 $-1\le u\le1$。

因此连续函数 $h=|w|-wu$ 非负，且积分为零。如果它在某点严格为正，连续性就会使它在该点附近一段正长度的区间上有严格的正下界，与积分为零矛盾。所以 $h$ 处处为零。由 $wu=|w|$ 可知，$u(t)=-1$ 对所有 $t<1/2$ 成立，而 $u(t)=1$ 对所有 $t>1/2$ 成立。这与 $u$ 在 $1/2$ 处连续矛盾。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 的解。** $\|p\|_\dagger$ 非负；若它等于零，则 $\|p\|_\infty=0$，故 $p=0$，反过来零多项式的范数也为零。由于求导是线性的，$\|\alpha p\|_\dagger=|\alpha|\|p\|_\dagger$。对 $p+q$ 的函数项和导数项分别使用上确界范数的三角不等式，得到 $\|p+q\|_\dagger\le\|p\|_\dagger+\|q\|_\dagger$。所以这确实是范数。

对任意 $p\in\mathcal P$，有 $|D(p)|\le\|p'\|_\infty\le\|p\|_\dagger$。由命题 3.2 和命题 3.4，$D$ 对新范数连续，且其对偶范数至多为 $1$。再取例题 3.7 中的 $p_n(t)=(1-t)^n$。其导数为 $-n(1-t)^{n-1}$，在 $t=0$ 处达到最大模 $n$，所以 $\|p_n\|_\dagger=1+n$。归一化后的 $p_n/(1+n)$ 在新范数下有范数 $1$，而 $D$ 在它上面的取值的模为 $n/(1+n)\to1$。故 $D$ 关于新范数的对偶范数等于 $1$。

最后，$\|p_n\|_\dagger/\|p_n\|_\infty=1+n$ 无界，所以不存在所问的统一比较常数 $M$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 的解。** 由例题 3.5，每个 $E_{t_n}$ 的范数都为 $1$，故 $M>N$ 时有
$$
\|\Phi_M-\Phi_N\|_*\le \sum_{n=N+1}^{M}|c_n|.
$$
因为 $\sum_{n=1}^\infty |c_n|$ 收敛，右端随 $N$ 增大而一致趋于零。由定理 3.8，$(\Phi_N)$ 在对偶范数下收敛到某个 $\Phi\in C([0,1];\mathbb F)^*$。对每个 $f$，命题 3.4 给出
$$
|\Phi_N(f)-\Phi(f)|\le\|\Phi_N-\Phi\|_*\|f\|_\infty\longrightarrow0.
$$
因此 $\Phi(f)=\sum_{n=1}^\infty c_nf(t_n)$。这个标量级数绝对收敛，因为 $|c_nf(t_n)|\le |c_n|\|f\|_\infty$。

为计算范数，先固定 $N$。对各个 $n\le N$，规定 $f_N(t_n)=\overline{c_n}/|c_n|$（当 $c_n\ne0$），或 $f_N(t_n)=0$（当 $c_n=0$）。这些点互异，可按大小排列，在相邻点之间作线性插值，并在最左点及最右点之外作常值延拓。若只有一个点，取常值函数。各插值点的函数值是两个模不超过 $1$ 的标量的凸组合，其模亦不超过 $1$，故 $f_N$ 连续且 $\|f_N\|_\infty\le1$。于是
$$
\Phi_N(f_N)=\sum_{n=1}^N |c_n|.
$$
结合定义 3.3 和三角不等式给出的上界，得到 $\|\Phi_N\|_*=\sum_{n=1}^N|c_n|$。再由三角不等式的推论 $|\|\Phi_N\|_*-\|\Phi\|_*|\le\|\Phi_N-\Phi\|_*$，可得
$$
\boxed{\|\Phi\|_*=\sum_{n=1}^\infty |c_n|}.
$$

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 把最大值中的三个线性函数记作 $\ell_1,\ell_2,\ell_3$。对任意 $x,y\in\mathbb R^2$，每个 $\ell_j$ 都满足 $\ell_j(x+y)=\ell_j(x)+\ell_j(y)\le p(x)+p(y)$。取最大值得到次可加性。非负实数可以从最大值中提出，所以非负齐次性也成立。由定义 4.1，$p$ 次线性。

在 $M$ 上，$p(s,0)=|s|$。分别代入 $s=1,-1$，可知 $f_a\le p$ 必须满足 $-1\le a\le 1$；反过来，这一条件使 $as\le |s|$ 对所有 $s$ 成立。在此范围内，取 $x_0=(0,1)$ 应用引理 4.2。由于 $p(s,1)=p(s,-1)=\max\{s+1,-s\}$，上界端点 $U$ 是下列函数的下确界，下界端点 $L$ 则是它的相反数：
$$
p(s,1)-as=
\begin{cases}
(-1-a)s,&s\le -1/2,\\
(1-a)s+1,&s\ge -1/2.
\end{cases}
$$
左段斜率非正，右段斜率非负，故最小值在 $s=-1/2$ 处取得，等于 $(1+a)/2$。因此所求实数对满足
$$
-1\le a\le 1,\qquad -\frac{1+a}{2}\le c\le \frac{1+a}{2}.
$$
区间只有一个点当且仅当 $a=-1$，此时 $c=0$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** $K$ 对加法封闭，故当两个向量均属于 $K$ 时，次可加不等式两端均为 $0$。若至少有一个向量不属于 $K$，右端为 $+\infty$，不等式仍成立。乘以正标量保持向量是否属于 $K$，因此成立正齐次性。标量为零时，按题设约定，两端均为 $0$。

在 $M$ 的原点处，$f=p=0$；在 $M$ 的非零点处，$p=+\infty$，故 $f\le p$。若有线性延拓 $F$，记 $c=F(0,1)$，则 $F(s,1)=s+c$。因所有 $(s,1)$ 都在 $K$ 中，控制条件要求 $s+c\le 0$ 对每个实数 $s$ 成立，没有实数 $c$ 能做到。具体地，由于 $p(s,-1)=+\infty$ 对每个 $s$ 成立，下界端点为 $L=\sup_{s\in\mathbb R}(s-p(s,-1))=-\infty$；由于 $p(s,1)=0$，上界端点为 $U=\inf_{s\in\mathbb R}(-s)=-\infty$。两个端点都不是实数。形式上虽有 $L\le U$，却不存在实数 $c$ 满足 $L\le c\le U$。原证明中用来为上界集合提供实数下界的 $-p(-x_0)$ 在这里也是 $-\infty$，故引理 4.2 要求 $p$ 处处有限实值的条件不可直接去掉。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 对 $x_0\ne 0$，在 $\mathbb R x_0$ 上定义 $f_0(t x_0)=t\|x_0\|$。表示中的 $t$ 唯一，故 $f_0$ 定义良好且实线性。对每个 $t$ 都有
$$
|f_0(t x_0)|=|t|\|x_0\|=\|t x_0\|.
$$
因此 $f_0$ 有界，并在 $x_0/\|x_0\|$ 处达到单位球上的界 $1$，所以 $\|f_0\|=1$。由推论 4.7，它有范数为 $1$ 的延拓 $F\in X^*$，且 $F(x_0)=\|x_0\|$。

对任意 $\|F\|\le 1$ 的 $F\in X^*$，推论 4.7 证明中重述的算子范数估计给出 $|F(x)|\le\|x\|$。当 $x\ne0$ 时，上述构造以 $x$ 为 $x_0$ 就能取到等号。若 $x=0$，所有线性泛函都取值 $0$，而零泛函也在所取的集合中，所以此时最大值仍存在。

在 $\mathbb R^2$ 的最大值范数下，写 $F(s,t)=as+bt$，取 $s,t$ 分别为 $a,b$ 的符号可知 $\|F\|=|a|+|b|$。在 $(1,1)$ 取最大正值一的条件是 $a+b=|a|+|b|=1$，所以所有解都是 $a,b\ge0$ 且 $a+b=1$。在 $(1,0)$ 取最大正值一则要求 $a=1$，由范数条件得到 $b=0$，所以只有 $F(s,t)=s$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 若有界线性泛函 $F$ 在 $M$ 上为零，则对每个 $m\in M$，由算子范数估计，
$$
|F(x_0)|=|F(x_0-m)|\le \|F\|\,\|x_0-m\|.
$$
取下确界得 $|F(x_0)|\le\|F\|d$。若 $d=0$，这就证明了任意这样的 $F$ 在 $x_0$ 处都为零，等式右端的最大值由零泛函达到。

若 $d>0$，则 $x_0\notin M$。在 $M+\mathbb R x_0$ 上令 $f_0(m+t x_0)=td$。由引理 4.2 证明中的唯一分解，该定义无歧义，且 $f_0$ 实线性。若 $t\ne0$，由 $-m/t\in M$，有
$$
\|m+t x_0\|=|t|\,\|x_0+m/t\|\ge |t|d=|f_0(m+t x_0)|.
$$
$t=0$ 时估计也成立。因此 $\|f_0\|\le1$。由推论 4.7，$f_0$ 有有界延拓 $F$，满足 $\|F\|\le1$、$F|_M=0$ 和 $F(x_0)=d$。先前的估计给出 $d\le\|F\|d$，故 $\|F\|=1$，而且 $F$ 达到了所求最大值。

特别地，若 $M$ 闭且 $x_0\notin M$，则存在以 $x_0$ 为中心且与 $M$ 不相交的正半径开球，故 $d>0$。由此构造的泛函在 $M$ 上为零，在 $x_0$ 处为正。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 令 $C=\|f\|$。$\operatorname{Re} f$ 是有界实线性泛函，因为 $|\operatorname{Re} f(m)|\le |f(m)|\le C\|m\|$。把标量限制为实数后，$X$ 仍是赋范空间，$M$ 仍是带继承范数的线性子空间。由推论 4.7，存在实线性延拓 $u:X\to\mathbb R$，且 $\|u\|\le C$。

$F(x)=u(x)-i u(ix)$ 首先是实线性的，并且
$$
F(ix)=u(ix)-i u(-x)=u(ix)+i u(x)=iF(x).
$$
因此对任意实数 $a,b$，$F((a+ib)x)=(a+ib)F(x)$，从而 $F$ 复线性。若 $m\in M$，则 $im\in M$，所以
$$
u(im)=\operatorname{Re} f(im)=\operatorname{Re}\bigl(i f(m)\bigr)
=-\operatorname{Im}f(m).
$$
连同 $u(m)=\operatorname{Re} f(m)$，这给出 $F(m)=f(m)$。

为估计泛函值的模，若 $F(x)\ne 0$，取 $\lambda=\overline{F(x)}/|F(x)|$。于是 $|\lambda|=1$，且由复线性，$F(\lambda x)=|F(x)|$ 为非负实数。又因 $\operatorname{Re}F=u$，有
$$
|F(x)|=u(\lambda x)\le C\|\lambda x\|=C\|x\|.
$$
若 $F(x)=0$，同一估计直接成立。故 $\|F\|\le C$；又由 $F|_M=f$ 和单位球公式，$\|F\|\ge\|f\|=C$，所以范数保持。

反向，若 $F$ 是任一复线性等范延拓，令 $u=\operatorname{Re}F$。任意 $F(x)\ne0$ 都可经单位相位 $\lambda$ 旋转成 $u(\lambda x)=|F(x)|$，从而 $\|u\|=\|F\|$。在 $M$ 上用同一论证可知 $\|\operatorname{Re}f\|=\|f\|$，所以 $u$ 是 $\operatorname{Re}f$ 的实线性等范延拓。由 $u(ix)=-\operatorname{Im}F(x)$，用 $u$ 重组确实回到 $F$。另一个复化方向取实部也直接回到起初的 $u$，故二者互逆。

在 $\mathbb C^2$ 的最大值范数下，延拓必形如 $F(s,t)=as+bt$ 且 $a+b=1$。分别为 $s,t$ 选单位模的相位使 $as,bt$ 为非负实数（系数为零时可任选相位），可知 $\|F\|=|a|+|b|$。因 $\|f\|=1$，等范恰好要求 $|a+b|=|a|+|b|=1$。这个三角不等式的等号要求两个非零项具有相同相位，由和为正实数知 $a,b$ 均为非负实数。故全部延拓为 $F(s,t)=as+(1-a)t$，其中 $a\in[0,1]$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1**

在标准内积诱导的范数下，$\mathbb R^3$ 中的 Cauchy 序列逐坐标均为实数 Cauchy 序列。由实数的完备性，各坐标均有极限，三个坐标的误差平方和因而趋于零，故 $\mathbb R^3$ 满足定义 5.3 的完备性。

令 $e=(1,1,1)$。因为 $\langle z,e\rangle=z_1+z_2+z_3$，所以 $M$ 是由 $e$ 张成的直线的正交补，由命题 5.7，$M$ 是闭线性子空间。对任意 $x\in\mathbb R^3$，取
$$
m=x-\frac{\langle x,e\rangle}{3}e.
$$
由于 $\langle e,e\rangle=3$，有 $\langle m,e\rangle=0$，即 $m\in M$。同时 $x-m$ 是 $e$ 的倍数，与 $M$ 中每个向量正交。由定理 5.5 和定理 5.8，
$$
P_Mx=x-\frac{x_1+x_2+x_3}{3}(1,1,1).
$$
当 $x=(3,0,0)$ 时，余项为 $(1,1,1)$，故 $d((3,0,0),M)=\sqrt3$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2**

取 $u=(1,0)$、$v=(0,1)$。有 $\|u\|_\infty=\|v\|_\infty=\|u+v\|_\infty=\|u-v\|_\infty=1$。平行四边形恒等式的左边是 $2$，右边是 $4$。由命题 5.2，任何实内积诱导的范数都满足该恒等式，所以这个范数不能由实内积诱导。

横轴含零且对线性组合封闭。又因为 $|x_2-y_2|\le\|x-y\|_\infty$，横轴上的序列若在这个范数下收敛，极限的第二坐标仍是零，所以横轴闭。对任意 $t\in\mathbb R$，
$$
\|(0,1)-(t,0)\|_\infty=\max\{|t|,1\}.
$$
该距离的最小值为 $1$，当且仅当 $|t|\le1$ 时取到。故最近点恰为 $(t,0)$，其中 $-1\le t\le1$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3**

由命题 5.7，$M^\perp$ 是闭线性子空间，因而可以对它应用定理 5.8。任取 $x\in H$，写成 $x=m+r$，其中 $m=P_Mx\in M$、$r\in M^\perp$。由内积的对称性，$m$ 与 $M^\perp$ 中的每个向量正交。于是对闭子空间 $M^\perp$ 使用定理 5.5 的最近点判据，得到 $P_{M^\perp}x=r=x-P_Mx$，所以 $P_{M^\perp}=I_H-P_M$。

对称性也给出 $M\subseteq(M^\perp)^\perp$。反过来，若 $x\in(M^\perp)^\perp$，在上述分解中 $r\in M^\perp$，故
$$
0=\langle x,r\rangle=\langle m,r\rangle+\|r\|^2=\|r\|^2.
$$
故 $r=0$，从而 $x=m\in M$。合并两个包含关系，即得 $(M^\perp)^\perp=M$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4**

由定理 5.8，$P_N$ 在 $N$ 上是恒等，而 $P_Mx\in M\subseteq N$，所以 $P_NP_Mx=P_Mx$。另一方面，$x-P_Nx\in N^\perp\subseteq M^\perp$；这个包含关系是因为与 $N$ 中所有向量正交就一定与 $M$ 中所有向量正交。由定理 5.8 的核与线性性结论，
$$
0=P_M(x-P_Nx)=P_Mx-P_MP_Nx.
$$
这给出另一个复合算子等式。

把误差写成
$$
x-P_Mx=(x-P_Nx)+(P_Nx-P_Mx).
$$
第一项属于 $N^\perp$，第二项属于 $N$。由命题 5.2 的勾股等式，总误差的平方等于这两项的范数平方和。由定理 5.8，第一项的范数为 $d(x,N)$；由 $P_Mx=P_M(P_Nx)$，第二项的范数为 $d(P_Nx,M)$。代入即得所证。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5**

例题 5.11 的截断序列 $(b^{[n]})$ 在 $\ell^2$ 中收敛到 $b$。由三角不等式，它在继承同一范数的 $V$ 中是 Cauchy 序列。若它在 $V$ 中收敛到 $v$，则 $\|v-b\|_2\le\|v-b^{[n]}\|_2+\|b^{[n]}-b\|_2\to0$，于是 $v=b\notin V$，矛盾。所以 $V$ 不完备。

由内积的线性，$M$ 是线性子空间。若 $v^{(n)}\in M$ 且 $v^{(n)}\to v\in V$，由命题 5.2，
$$
|\langle v,b\rangle|=|\langle v-v^{(n)},b\rangle|
\le\|v-v^{(n)}\|_2\|b\|_2\to0.
$$
故 $v\in M$，所以 $M$ 在 $V$ 中闭。

设 $y\in V$ 与 $M$ 中每个向量正交。因为 $y$ 只有有限个非零坐标，可以选 $k$ 使 $y_k=0$。对每个 $j\ne k$，向量 $w=b_ke_j-b_je_k$ 属于 $M$，因为 $\langle w,b\rangle=b_kb_j-b_jb_k=0$。于是 $0=\langle y,w\rangle=b_ky_j$。由于 $b_k>0$，每个这样的 $y_j$ 都为零，故 $y=0$。

最后，若 $m\in M$ 是 $e_1$ 的最近点，令 $y=e_1-m$。对任意非零 $w\in M$，沿 $m+tw$ 比较误差。由命题 5.2 的平方展开，取 $t=\langle y,w\rangle/\|w\|_2^2$ 得
$$
0\le\|y-tw\|_2^2-\|y\|_2^2
=-\frac{\langle y,w\rangle^2}{\|w\|_2^2}.
$$
因此 $y$ 与 $M$ 正交。这一步只用了最近点的假设和内积展开，没有使用完备性。由上面的论证，$y=0$，即 $m=e_1$；但 $\langle e_1,b\rangle=1/2$，所以 $e_1\notin M$。因此最近点不存在。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1　解答。** 由定理 6.2，$F$ 属于复对偶，表示向量是 $v$，范数为 $\|v\|=\sqrt2$。但 $G(iv)=-iG(v)$，且 $G(v)=2\ne 0$，所以 $G$ 不满足复线性。

令 $u=v/\sqrt2$。对任意单位向量 $x$，令 $\lambda=\langle x,u\rangle$、$w=x-\lambda u$。由 $\langle w,u\rangle=0$，展开内积得
$$
1=\|x\|^2=|\lambda|^2+\|w\|^2,\qquad F(x)=\sqrt2\,\lambda.
$$
所以 $|F(x)|=\sqrt2$ 当且仅当 $w=0$。全部取等号的单位向量恰为 $\lambda v/\sqrt2$，其中 $\lambda\in\mathbb C$、$|\lambda|=1$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2　解答。** 令 $M=\ker f$。由命题 6.1，$M$ 闭。由定理 6.2，$y\ne 0$，且 $f(y)=\|y\|^2$。对任意 $m\in M$，有 $\langle m,y\rangle=f(m)=0$，所以由共轭对称性，$y\in M^\perp$。现在
$$
x=\left(x-\frac{f(x)}{\|y\|^2}y\right)+\frac{f(x)}{\|y\|^2}y.
$$
第一项的泛函值为零，第二项属于 $M^\perp$。由第 6.1 节说明的实、复闭子空间正交分解，第一项是 $P_Mx$，也是 $M$ 中的唯一最近点。于是
$$
\operatorname{dist}(x,M)=\|x-P_Mx\|=\frac{|f(x)|}{\|y\|}.
$$

令 $x_*=y/\|y\|^2$，则 $f(x_*)=1$。所有满足 $f(x)=1$ 的向量恰为 $x_*+m$，其中 $m\in M$。因 $x_*\in M^\perp$，有
$$
\|x_*+m\|^2=\|x_*\|^2+\|m\|^2.
$$
因此最小范数向量唯一，等于 $x_*$，其范数为 $1/\|y\|=1/\|f\|$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3　解答。** 假设有一个有界线性延拓 $L$。对每个正整数 $N$，令 $s_N=\sum_{n=1}^{N}|a_n|^2$，取
$$
x^{(N)}=(\overline{a_1},\ldots,\overline{a_N},0,\ldots).
$$
则 $L(x^{(N)})=L_0(x^{(N)})=s_N$，而 $\|x^{(N)}\|_2=\sqrt{s_N}$。有界性给出 $s_N\le\|L\|\sqrt{s_N}$，所以 $s_N\le\|L\|^2$；当 $s_N=0$ 时这个结论也成立。由于 $s_N$ 单调不减，$\sum_{n\ge 1}|a_n|^2$ 有限。

反过来，若这一级数有限，令 $y=(\overline{a_n})_{n\ge 1}\in\ell^2(\mathbb F)$。在带通常内积的 Hilbert 空间 $\ell^2(\mathbb F)$ 上，定理 6.2 给出有界线性泛函
$$
L(x)=\langle x,y\rangle=\sum_{n=1}^{\infty}a_nx_n,\qquad
\|L\|=\|y\|_2=\left(\sum_{n=1}^{\infty}|a_n|^2\right)^{1/2}.
$$
这里的级数绝对收敛：对前 $N$ 项用有限维的 Cauchy–Schwarz 不等式，绝对值的部分和不超过 $\|y\|_2\|x\|_2$。在有限支撑向量上，此式与 $L_0$ 一致。

每个 $x\in\ell^2(\mathbb F)$ 的截断均属于 $c_{00}(\mathbb F)$，并依 $\|\cdot\|_2$ 收敛到 $x$，因为误差的平方为相应平方可和级数的尾和。任意两个有界线性延拓在每个截断上的取值相同；由连续性，它们在 $x$ 处的取值也相同，故延拓唯一。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4　解答。** $M$ 中的 Cauchy 列先在 $H$ 中有极限，而 $M$ 闭，故极限仍在 $M$ 中。因此 $M$ 带继承的内积是 Hilbert 空间。对 $M$ 应用定理 6.2，得到唯一的 $v\in M$ 使 $g(m)=\langle m,v\rangle$ 对所有 $m\in M$ 成立，且 $\|v\|=\|g\|$。

对 $H$ 应用同一定理，每个有界线性延拓必形如 $\widetilde g(x)=\langle x,y\rangle$，其中 $y\in H$。它在 $M$ 上等于 $g$，当且仅当 $\langle m,y-v\rangle=0$ 对所有 $m\in M$ 成立，也就是 $y-v\in M^\perp$。所以所有延拓的表示向量恰为 $v+w$，其中 $w\in M^\perp$。由定理 6.2 的范数等式和 $v$、$w$ 的正交性，
$$
\|\widetilde g\|^2=\|v+w\|^2=\|g\|^2+\|w\|^2.
$$
因此，延拓等范当且仅当 $w=0$。由第 6.1 节说明的实、复闭子空间正交分解，$x-P_Mx\in M^\perp$。故唯一的等范延拓为
$$
\widetilde g(x)=\langle x,v\rangle=\langle P_Mx,v\rangle=g(P_Mx)
\qquad (x\in H).
$$

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5　解答。** 反例 6.5 中的估计 $|h(x)|\le\|x\|_2/\sqrt3$ 说明 $h$ 连续，故其零集 $M$ 在 $V$ 中闭。它是线性子空间，且 $h(e_1)=i/2\ne 0$，所以 $M\ne V$。

若有非零的 $z\in M^\perp$，则 $h(z)\ne 0$；否则 $z\in M$，从而 $z$ 与自身正交。对任意 $x\in V$，向量 $x-\frac{h(x)}{h(z)}z$ 属于 $M$，所以它与 $z$ 的内积为零。整理得
$$
h(x)=\frac{h(z)}{\|z\|_2^2}\langle x,z\rangle
    =\left\langle x,\frac{\overline{h(z)}}{\|z\|_2^2}z\right\rangle.
$$
这得到 $h$ 在 $V$ 中的表示向量，与反例 6.5 矛盾。因此 $M^\perp=\{0\}$。

再设某个 $x\in V\setminus M$ 有最近点 $m_0\in M$，记 $r=x-m_0$。任取非零 $v\in M$，置 $t=\langle r,v\rangle/\|v\|_2^2$，则 $\langle r-tv,v\rangle=0$。由于 $m_0+tv\in M$，由正交时的平方范数公式得到
$$
\|x-(m_0+tv)\|_2^2
=\|r-tv\|_2^2
=\|r\|_2^2-|t|^2\|v\|_2^2.
$$
最近点的性质迫使 $t=0$。这对每个非零 $v\in M$ 成立，故 $r\in M^\perp=\{0\}$。于是 $x=m_0\in M$，矛盾。

</div>

<div data-mb-solution="ch06-ex06-answer" data-mb-for="ch06-ex06">

**练习 6.6　解答。** 取题设的标准内积及其诱导范数。对每个 $u\in\mathbb C^2$，有
$$
\operatorname{Re}a(u,u)=2\|u\|^2+\operatorname{Re}((1+i)u_2\overline{u_1})
\ge 2\|u\|^2-\sqrt2\,|u_1||u_2|
\ge \left(2-\frac{1}{\sqrt2}\right)\|u\|^2.
$$
取 $u_1=1$、$u_2=-(1-i)/\sqrt2$，则两坐标模相同且交叉项是负实数 $-\sqrt2$，两条估计同时取等。因此最佳常数为 $\alpha=2-1/\sqrt2$。

右端的表示向量是 $f=(3+i,2)$，所以 $Au=f$ 给 $2u_2=2$ 和 $2u_1+(1+i)u_2=3+i$，解为 $(1,1)$。其范数为 $\sqrt2$，满足 $\sqrt2\le\sqrt{14}/(2-1/\sqrt2)$，右边正是定理给出的 $\|f\|/\alpha$。

</div>

<div data-mb-solution="ch06-ex07-answer" data-mb-for="ch06-ex07">

**练习 6.7　解答。** 若 $a_0$ 的有界常数为 $M$，则 $a=a_0+c$ 的有界常数可取 $M+\delta$，且
$$
\operatorname{Re}a(v,v)\ge\alpha\|v\|^2-|c(v,v)|\ge(\alpha-\delta)\|v\|^2.
$$
由定理 6.7，$a_0$ 与 $a$ 都给出唯一解。减去两个等式，可得 $a(u-u_0,v)=-c(u_0,v)$。右端是范数至多 $\delta\|u_0\|$ 的有界共轭线性泛函，所以对 $a$ 的稳定估计给出 $\|u-u_0\|\le\delta\|u_0\|/(\alpha-\delta)$。

在 $H=\mathbb C$ 上取 $a_0(u,v)=\alpha u\overline v$、$c=-a_0$、$\ell(v)=\overline v$。这时 $\delta=\alpha$，新方程左侧恒为零，而取 $v=1$ 时右端为一，故无解。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 若 $p\in D$，则 $S\setminus\{p\}$ 是开集：对任意 $q\ne p$，开球 $B(q,d(q,p)/2)$ 不含 $p$。这个补集也是稠密的。否则有非空开集与它不相交，该开集只能是 $\{p\}$，与 $p$ 不是孤立点矛盾。

若 $D$ 为空，其补集就是 $S$。若 $D$ 非空，将它列为 $p_1,p_2,\ldots$；有限时可重复列出其中的点。于是
$$
S\setminus D=\bigcap_{n=1}^{\infty}(S\setminus\{p_n\}).
$$
空间 $S$ 完备，右边各集合稠密且开，由定理 7.2，$S\setminus D$ 稠密。

若 $S$ 本身至多可数，取 $D$ 为 $S$ 中所有非孤立点组成的集合。它满足上面的条件，所以其补集，也就是孤立点集合，在 $S$ 中稠密。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 取值和积分都是线性的。对闭区间上的连续实函数，Riemann 积分的绝对值不超过区间长度乘函数绝对值的上界。因此
$$
|A_nf|\le n\frac1n\|f\|_\infty=\|f\|_\infty,\qquad
|\delta_0f|\le\|f\|_\infty.
$$
这说明两类泛函都有界。用常值函数 $f=1$ 检验，得到 $\|A_n\|=\|\delta_0\|=1$。又因为
$$
|A_nf-\delta_0f|
=\left|n\int_0^{1/n}(f(t)-f(0))\,dt\right|
\le \sup_{0\le t\le 1/n}|f(t)-f(0)|,
$$
而 $f$ 在 $0$ 处连续，所以 $A_nf\to\delta_0f$。

三角不等式给出 $\|A_n-\delta_0\|\le 2$。为求下界，固定 $n$，对 $0<a<1/n$ 取
$$
g_a(t)=\min\{2t/a-1,1\}.
$$
则 $\|g_a\|_\infty=1$、$g_a(0)=-1$。$g_a$ 在 $[0,a]$ 上的积分为零，在 $[a,1/n]$ 上恒为 $1$，故
$$
A_ng_a=1-na,\qquad (A_n-\delta_0)g_a=2-na.
$$
令 $a$ 趋于零，得到 $\|A_n-\delta_0\|=2$。

该范数不能达到。若 $\|f\|_\infty\le 1$ 且 $|A_nf-f(0)|=2$，则 $A_nf$ 与 $f(0)$ 必须分别等于 $[-1,1]$ 的两个端点。必要时以 $-f$ 替换 $f$，可设 $f(0)=1$、$A_nf=-1$。由连续性，可取 $0<b<1/n$，使 $f$ 在 $[0,b]$ 上非负；其余点均有 $f\ge -1$。于是 $A_nf\ge -1+nb>-1$，矛盾。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 趋零的序列有界，且逐项相加或数乘仍趋零。上确界范数的范数性质来自逐坐标应用实数绝对值的范数性质。

设 $(x^{(j)})$ 是 $c_0$ 中的 Cauchy 序列。因为
$$
|x_k^{(j)}-x_k^{(\ell)}|\le \|x^{(j)}-x^{(\ell)}\|_\infty,
$$
每个坐标都在 $\mathbb R$ 中收敛，记极限为 $x_k$。给定 $\varepsilon>0$，取 $J$，使 $j,\ell\ge J$ 时上式右端小于 $\varepsilon/2$。固定 $j\ge J$，对每个 $k$ 令 $\ell\to\infty$，得 $|x_k^{(j)}-x_k|\le\varepsilon/2$。因为这个固定的 $x^{(j)}$ 属于 $c_0$，当 $k$ 足够大时，$|x_k^{(j)}|<\varepsilon/2$，于是 $|x_k|<\varepsilon$。这证明 $x=(x_k)$ 属于 $c_0$。再对所有 $k$ 取上确界，得到 $\|x^{(j)}-x\|_\infty\le\varepsilon/2$ 对 $j\ge J$ 成立，故 $c_0$ 完备。

对任意 $x\in c_0$，保留前 $m$ 项、把其余项置零，得到一个属于 $c_{00}$ 的序列。它与 $x$ 的距离是 $\sup_{k>m}|x_k|$，随 $m\to\infty$ 趋于零，所以 $c_{00}$ 稠密。

$T_n$ 线性，且 $|T_nx|\le n\|x\|_\infty$。例 7.7 中的 $e_n$ 仍属于 $c_0$ 的闭单位球，故 $\|T_n\|=n$。取 $x_k=k^{-1/2}$，则 $x\in c_0$，但 $T_nx=\sqrt n$ 无界。相比之下，对每个 $x\in c_{00}$，相应取值序列最终恒为零。因此，即使定义域完备，只在稠密子集上点态有界也不能推出一致有界。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 对每个 $x\in X$，序列 $(T_nx)$ 在 $Y$ 中收敛，所以它有界：足够靠后的项距极限不超过 $1$，其余只有有限项。因此这族算子在整个 $X$ 上点态有界。由定理 7.5，存在 $M\ge 0$，使 $\|T_n\|\le M$ 对所有 $n$ 成立。

对 $x,y\in X$ 和标量 $a,b$，在线性等式 $T_n(ax+by)=aT_nx+bT_ny$ 中取范数意义下的极限，得到 $T(ax+by)=aTx+bTy$。这里加法和数乘保极限，由范数的三角不等式和齐次性可得。又因为 $\|T_nx\|_Y\le M\|x\|_X$，而范数连续，取极限给出 $\|Tx\|_Y\le M\|x\|_X$。所以 $T$ 有界线性，且 $\|T\|\le M$。

现在给定 $\varepsilon>0$，取 $\delta=\varepsilon/[3(1+2M)]$。以 $K$ 中各点为中心、半径为 $\delta$ 的开球覆盖 $K$。由紧性，可选有限多个中心 $x_1,\ldots,x_s\in K$，使这些球仍覆盖 $K$。在这有限多个点上，取共同的 $N$，使 $n\ge N$ 时
$\|T_nx_i-Tx_i\|_Y<\varepsilon/3$ 对每个 $i$ 成立。对任意 $x\in K$，选满足 $\|x-x_i\|_X<\delta$ 的中心，便有
$$
\begin{aligned}
\|T_nx-Tx\|_Y
&\le \|T_n(x-x_i)\|_Y+\|T_nx_i-Tx_i\|_Y+\|T(x_i-x)\|_Y\\
&\le 2M\delta+\varepsilon/3.
\end{aligned}
$$
右端小于 $\varepsilon$，并且与 $x$ 无关。对 $x\in K$ 取上确界，即得一致收敛。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 对每个正整数 $m$，取
$$
E_m=\{x\in X:\|T_\alpha x\|_Y\le m\text{ 对所有 }\alpha\in A\text{ 成立}\},
\qquad G_m=X\setminus E_m.
$$
由定理 7.5 证明中的连续性估计，各 $E_m$ 是闭集，所以 $G_m$ 是开集。

若某个 $E_m$ 含有开球 $B_X(x_0,r)$，则对 $\|h\|_X<r$，可在 $x_0+h$ 和 $x_0$ 处作差，得到式 (7.1) 的估计 $\|T_\alpha h\|_Y\le 2m$。对每个闭单位球中的 $x$ 取 $h=(r/2)x$，便有 $\|T_\alpha x\|_Y\le 4m/r$，从而 $\|T_\alpha\|\le 4m/r$ 对所有 $\alpha$ 成立。这与算子范数集合无界矛盾。因此每个 $E_m$ 的内部都为空，它的补集 $G_m$ 稠密。

一个点 $x$ 属于 $\bigcap_{m=1}^{\infty}G_m$，当且仅当对每个正整数 $m$，都有某个 $\alpha$ 使 $\|T_\alpha x\|_Y>m$。这正是题中上确界等于 $+\infty$ 的条件。由于 $X$ 的范数度量完备，定理 7.2 说明这个交集在 $X$ 中稠密。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** $X$ 的完备性见第一章定理 1.9；练习 1.3 已核对条件 $f(0)=0$ 所定子空间 $Y$ 的完备性。

由定义，$(Tf)(0)=0$，而且 $T$ 线性，并满足
$$
\|Tf\|_\infty\le \|f\|_\infty+|f(0)|\le 2\|f\|_\infty .
$$
对任意 $g\in Y$，有 $Tg=g$，所以 $T$ 满射。

固定 $g\in Y$。它的全部原像都是 $g+a$，其中 $a$ 是任意实常数：$Tf=g$ 蕴含 $f=g+f(0)$，反之 $T(g+a)=g$。连续实函数 $g$ 在闭区间上取得最小值 $m$ 和最大值 $M$。对任意 $a$，
$$
\|g+a\|_\infty=\max\{|M+a|,|m+a|\}\ge \frac{M-m}{2}.
$$
最后一个不等式来自 $M-m\le |M+a|+|m+a|$。选 $a=-(M+m)/2$ 时恰好取等号。因此
$$
T(B_X(0,r))
=\left\{g\in Y:\max_{t\in[0,1]} g(t)-\min_{t\in[0,1]}g(t)<2r\right\}.
$$

若 $\|g\|_\infty<r$，则 $M-m\le 2\|g\|_\infty<2r$，所以像包含 $B_Y(0,r)$。而 $g(t)=r\sin(2\pi t)$ 属于 $Y$，范数等于 $r$，最大值与最小值之差等于 $2r$。它属于任何半径大于 $r$ 的同心开球，却不属于上面的像。因此最大的同心开球是 $B_Y(0,r)$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 对每个 $y\in Y$，满射性保证取下确界的集合非空，故 $0\le p(y)<\infty$。取 $x=0$ 可得 $p(0)=0$。由第二章的算子范数估计，对每个满足 $Tx=y$ 的 $x$ 都有 $\|y\|_Y\le\|T\|\|x\|_X$，取下确界便得 $\|y\|_Y\le\|T\|p(y)$。因此 $p(y)=0$ 蕴含 $y=0$。

若标量 $\lambda\ne 0$，则 $x\mapsto\lambda x$ 把 $y$ 的原像集合双射到 $\lambda y$ 的原像集合，故 $p(\lambda y)=|\lambda|p(y)$。$\lambda=0$ 时由 $p(0)=0$ 得到同一等式。任给 $y,z\in Y$ 和 $\varepsilon>0$，可选 $Tx=y$、$Tw=z$，使 $\|x\|_X<p(y)+\varepsilon/2$、$\|w\|_X<p(z)+\varepsilon/2$。由于 $T(x+w)=y+z$，
$$
p(y+z)\le\|x+w\|_X<p(y)+p(z)+\varepsilon .
$$
令 $\varepsilon$ 趋于零，即得三角不等式。所以 $p$ 是范数。

若 $y\in T(B_X(0,r))$，则存在范数小于 $r$ 的原像，故 $p(y)<r$。反之，若 $p(y)<r$，由下确界的定义，必存在一个范数小于 $r$ 的原像。因此 $y\in T(B_X(0,r))$。

$X,Y$ 都是 Banach 空间，且 $T$ 有界、线性、满射，所以定理 8.4 给出 $c>0$，使 $B_Y(0,cr)\subset T(B_X(0,r))$ 对所有 $r>0$ 成立。只要 $r>\|y\|_Y/c$，便有 $p(y)<r$。令 $r$ 从上方趋于 $\|y\|_Y/c$，结合先前的下界得到
$$
\frac{\|y\|_Y}{1+\|T\|}\le p(y)\le\frac{\|y\|_Y}{c}.
$$
两个比较常数均为正，即使 $Y=\{0\}$ 也适用。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 设下界成立，取任意 $y\in\overline{T(X)}$，闭包取在 $Y$ 中。可选 $x_n\in X$ 使 $Tx_n\to y$。由线性性和下界，
$$
\|x_n-x_k\|_X\le m^{-1}\|Tx_n-Tx_k\|_Y .
$$
右端在 $n,k$ 同时趋于无穷时趋于零，所以 $(x_n)$ 是 Cauchy 列。由 $X$ 完备，存在 $x\in X$ 使 $x_n\to x$。有界性给出 $\|Tx_n-Tx\|_Y\le\|T\|\|x_n-x\|_X\to0$，故 $y=Tx\in T(X)$。因此 $T(X)$ 是闭的。这里不需要 $Y$ 完备。

反过来，设 $Y$ 完备，且 $R=T(X)$ 在 $Y$ 中闭。赋予 $R$ 从 $Y$ 继承的范数，则 $R$ 完备：$R$ 中的 Cauchy 列在 $Y$ 中收敛，而闭性保证极限留在 $R$ 中。把 $T$ 的目标空间改为 $R$，就得到 Banach 空间之间的有界线性双射。由定理 8.5，其逆 $S:R\to X$ 有界。对每个 $x\in X$，
$$
\|x\|_X=\|S(Tx)\|_X\le\|S\|\|Tx\|_Y .
$$
取 $m=(1+\|S\|)^{-1}>0$，即得所需下界；这个选择不必排除零空间。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 固定 $y\in B_Y(0,\rho)$，选实数 $a$ 使 $\|y\|_Y/\rho<a<1$。令
$$
a_1=a,\qquad a_k=(1-a)2^{-k}\quad(k\ge 2).
$$
这些数都为正，并且 $\sum_{k=1}^\infty a_k=a+(1-a)/2<1$。

按引理 8.3 证明中的缩放，对每个 $k$ 都有 $B_Y(0,\rho a_k)\subset\overline{T(B_X(0,a_k))}$。令 $e_0=y$，则 $\|e_0\|_Y<\rho a_1$。若已有 $\|e_{k-1}\|_Y<\rho a_k$，就用缩放后的包含式选取 $x_k\in B_X(0,a_k)$，使
$$
e_k=e_{k-1}-Tx_k,\qquad \|e_k\|_Y<\rho a_{k+1}.
$$
这既给出下一步所需的条件，也保证 $e_k\to 0$。

部分和 $s_n=\sum_{k=1}^n x_k$ 满足 $\|s_n-s_m\|_X\le\sum_{k=m+1}^{n}a_k$（$n>m$）。因为 $\sum a_k$ 收敛，$(s_n)$ 是 Cauchy 列。$X$ 完备，所以 $s_n\to x\in X$，且
$$
\|x\|_X\le\sum_{k=1}^{\infty}a_k<1.
$$
又因 $T$ 有界，$Ts_n\to Tx$，而 $Ts_n=y-e_n\to y$。因此 $Tx=y$，所求包含成立。

左边一般不能换成闭球。取 $X=Y=\mathbb R$，用绝对值范数，令 $T$ 为恒等映射，取 $\rho=1$。假设成立，因为 $\overline{T((-1,1))}=[-1,1]$。但闭单位球中的点 $1$ 不属于 $T((-1,1))$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 积分范数的定义与验证见第一章例 1.13。

恒等映射为线性双射，且 $\|f\|_1\le\|f\|_\infty$，故有界。取 $f_n(t)=t^n$，则 $\|f_n\|_\infty=1$，而 $\|f_n\|_1=1/(n+1)\to0$，所以逆映射不可能有界。

第一章练习 1.5 已给出一个在积分范数下为 Cauchy 列而在 $C[0,1]$ 中不收敛的例子，因此目标空间不完备。定理 8.4 要求两端都完备，此处不适用。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 若图像闭合，且 $z_n\to0$、$Tz_n\to y$，则由定义 9.1，$(0,y)$ 在图像上，故 $y=T0=0$。

反过来，假设题中的零点判据成立。任取 $x_n\to x$ 且 $Tx_n\to y$，令 $z_n=x_n-x$。则 $z_n\to0$，由线性性，$Tz_n\to y-Tx$，所以 $y-Tx=0$。再次使用定义 9.1，得到图像闭合。

现在设 $Y$ 有限维，且图像闭合。若 $T$ 无界，则对每个正整数 $n$ 都可以选取 $x_n\in X$，使得 $\|Tx_n\|_Y>n\|x_n\|_X$。特别地，$Tx_n\ne0$。取
$$
z_n=\frac{x_n}{\|Tx_n\|_Y}.
$$
于是 $\|z_n\|_X<1/n$，而 $\|Tz_n\|_Y=1$。为核对有限维单位球面的紧性，取一组基 $v_1,\ldots,v_d$，以 $P(c)=\sum_i c_i v_i$ 表示坐标同构。由三角不等式 $\|P(c)\|_Y\le (\sum_i\|v_i\|_Y)\|c\|_2$，故这个范数关于坐标连续；在欧氏单位球面上它因 $P$ 单射处处为正，而该球面紧（复数坐标按实、虚部处理），故有正的最小值。缩放即得 $b\|c\|_2\le\|P(c)\|_Y$ 对某个 $b>0$ 成立。于是 $\{c:\|P(c)\|_Y=1\}$ 在欧氏坐标下闭且有界，故紧；它的连续像正是 $Y$ 的单位球面。于是 $(Tz_n)$ 有收敛子列，极限 $y$ 满足 $\|y\|_Y=1$。对应的输入子列仍趋向零，由零点判据应有 $y=0$，矛盾。因此 $T$ 有界。若 $Y=\{0\}$，则 $T$ 本来就是有界的零算子。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** $\|x\|_T$ 非负，且若它为零，则 $\|x\|_X=0$，从而 $x=0$。由 $T$ 线性，$\|\alpha x\|_T=|\alpha|\|x\|_T$；对 $x,z\in M$，将三角不等式分别用在 $x+z$ 和 $Tx+Tz$ 上，得到 $\|x+z\|_T\le\|x\|_T+\|z\|_T$。因此这是范数。

映射 $x\mapsto(x,Tx)$ 是从 $M$ 到 $\Gamma(T)$ 的线性双射；在乘积范数下，$\|(x,Tx)\|_\times=\|x\|_T$，故为等距映射。若图像闭合，则由引理 9.3，在 $X,Y$ 都为 Banach 空间的条件下图像完备，从而 $(M,\|\cdot\|_T)$ 完备。

反过来，若 $(M,\|\cdot\|_T)$ 完备，设 $x_n\in M$，$x_n\to x$ 在 $X$ 中成立，且 $Tx_n\to y$ 在 $Y$ 中成立。两个分量都是 Cauchy 序列，因此 $(x_n)$ 在 $\|\cdot\|_T$ 下是 Cauchy 序列，有极限 $z\in M$。按该范数的定义，$x_n\to z$ 在 $X$ 中成立，$Tx_n\to Tz$ 在 $Y$ 中成立。由极限唯一，$x=z\in M$ 且 $y=Tz=Tx$。由定义 9.1，图像闭合。

对微分算子，两个环境空间都取 Banach 空间 $C(I)$，而例题 9.6 已经证明图像在 $C(I)\times C(I)$ 中闭合。因此 $C^1(I)$ 在 $\|\cdot\|_D$ 下完备。由 $\|Df\|_\infty\le\|f\|_D$，算子范数至多为 $1$。用例题 9.6 的 $u_n$，有
$$
\frac{\|Du_n\|_\infty}{\|u_n\|_D}
=\frac{1}{1+\|u_n\|_\infty}
\ge \frac{1}{1+1/n}.
$$
令 $n\to\infty$，得到算子范数至少为 $1$，所以 $\|D\|=1$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** $S$ 的单射性保证每个 $x\in R$ 有唯一原像，$S$ 的线性性保证 $T$ 线性。设 $x_n\in R$，$x_n\to x$ 在 $X$ 中成立，且 $Tx_n\to y$ 在 $Y$ 中成立。由 $S$ 的有界性，
$$
x_n=S(Tx_n)\longrightarrow Sy .
$$
于是 $x=Sy\in R$，并且 $Tx=y$。由定义 9.1，图像在 $X\times Y$ 中闭合。

若 $R$ 在 $X$ 中闭合，则 $R$ 中的 Cauchy 序列先在 Banach 空间 $X$ 中收敛，极限又因闭性而留在 $R$，所以 $R$ 完备。图像在 $R\times Y$ 中也闭合，因为在该乘积中的收敛也是在 $X\times Y$ 中的收敛。现在 $T$ 是定义在整个 Banach 空间 $R$ 上的线性算子，目标 $Y$ 也是 Banach 空间。由定理 9.4，$T$ 有界。

若 $T$ 有界，任取在 $X$ 中收敛到 $x$ 的序列 $x_n\in R$。对某个常数 $C\ge0$，有
$$
\|Tx_n-Tx_m\|_Y\le C\|x_n-x_m\|_X.
$$
所以 $(Tx_n)$ 在 $Y$ 中是 Cauchy 序列，并由完备性收敛到某个 $y\in Y$。利用已证的图像在 $X\times Y$ 中的闭性，得到 $x\in R$。因此 $R$ 闭合。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 考虑线性双射 $J:(E,\|\cdot\|_a)\to(E,\|\cdot\|_b)$，$Jf=f$。若 $f_n\to f$ 按 $\|\cdot\|_a$ 成立，且 $Jf_n\to g$ 按 $\|\cdot\|_b$ 成立，那么对任意固定的 $s\in A$，点值泛函在两种范数下的连续性分别给出
$$
f_n(s)\longrightarrow f(s),\qquad f_n(s)\longrightarrow g(s).
$$
标量极限唯一，故 $f(s)=g(s)$。因为这对每个 $s\in A$ 都成立，所以 $f=g$，也就是 $Jf=g$。

由定义 9.1，$J$ 有闭图像。两个赋范空间按题设都完备，故定理 9.4 给出正的上界常数 $C$，使 $\|f\|_b\le C\|f\|_a$。定理 8.5 适用于 Banach 空间之间的有界线性双射，因此 $J^{-1}$ 也有界。取一个正的上界常数 $K$，使 $\|f\|_a\le K\|f\|_b$，再令 $c=1/K$，即得所需的双边估计。

在 $C(I)$ 上，一致范数是完备范数，且 $|f(s)|\le\|f\|_\infty$ 保证每个点值泛函连续。因此，可把一致范数与题述的另一个范数分别作为上述两种范数，得到它们等价。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 例题 9.7 中的 $u_n$ 都在 $C^1(I)$ 中，因此 $Fu_n=Lu_n=1$，同时 $\|u_n\|_\infty\le1/n$。于是 $(u_n,Fu_n)\to(0,1)$，但 $F0=0$。由定义 9.1，$F$ 的图像不闭合。

$\|f\|_\ast$ 非负且只在 $f=0$ 时为零，因为它不小于 $\|f\|_\infty$。齐次性来自一致范数的齐次性和 $F$ 的线性性；把三角不等式分别用在一致范数项和标量绝对值项上，就得到 $\|\cdot\|_\ast$ 的三角不等式。因此 $\|\cdot\|_\ast$ 是范数。

检验 $J$ 的图像时，设 $f_n\to f$ 按一致范数成立，且 $Jf_n\to g$ 按 $\|\cdot\|_\ast$ 成立。由于 $\|f_n-g\|_\infty\le\|f_n-g\|_\ast$，第二个收敛也推出 $f_n\to g$ 按一致范数成立。因此 $f=g$，即 $Jf=g$。由定义 9.1，$J$ 的图像闭合。然而，$u_n$ 在定义域中趋向零，$\|Ju_n\|_\ast=\|u_n\|_\infty+1\ge1$，所以 $J$ 不连续。

同一列 $(u_n)$ 在目标空间中是 Cauchy 序列，因为 $F(u_n-u_m)=0$，从而
$$
\|u_n-u_m\|_\ast=\|u_n-u_m\|_\infty\le \frac1n+\frac1m .
$$
若该序列在陪域中收敛到 $g$，则也一致收敛到 $g$。由极限的唯一性，$g=0$，这与 $\|u_n\|_\ast\ge1$ 矛盾。因此陪域不完备，而定义域仍为 Banach 空间。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 固定正整数 $N$。有限和可以逐项取极限，故
$$
\sum_{j=1}^N|a_j|^2
=\lim_{n\to\infty}\sum_{j=1}^N|x_j^{(n)}|^2\le R^2.
$$
左端随着 $N$ 增加而不减，且有统一上界，故 $\sum_{j\ge1}|a_j|^2\le R^2$，也就是 $a\in\ell^2(\mathbb F)$ 且 $\|a\|_2\le R$。

固定 $h\in\ell^2(\mathbb F)$，令 $h^{[N]}$ 为只保留 $h$ 前 $N$ 项的截断。则
$$
|\langle x^{(n)}-a,h\rangle|
\le |\langle x^{(n)}-a,h^{[N]}\rangle|+2R\|h-h^{[N]}\|_2.
$$
后一项随 $N\to\infty$ 趋于零，且与 $n$ 无关。固定 $N$ 后，第一项由前 $N$ 个坐标的收敛性趋于零。由此得到对任意 $h$ 的内积收敛，再由式 (10.2) 得弱收敛。

对于 $n e_n$，沿任何子列的固定坐标仍趋于零，因此若有弱极限，该极限的每个坐标都为零。可是固定 $h=(1/j)_{j\ge1}\in\ell^2(\mathbb F)$，有 $\langle n e_n,h\rangle=1$ 对所有 $n$ 成立，不可能在子列上收敛到 $\langle 0,h\rangle=0$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 由 $\|Du\|_2\le(\sup_j|s_j|)\|u\|_2$，$D$ 确实有定义且有界线性。假设 $s_j\to0$，令 $u^{(n)}\rightharpoonup0$。由命题 10.3，取有限 $R$ 使 $\|u^{(n)}\|_2\le R$。固定 $N$ 后，
$$
\|Du^{(n)}\|_2^2
\le \sum_{j=1}^{N}|s_j|^2|u_j^{(n)}|^2
    +R^2\sup_{j>N}|s_j|^2.
$$
利用统一上界，先选充分大的 $N$ 使第二项充分小；随后令 $n\to\infty$，由于每个坐标均为连续线性泛函，第一项趋于零。因此 $\|Du^{(n)}\|_2\to0$。

反之，例题 10.4 已知 $e_n\rightharpoonup0$，由题中的性质应有 $\|De_n\|_2\to0$。但 $\|De_n\|_2=|s_n|$，故 $s_n\to0$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 逐项的三角不等式与齐次性保证绝对可和数列组成线性空间，且绝对值之和满足范数公理。再验证完备性：若 $(u^{(n)})$ 是 Cauchy 列，每个坐标列都 Cauchy，因为 $|u_j^{(n)}-u_j^{(m)}|\le\|u^{(n)}-u^{(m)}\|_1$。记对应标量极限为 $u_j$。给定 $\varepsilon>0$，取 $N$ 使 $n,m\ge N$ 时差的范数小于 $\varepsilon$。固定 $n\ge N$ 和有限的 $L$，把前 $L$ 项的和取 $m\to\infty$，得 $\sum_{j=1}^L|u_j^{(n)}-u_j|\le\varepsilon$。令 $L\to\infty$ 得全和仍不超过 $\varepsilon$。于是 $u-u^{(n)}$ 绝对可和，故 $u$ 也绝对可和，且 $\|u^{(n)}-u\|_1\le\varepsilon$。这证明了完备性。

每个 $e_n$ 的范数都是 $1$。若存在 $e_{n_k}\rightharpoonup u$，对每个固定的坐标泛函 $g_j(v)=v_j$，有 $|g_j(v)|\le\|v\|_1$，且 $g_j(e_{n_k})$ 最终为零。因此 $u_j=0$ 对所有 $j$ 成立，只可能有 $u=0$。

然而 $g(v)=\sum_{j\ge1}v_j$ 是有界线性泛函：级数绝对收敛，且 $|g(v)|\le\|v\|_1$。它对每个 $e_{n_k}$ 都取值 $1$，并不趋向 $g(0)=0$，所以这样的子列不存在。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 设 $(u^{(n)})$ 在上确界范数下为 Cauchy 列。由 $\left|u_j^{(n)}-u_j^{(m)}\right|\le\|u^{(n)}-u^{(m)}\|_\infty$，存在逐坐标极限 $u_j$。给定 $\varepsilon>0$，取 $N$ 使 $n,m\ge N$ 时差的范数小于 $\varepsilon/3$。固定 $n\ge N$，在每个坐标令 $m\to\infty$，得 $|u_j^{(n)}-u_j|\le\varepsilon/3$ 对所有 $j$ 成立。又因 $u^{(N)}$ 的坐标趋零，充分大的 $j$ 有 $|u_j|\le |u_j^{(N)}|+\varepsilon/3<2\varepsilon/3$。这证明 $u\in c_0(\mathbb F)$；对 $j$ 取上确界也得到 $\|u^{(n)}-u\|_\infty\le\varepsilon/3$。故 $c_0(\mathbb F)$ 完备。

给定 $f\in c_0(\mathbb F)^*$ 和正整数 $L$，对每个 $j\le L$ 选取模为 $1$ 的标量 $\alpha_j$ 使 $\alpha_j f(e_j)=|f(e_j)|$；当 $f(e_j)=0$ 时取 $\alpha_j=1$。有限和 $v_L=\sum_{j=1}^L\alpha_j e_j$ 属于 $c_0(\mathbb F)$，且 $\|v_L\|_\infty=1$。因此
$$
\sum_{j=1}^L |f(e_j)|=f(v_L)\le\|f\|.
$$
这些非负部分和递增有界，故全和不超过 $\|f\|$，从而 $f(e_n)\to0$。这对每个 $f$ 成立，所以 $e_n\rightharpoonup0$。

取 $x=e_1$，$x_n=e_1+e_{n+1}$。由泛函线性性可知 $x_n\rightharpoonup x$；同时 $\|x_n\|_\infty=\|x\|_\infty=1$，但 $\|x_n-x\|_\infty=1$，不能按范数收敛。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 固定 $u\in C$，记 $d=u-u_*$。对于实数 $t\in(0,1)$，由凸性 $u_*+td\in C$。用内积展开两个平方范数（复情形对交叉项取实部），得到
$$
J(u_*+td)=(1-t)J(u_*)+tJ(u)
          -t(1-t)\bigl(\|Td\|_K^2+\lambda\|d\|_H^2\bigr).
$$
由最小性 $J(u_*)\le J(u_*+td)$，整理并除以 $t>0$，得
$$
J(u)-J(u_*)\ge (1-t)\bigl(\|Td\|_K^2+\lambda\|d\|_H^2\bigr).
$$
令 $t$ 从右趋向零即得所求。将结论用在满足 $J(u_n)\to J(u_*)$ 的可行序列上，有 $0\le\lambda\|u_n-u_*\|_H^2\le J(u_n)-J(u_*)\to0$。因为 $\lambda>0$，这给出范数收敛。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** $T^*$ 的线性性来自复合对 $g$ 的线性性，且
$$
|(T^*g)(x)|=|g(Tx)|\le\|g\|\|T\|\|x\|.
$$
所以 $T^*g$ 确实有界，$\|T^*\|\le\|T\|$。反过来，由引理 10.2，
$$
\|Tx\|=\sup_{\|g\|\le1}|g(Tx)|\le\|T^*\|\|x\|.
$$
取 $X$ 的闭单位球上的上确界，给出 $\|T\|\le\|T^*\|$。

对任意 $\Phi\in X^{**}$，映射 $g\mapsto\Phi(T^*g)$ 线性，且绝对值至多为 $\|\Phi\|\|T^*\|\|g\|$；于是 $T^{**}$ 有定义、线性且有界。逐点计算得到
$$
(T^{**}J_Xx)(g)=(J_Xx)(T^*g)=g(Tx)=(J_YTx)(g).
$$
因此 $T^{**}J_X=J_YT$。

若 $S:Y\to X$ 是 $T$ 的有界线性逆，则 $T^*$、$S^*$ 互为逆：复合两次即为与恒等映射复合。因此 $T^{**}$ 与 $S^{**}$ 也互为逆。由于 $T$ 满射，上述恒等式给出 $J_Y(Y)=T^{**}(J_X(X))$。$T^{**}$ 是从 $X^{**}$ 到 $Y^{**}$ 的双射，所以 $J_Y(Y)=Y^{**}$ 当且仅当 $J_X(X)=X^{**}$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** 设 $X$ 反射，给定 $\Lambda\in X^{***}$，令 $f(x)=\Lambda(J_Xx)$。$f$ 线性，且 $|f(x)|\le\|\Lambda\|\|x\|$，故 $f\in X^*$。对任意 $\Phi\in X^{**}$，由反射性有 $\Phi=J_Xx$，于是
$$
(J_{X^*}f)(\Phi)=\Phi(f)=f(x)=\Lambda(J_Xx)=\Lambda(\Phi).
$$
因此 $\Lambda=J_{X^*}f$；而 $X^*$ 总是 Banach 空间，所以 $X^*$ 反射。

反过来，设 $X^*$ 反射。若 $J_X(X)$ 不是 $X^{**}$ 全体，由命题 11.2 它仍是闭线性子空间，因为 $X$ 完备。引理 11.4 给出非零 $\Lambda\in X^{***}$，使 $\Lambda$ 在 $J_X(X)$ 上为零。由 $X^*$ 反射，存在 $f\in X^*$ 使 $\Lambda=J_{X^*}f$。现在对每个 $x\in X$，
$$
f(x)=(J_Xx)(f)=\Lambda(J_Xx)=0.
$$
于是 $f=0$，从而 $\Lambda=0$，矛盾。故 $J_X(X)=X^{**}$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** 由练习 10.4，任意 $f\in X^*$ 都满足 $\sum_j|f(e_j)|\le\|f\|$。所以 $f(s_N)=\sum_{j=1}^N f(e_j)$ 收敛。定义
$$
\Psi(f)=\lim_N f(s_N)=\sum_{j\ge1} f(e_j).
$$
极限保持线性，且 $|\Psi(f)|\le\|f\|$，故 $\Psi\in X^{**}$ 且 $\|\Psi\|\le1$。对每个正整数 $j$，坐标泛函 $g_j(u)=u_j$ 由 $|g_j(u)|\le\|u\|_\infty$ 和 $g_j(e_j)=1$ 得到 $\|g_j\|=1$。由于 $\Psi(g_j)=1$，有 $\|\Psi\|=1$。

若存在 $x\in X$ 使 $J_Xx=\Psi$，则 $x_j=g_j(x)=\Psi(g_j)=1$ 对所有 $j$ 成立，但常数列 $1$ 不属于 $c_0$。若某子列 $s_{N_k}\rightharpoonup x$，则对任意 $f\in X^*$，一方面 $f(s_{N_k})\to f(x)$，另一方面它是已收敛数列 $f(s_N)$ 的子列，故 $f(x)=\Psi(f)$。这将意味着 $J_Xx=\Psi$，同样矛盾。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 由 (11.2)，每个可行的 $u$ 都满足 $1\le\|a\|_q\|u\|_p$，所以最小可能的范数至少为 $\|a\|_q^{-1}$。令
$$
u_j^*=
\begin{cases}
\overline{a_j}|a_j|^{q-2}/\|a\|_q^q, & a_j\ne0,\\
0,& a_j=0.
\end{cases}
$$
因为 $(q-1)p=q$，
$$
\sum_j|u_j^*|^p=\frac{\sum_j|a_j|^q}{\|a\|_q^{qp}}=\|a\|_q^{-p}.
$$
所以 $u^*\in\ell^p$，且 $F_a(u^*)=\sum_j|a_j|^q/\|a\|_q^q=1$。这取到了下界。

若两个可行向量 $u,v$ 不同，则至少有一个坐标 $u_j\ne v_j$ 处
$$
\left|\frac{u_j+v_j}{2}\right|^p<\frac{|u_j|^p+|v_j|^p}{2}.
$$
若两边的坐标模长不同，这由三角不等式和 $t\mapsto t^p$ 在 $[0,\infty)$ 上的严格凸性得到；若模长相同而坐标不同，则展开 $|u_j+v_j|^2$ 可知其中点的模长严格小于原模长，再取 $p$ 次方。其余坐标至少满足非严格不等式。所以 $\|(u+v)/2\|_p^p<(\|u\|_p^p+\|v\|_p^p)/2$。而中点仍满足线性约束；若两者都是最小点，这与最小性矛盾，故达到者唯一。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** 若 $X^*=\{0\}$，由引理 10.2 得 $X=\{0\}$。否则，由 $X^*$ 可分，取单位球面上的稠密列 $(g_j)$（可使用引理 11.6 中归一化稠密列的构造）。由 $\|g_j\|=1$ 及算子范数的定义，存在 $\|x_j\|=1$ 使 $|g_j(x_j)|>1/2$：先在闭单位球中选取泛函值的模大于 $1/2$ 的点，再归一化这个非零向量。

令 $M=\overline{\operatorname{span}}\{x_j:j\ge1\}$。若 $M\ne X$，由引理 11.4 可取非零 $f\in X^*$ 使 $f|_M=0$，并将它归一化为 $\|f\|=1$。由稠密性取 $g_j$ 使 $\|g_j-f\|<1/2$。因为 $x_j\in M$，有
$$
|g_j(x_j)|=|(g_j-f)(x_j)|\le \|g_j-f\|\|x_j\|<1/2,
$$
与选取 $x_j$ 的条件矛盾。故 $M=X$；这些 $x_j$ 的有限有理线性组合（复情形使用 $\mathbb Q+i\mathbb Q$）组成可数稠密集。因此 $X$ 可分。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解。** 若 $r_{N+1}=0$，至多有 $N$ 个非零 $a_j$，取 $F=D$ 即可。否则逐次选取模最大的坐标，得不同的指标 $j_1,\ldots,j_{N+1}$，其中 $|a_{j_i}|=r_i$。最大值的选取是合法的：在每一步，剩余模长的上确界 $r$ 若为正，则仅有限个模长达到或超过 $r/2$，由 $a_j\to0$ 得知；这个非空有限集的最大值就是 $r$。

令 $F_0$ 只保留 $D$ 在 $j_1,\ldots,j_N$ 的输出，$N=0$ 时令 $F_0=0$。所有剩余的对角模长都不超过 $r_{N+1}$，故 $\|D-F_0\|\le r_{N+1}$；代入 $e_{j_{N+1}}$，等号成立。

对任意秩至多为 $N$ 的 $F$，令 $E=\operatorname{span}\{e_{j_1},\ldots,e_{j_{N+1}}\}$。$F|_E$ 从一个 $N+1$ 维空间映到维数至多为 $N$ 的像，所以其核包含非零向量。取其中一个单位向量 $x$，则
$$
\|(D-F)x\|_2^2=\|Dx\|_2^2
=\sum_{i=1}^{N+1}|a_{j_i}|^2|x_{j_i}|^2\ge r_{N+1}^2.
$$
故 $\|D-F\|\ge r_{N+1}$，而 $F_0$ 达到此下界。例如当 $a_{2j-1}=2^{-j-1}$、$a_{2j}=1/j$ 时，保留第一个坐标的误差为 $1$，保留第二个坐标才达到最佳秩一误差 $1/2$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解。** 和与复合都是有界线性算子。对任意有界 $(x_n)$，先用 $K$ 的紧性选取一个使 $Kx_{n_k}$ 按范数收敛的子列，再用 $L$ 的紧性在同一输入子列内选出使 $L$ 的输出也收敛的进一步子列。在最后一条子列上，两个输出都收敛，故和也收敛。命题 12.2 给出 $K+L$ 紧。

若 $(w_n)$ 在 $W$ 中有界，则由 $\|Aw_n\|\le\|A\|\|w_n\|$，$(Aw_n)$ 在 $X$ 中有界。用 $K$ 抽取收敛子列 $KAw_{n_k}\to y$，再用 $B$ 的连续性得到 $BKAw_{n_k}\to By$。命题 12.2 给出 $BKA$ 紧。两次都从紧性直接得到已有空间中的极限，未使用空间完备性。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解。** 由算子范数的定义，存在 $(x_n)$ 使 $\|x_n\|\le1$ 且 $\|Kx_n\|\to\|K\|$。定理 11.7 给出 $x_{n_k}\rightharpoonup x$ 且 $\|x\|\le1$。由定理 12.8，$Kx_{n_k}\to Kx$ 按范数成立，故 $\|Kx\|=\|K\|$。由于 $\|K\|>0$，$\|Kx\|\le\|K\|\|x\|$ 强制 $\|x\|\ge1$，所以 $\|x\|=1$。

在 $X=c_0(\mathbb F)$ 上取第十一章的泛函 $f(x)=\sum_{j\ge1}2^{-j}x_j$，视为从 $c_0$ 到 $\mathbb F$ 的算子。它非零且值域为一维，故由命题 12.4 知其紧。其范数为 $1$，但不存在满足 $\|x\|_\infty\le1$ 且 $|f(x)|=1$ 的向量，证明见第十一章推论 11.8 后的例子。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解。** 由
$$
\|T(x)\|_Y^2=\sum_{j\ge1}\frac{|x_j|^2}{j^2}
\le\|x\|_\infty^2\sum_{j\ge1}\frac{1}{j^2},
$$
$T$ 是有定义的有界线性算子，且 $Y=T(X)$ 为赋范线性子空间。令 $P_Nx$ 为 $x$ 的前 $N$ 项截断，并置 $T_N=T P_N$。$T_N$ 的像位于 $Y$ 中的有限维坐标子空间，故 $T_N$ 有限秩，且
$$
\|T-T_N\|\le\left(\sum_{j>N}\frac{1}{j^2}\right)^{1/2}\longrightarrow0.
$$

现在取 $x^{(N)}=(\underbrace{1,\ldots,1}_{N\ \text{项}},0,\ldots)$，则 $\|x^{(N)}\|_\infty=1$。$y^{(N)}=T(x^{(N)})$ 在 $\ell^2$ 中收敛到 $y=(1/j)_{j\ge1}$，所以它在继承 $\ell^2$ 范数的 $Y$ 中是 Cauchy 列。但是若 $y\in Y$，则有 $y_j=x_j/j$ 对某个 $x\in c_0$ 成立，迫使 $x_j=1$ 对每个 $j$ 成立，矛盾。由于在 $Y$ 中的范数收敛必蕴含在 $\ell^2$ 中的范数收敛，$(y^{(N)})$ 在 $Y$ 中没有收敛子列，也不在 $Y$ 中收敛。由命题 12.2，$T$ 不紧。这个例子中 $X$ 完备，而这里以算子的像空间作为陪域，故不满足定理 12.5 所要求的陪域完备性。若改用完备的 $\ell^2$ 作陪域，同一坐标公式定义的算子反而是紧的。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解。** 记 $h=1/m$、$v=Vf$。积分给出 $\|v\|_\infty\le\|f\|_\infty$，且 $|v(t)-v(s)|\le|t-s|\|f\|_\infty$，所以 $Vf$ 连续，$V$ 有界线性。插值算子线性，且每个插值点的取值是两个节点值的凸组合，所以 $\|I_m v\|_\infty\le\|v\|_\infty$。分段线性输出由 $m+1$ 个节点值决定，故 $I_m V$ 有界有限秩。

对任意小区间 $[a,b]$，$b-a=h$，令 $t=a+\theta h$，其中 $0\le\theta\le1$。由插值公式，
$$
\begin{aligned}
|v(t)-(I_m v)(t)|
&\le (1-\theta)|v(t)-v(a)|+\theta|v(t)-v(b)|\\
&\le 2\theta(1-\theta)h\|f\|_\infty
\le \tfrac{h}{2}\|f\|_\infty .
\end{aligned}
$$
所以 $\|V-I_m V\|\le h/2$。

为证下界，取第一个小区间的中点 $c=h/2$。给定 $0<\delta<c$，选连续实函数 $f_\delta$：在 $[0,c-\delta]$ 上取 $1$，在 $[c-\delta,c+\delta]$ 上线性地从 $1$ 降至 $-1$，在 $[c+\delta,1]$ 上取 $-1$。它的上确界范数为 $1$，复情形也可用这个实值函数作输入。由于 $(I_m v)(c)=(v(0)+v(h))/2$，
$$
\begin{aligned}
(Vf_\delta-I_m Vf_\delta)(c)
&=\tfrac12\left(\int_0^c f_\delta(s)\,\mathrm ds-\int_c^h f_\delta(s)\,\mathrm ds\right)\\
&=\tfrac12\bigl((c-\delta/2)-(-c+\delta/2)\bigr)
=\tfrac{h}{2}-\tfrac{\delta}{2}.
\end{aligned}
$$
令 $\delta$ 趋于零，给出 $\|V-I_m V\|\ge h/2$。故算子范数误差等于 $1/(2m)$，再由定理 12.5 和目标空间的完备性得 $V$ 紧。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解。** 算子对角元均为实数，因此对任意 $x,y$，有 $\langle Dx,y\rangle=\langle x,Dy\rangle$。由例题 12.10，对角元趋于零保证紧性。模长最大的对角元是 $-1$，故 $\|D\|=1$：算子范数至多为 $1$，而 $e_1$ 达到此上界。

单位向量上有
$$
q_D(x)=\sum_{j\ge1}(-1)^j j^{-1}|x_j|^2,\qquad \sum_{j\ge1}|x_j|^2=1 .
$$
所有系数均在区间 $[-1,1/2]$ 内，且两端点分别在 $j=1$ 与 $j=2$ 时取到。故 $q_D$ 在单位球面上的下确界为 $-1$，上确界为 $1/2$，分别由 $e_1,e_2$ 实现。只取二次型的上确界并不能得到 $\|D\|$。

每个对角元都是非零特征值，任何其他非零特征值也必等于某个对角元，因为若 $Dx=z x$ 且 $x_j\ne0$，则 $z=(-1)^j/j$。所有对角元非零，所以 $0$ 不是特征值。由推论 13.6，$\sigma(D)=\{(-1)^j/j:j\ge1\}\cup\{0\}$。也可直接核对零处：$y=(1/j)_{j\ge1}$ 属于 $\ell^2$，若 $Dx=y$，则 $x_j=(-1)^j$ 对每个 $j$ 成立，矛盾，所以 $D$ 不是满射。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解。** $S$ 在任意 $x\in\ell^2$ 上由 $(Sx)_1=0$、$(Sx)_{j+1}=x_j/j$ 定义，且 $\|Sx\|_2\le\|x\|_2$。把第 $N$ 个之后的输入坐标舍去，得到有限秩算子 $S_N$；逐项估计给出 $\|S-S_N\|\le 1/(N+1)$。所以 $S$ 紧。它不自伴，因为 $\langle S e_1,e_2\rangle=1$，而 $\langle e_1,S e_2\rangle=0$。

若 $Sx=0$，各个移位后的坐标给出 $x_j=0$，故零不是特征值。若 $Sx=z x$ 且 $z\ne0$，第一坐标给出 $x_1=0$，之后 $x_{j+1}=x_j/(jz)$，仍只有零解。因此没有任何特征值。

归纳得到 $S^k e_j=e_{j+k}/[j(j+1)\cdots(j+k-1)]$，其中 $k=0$ 时为空乘积。不同 $j$ 的像仍正交，坐标估计给出 $\|S^k\|\le1/k!$，代入 $e_1$ 取到。对每个 $z\ne0$，级数
$$
R_z=-\sum_{k=0}^\infty z^{-k-1}S^k
$$
按算子范数收敛：各项范数的和由 $|z|^{-1}\sum_{k\ge0}|z|^{-k}/k!$ 控制，而目标 $\ell^2$ 完备，所以算子范数空间完备（练习 2.5）。令 $R_z^{(N)}$ 为截至 $k=N$ 的部分和，则 $(S-zI)R_z^{(N)}=R_z^{(N)}(S-zI)=I-z^{-(N+1)}S^{N+1}$。余项由阶乘估计趋于零，故 $R_z$ 是双侧有界逆。$0$ 仍在谱中，因为所有 $Sx$ 的第一坐标为零，$S$ 不是满射。于是 $\sigma(S)=\{0\}$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解。** 对 $H_n=\operatorname{span}\{e_2,\ldots,e_{n+1}\}$（$n\ge1$），$P_n e_1=0$ 且 $P_n e_2=e_2$，因此 $P_nTP_n x=\tfrac12\langle x,e_2\rangle e_2$。实际 $n\times n$ 矩阵在 $e_2$ 的方向取值 $1/2$，其余方向取值零，所以仅有一个非零特征值 $1/2$。当 $n=1$ 时矩阵没有零特征值。两个算子的差是到 $\mathbb F e_1$ 的正交投影，范数一直为 $1$。失效的条件是 $P_nx\to x$ 对所有 $x$ 成立；在 $x=e_1$ 上误差始终为 $1$。

若改用 $\operatorname{span}\{e_1,\ldots,e_n\}$，则 $n=1$ 时已包含特征值 $1$ 的方向，只缺少特征值 $1/2$ 的方向，范数误差为 $1/2$；从 $n=2$ 起两个方向均已包含，压缩的零延拓等于 $T$，误差为零。这表明，数值逼近的精度不仅取决于子空间的维数，还取决于它能否逼近相应的特征方向。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解。** 这个核连续且实对称，所以由命题 13.9，$T$ 紧自伴。若 $Tf=\lambda f$ 且 $\lambda\ne0$，用 $\lambda^{-1}Tf$ 作为 $f$ 的连续代表；积分在更换等价代表后保持原值，因此特征方程对该代表逐点成立。对连续 $f$，
$$
(Tf)(t)=\int_0^t s f(s)\,\mathrm ds+t\int_t^1 f(s)\,\mathrm ds,\qquad
(Tf)'(t)=\int_t^1 f(s)\,\mathrm ds,\qquad
(Tf)''(t)=-f(t).
$$
可见 $f$ 二阶连续可微，且 $-\lambda f''=f$，$f(0)=0$、$f'(1)=0$。由自伴性 $\lambda$ 为实数。乘以 $\bar f$ 积分并分部积分，端点项为零，得 $\lambda\int_0^1|f'|^2=\int_0^1|f|^2>0$，所以 $\lambda>0$。设 $\beta=\lambda^{-1/2}$。解常系数方程 $f''+\beta^2 f=0$，由 $f(0)=0$ 得 $f(t)=c\sin(\beta t)$。$f'(1)=0$ 且 $c\ne0$ 使 $\beta=(j-\tfrac12)\pi$，其中 $j$ 为正整数。反过来，给定这样的正弦函数及 $\lambda=\beta^{-2}$，$Tf-\lambda f$ 的二阶导数为零，在左端取值为零、右端导数为零，故恒等于零。于是这些值全部实现，每个特征空间由相应的一个正弦函数张成。

令 $h=1/m$。若 $i<j$，在 $I_i\times I_j$ 上有 $\min(t,s)=t$，代入 (13.5) 得 $(A_m)_{ij}=h^2(i-\tfrac12)$；若 $i>j$，由对称性将 $i$ 改为 $j$。若 $i=j$，将小区间左端 $(i-1)h$ 移为零，并使用 $\int_0^h\int_0^h \min(t,s)\,\mathrm ds\,\mathrm dt=h^3/3$（在两三角形分别积分），得到
$$
(A_m)_{ij}
=h^2\begin{cases}
\min\{i,j\}-\tfrac12,&i\ne j,\\
i-\tfrac23,&i=j.
\end{cases}
$$
例如 $m=1$ 的矩阵只有特征值 $1/3$；$m=2$ 的矩阵是 $\left(\begin{smallmatrix}1/12&1/8\\1/8&1/3\end{smallmatrix}\right)$，最大特征值为 $5/24+1/(4\sqrt2)$。

核 $K=\min$ 关于最大坐标距离为 $1$-Lipschitz 函数：若两坐标各自的变化不超过 $h$，则其最小值的变化也不超过 $h$。因此由 (13.6)，算子范数误差不超过 $1/m$。由谱分解及 $\lambda_j>0$，$q_T$ 非负，且其在单位球面上的最大值为 $\lambda_1=4/\pi^2$。$A_m$ 的二次型在 $H_m$ 上与 $T$ 相同，故实际矩阵的最大特征值不超过 $\lambda_1$。另一方面，$P_mTP_m$ 非负，因而其范数等于有限矩阵的最大特征值。由算子范数误差得 $0\le 4/\pi^2-\lambda_{\max}(A_m)\le1/m$。这给出了有限维压缩相对于连续问题的定量逼近估计。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解。** 设 $P_0$ 是到 $\ker T$ 的投影。按定理 13.4 作正交分解，在 $E_\lambda$ 上 $T-\lambda I$ 恒为零；在 $\ker T$ 上它乘以 $-\lambda$；在相应于 $\lambda_j\ne\lambda$ 的各个 $u_j$ 方向上乘以 $\lambda_j-\lambda$。由勾股式及题中的下界，
$$
\begin{aligned}
\|(T-\lambda I)x\|^2
&=|\lambda|^2\|P_0x\|^2+\sum_{\lambda_j\ne\lambda}|\lambda_j-\lambda|^2|\langle x,u_j\rangle|^2\\
&\ge d^2\left(\|P_0x\|^2+\sum_{\lambda_j\ne\lambda}|\langle x,u_j\rangle|^2\right)
=d^2\|x-P_\lambda x\|^2 .
\end{aligned}
$$
无穷和的等式由正交部分和的范数极限给出。取平方根即得所求。

给定题中的 $w_n$，由于 $w_n\in H_n$，有 $\widetilde A_n w_n=A_nw_n=\mu_n w_n$。故
$$
\operatorname{dist}(w_n,E_\lambda)=\|w_n-P_\lambda w_n\|
\le \frac{\|T-\widetilde A_n\|+|\mu_n-\lambda|}{d}.
$$
即使右端为零，也只能推出 $w_n$ 属于 $E_\lambda$。例如，在 $\mathbb R^2$ 中取 $T=I$、$H_n=\mathbb R^2$、$\lambda=\mu_n=1$，令 $w_n$ 在两个坐标单位向量之间交替，则到该特征空间的距离恒为零，但向量序列并不收敛。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解 14.1。** 令 $w=Vu$。若 $u$ 连续，则 $w(0)=0$、$w'=u$，原方程变成
$$
w'-\alpha w=f,\qquad w(0)=0.
$$
乘以 $e^{-\alpha t}$ 再积分，得到唯一候选
$$
w(t)=\int_0^t e^{\alpha(t-s)}f(s)\,ds,\qquad
u(t)=f(t)+\alpha\int_0^t e^{\alpha(t-s)}f(s)\,ds.
$$
对上式的核及变上限求导即可，无需对 $f$ 求导。故 $f$ 连续已足以使 $w$ 连续可微并满足相应初值问题。由 $w(0)=0$ 和 $w'=u$，得 $w=Vu$，从而候选解确为唯一解。由于 $\sup_{0\le s\le t\le1}|e^{\alpha(t-s)}|\le e^{|\alpha|}$，该公式定义的解算子有界，且也适用于 $\alpha=0$。

若 $\lambda\ne0$，令 $\alpha=\lambda^{-1}$，便知 $\lambda I-V=\lambda(I-\alpha V)$ 有有界逆。另一方面 $V$ 紧，$C([0,1])$ 无限维，由推论 14.6 知 $0\in\sigma(V)$。所以 $\sigma(V)=\{0\}$，且 $0$ 不是特征值：$Vu=0$ 蕴含 $u=(Vu)'=0$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解 14.2。** 直接计算
$$
Tx=(-x_2,0,x_3,x_4,\ldots),\qquad
T^2x=(0,0,x_3,x_4,\ldots).
$$
故 $\ker T=\operatorname{span}\{e_1\}$，$\ker T^2=\operatorname{span}\{e_1,e_2\}$，$T(X)=\{y:y_2=0\}$。原方程可解的充要条件是 $y_2=0$；此时全部解为 $(c,-y_1,y_3,y_4,\ldots)$，$c\in\mathbb C$ 任意。

若 $Kx=\lambda x$ 且 $\lambda\ne0$，所有第三坐标以后的分量都为零。在前两个坐标上，方程为 $x_1+x_2=\lambda x_1$、$x_2=\lambda x_2$。若 $\lambda\ne1$，它迫使 $x_2=x_1=0$；若 $\lambda=1$，它迫使 $x_2=0$。因此非零特征值只有 $1$，其特征向量都在一维空间 $\operatorname{span}\{e_1\}$。特征值 $0$ 的特征向量恰是前两个坐标都为零的向量，所以不存在由特征向量组成的前两维空间的基。最后 $K$ 有限秩且有界，故紧；由推论 14.6，$\sigma(K)=\{0,1\}$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解 14.3。** 令右移位 $R(x_1,x_2,\ldots)=(0,x_1,x_2,\ldots)$，左移位 $L(x_1,x_2,\ldots)=(x_2,x_3,\ldots)$。两者有界，$R$ 为等距算子，$L$ 的范数至多为 $1$。$R$ 单射，但像中的第一坐标总是零，故不满射；$L$ 满射，因为可在任意目标序列前补零，但 $Le_1=0$，故不单射。

考虑有界输入列 $(e_{2n})$（$n\ge1$）。其 $(I-R)$ 像是 $e_{2n}-e_{2n+1}$，其 $(I-L)$ 像是 $e_{2n}-e_{2n-1}$。在每个像序列中，各项的支撑两两不交，范数都等于 $\sqrt2$，故不同两项的距离为 $2$。两者都没有范数收敛子列，因此 $I-R$ 和 $I-L$ 都不紧。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解 14.4。** 记 $N_j=\ker T^j$、$Y_j=T^j(X)$。$N_j$ 闭，$Y_j$ 也闭，因为 $T^j$ 仍是恒等减紧算子。若 $Y_{j+1}=Y_j$，施加 $T$ 便得到下一次等号，向后类推。若 $N_{j+1}=N_j$，对 $x\in N_{j+2}$ 有 $Tx\in N_{j+1}=N_j$，所以 $x\in N_{j+1}$；这给出 $N_{j+2}=N_{j+1}$，向后也一样。因此每条链要么从某一项起恒定，要么每一步都严格。

若值域链永远严格，取单位 $x_j\in Y_j$ 离 $Y_{j+1}$ 的距离大于 $1/2$。对 $i>j$，$Tx_j+Kx_i\in Y_{j+1}$，所以 $Kx_j-Kx_i=x_j-(Tx_j+Kx_i)$ 的范数大于 $1/2$，与紧性矛盾。若核链永远严格，取单位 $x_j\in N_{j+1}$ 离 $N_j$ 的距离大于 $1/2$。对 $i>j$，$Tx_i+Kx_j\in N_i$，故 $Kx_i-Kx_j=x_i-(Tx_i+Kx_j)$ 的范数又大于 $1/2$，同样矛盾。故两条链均稳定。

取 $n$ 足够大，使 $Y_n=Y_{2n}$、$N_n=N_{2n}$。若 $y=T^n x\in Y_n\cap N_n$，有 $T^{2n}x=T^n y=0$，于是 $x\in N_{2n}=N_n$，故 $y=0$。另一方面，任给 $x\in X$，因 $T^n x\in Y_n=Y_{2n}$，可取 $z$ 使 $T^n x=T^{2n}z$。则 $x-T^n z\in N_n$、$T^n z\in Y_n$，说明 $X=N_n+Y_n$。两者交为零，所以是直和。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解 14.5。** 写 $\mathbf1(t)=1$、$s(t)=t$。直接积分得 $a(\mathbf1)=1$、$a(s)=0$、$b(\mathbf1)=0$、$b(s)=1$。令 $T=I-K$，对原方程左边施加两个泛函，
$$
a(Tu)=0,\qquad b(Tu)=a(u)-b(u).
$$
因此必要条件为 $a(f)=0$，解还须满足 $b(u)=a(u)-b(f)$。令 $c=a(u)$，再从 $u=f+Ku$ 得到候选
$$
u=f+c\,\mathbf1+\bigl(c-2b(f)\bigr)s.
$$
反过来，只要 $a(f)=0$，任取 $c\in\mathbb R$，这个候选满足 $a(u)=c$、$b(u)=c-b(f)$，代回 $Tu$ 正好得到 $f$。故 $a(f)=0$ 亦充分，且上式是全部解。

所以 $T(X)=\ker a$；因 $a(\mathbf1)=1$，对任意 $v\in X$ 有 $v=a(v)\mathbf1+(v-a(v)\mathbf1)$，后项属于 $T(X)$。若 $\ell\in\ker T^*$，则 $\ell$ 在后项上为零，故 $\ell(v)=\ell(\mathbf1)a(v)$。反之 $a$ 自然消去 $T(X)$，所以 $\ker T^*=\operatorname{span}\{a\}$。与之不同，原算子的核为 $\operatorname{span}\{\mathbf1+s\}$，两者分别描述相容条件和解的不唯一性。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解 15.1。** 写 $d_j=1-1/(j+1)$。由于 $0\le d_j<1$，逐项乘以 $d_j$ 在 $\ell^2$ 上定义了有界线性算子 $D$。每个 $d_j$ 是特征值，对应向量 $e_j$。若 $\lambda$ 不等于任何一个 $d_j$，则 $(\lambda-d_j)x_j=0$ 对每个 $j$ 成立只能给出 $x=0$，所以没有别的特征值。

若 $\lambda\notin\{d_j:j\ge0\}\cup\{1\}$，因 $d_j\to1$，充分靠后的分母 $|\lambda-d_j|$ 至少为 $|\lambda-1|/2>0$；剩下有限多个分母也有正下界。因而 $(y_j)\mapsto(y_j/(\lambda-d_j))$ 在 $\ell^2$ 上有界，是 $\lambda I-D$ 的双侧逆。对于 $\lambda=1$，有 $\|(I-D)e_j\|=1/(j+1)\to0$，所以 $1$ 是近似特征值，故在谱中。可见
$$
\sigma(D)=\{d_j:j\ge0\}\cup\{1\}.
$$

由于 $1-d_j\ne0$，每个有限支撑序列都可坐标相除后放入 $I-D$ 的值域中，故值域稠密。取 $y_j=1/(j+1)$，有 $\sum_{j\ge0}|y_j|^2<\infty$；可若 $(I-D)x=y$，则所有 $x_j$ 都等于 $1$，这并不是 $\ell^2$ 序列。故值域不满。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解 15.2。** 若各因子都可逆，它们的积可逆。反过来，若可交换因子的积 $P$ 可逆，任选其中一个因子 $A$，把其余因子之积记作 $B$，则 $AB=BA=P$。由 $AP=PA$ 知 $AP^{-1}=P^{-1}A$，所以
$$
A(BP^{-1})=I,\qquad (BP^{-1})A=BAP^{-1}=I.
$$
故 $A$ 可逆；这对每个因子都成立。

对任意 $\mu\in\mathbb C$，若 $p$ 非常数，按《复分析》第四章定理 4.10（代数基本定理），把 $p(z)-\mu$ 分解为 $c\prod_{j=1}^d(z-\lambda_j)$，其中 $c\ne0$，根按重数列出。将 $z$ 替换为 $T$，乘法与系数展开相容，所以 $p(T)-\mu I=c\prod_{j=1}^d(T-\lambda_j I)$。这些因子都由同一算子的幂组成，因而两两可交换。按前述结论，$\mu$ 属于 $\sigma(p(T))$ 当且仅当某个 $\lambda_j$ 属于 $\sigma(T)$，即 $\mu=p(\lambda_j)$。若 $p$ 为常数 $c$，则 $\sigma(p(T))=\sigma(cI)=\{c\}$，又因 $\sigma(T)$ 非空，等式仍成立。

例题 15.5 给出 $\sigma(S)=\{z:|z|\le1\}$。由平方把闭单位圆盘映满自身（每个模不超过 $1$ 的复数都有模不超过 $1$ 的平方根），得到
$$
\sigma(S^2-I)=\{w\in\mathbb C:|w+1|\le1\}.
$$

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解 15.3。** 对 $\mu\in\rho(T)$，命题 15.2 的局部可逆性证明表明，以 $\mu$ 为中心、以 $1/\|R_T(\mu)\|$ 为半径的开圆盘不含任何谱点。因此
$$
\operatorname{dist}(\mu,\sigma(T))\ge1/\|R_T(\mu)\|,
$$
而距离为正，取倒数即得所求下界。

取 $\mu_n\in\rho(T)$ 使 $\mu_n\to\lambda$。因为 $\lambda\in\sigma(T)$，有 $\operatorname{dist}(\mu_n,\sigma(T))\le|\mu_n-\lambda|$。对每个 $n$，选单位向量 $y_n$ 使 $\|R_T(\mu_n)y_n\|\ge\frac12\|R_T(\mu_n)\|>0$，再令 $x^{(n)}=R_T(\mu_n)y_n/\|R_T(\mu_n)y_n\|$。便有
$$
\begin{aligned}
\|(\lambda I-T)x^{(n)}\|
&\le|\lambda-\mu_n|+\frac{1}{\|R_T(\mu_n)y_n\|}\\
&\le|\lambda-\mu_n|+2\operatorname{dist}(\mu_n,\sigma(T))\\
&\le 3|\lambda-\mu_n|\longrightarrow0.
\end{aligned}
$$
这一结论说明右移算子在其谱的圆周边界上必有近似特征向量，但对圆盘内部的谱点不作保证。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解 15.4。** 第二个标准基向量经 $T$ 后变为 $(4,1/2)$，其范数为 $\sqrt{16+1/4}>1$，所以 $\|T\|>1$。矩阵 $\lambda I-T$ 的行列式为 $(\lambda-1/2)^2$，故唯一谱点是 $1/2$，谱半径为 $1/2$。记 $E=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，则 $E^2=0$，由二项式展开，对 $n\ge0$ 有
$$
T^n=2^{-n}(I+8nE)
=2^{-n}\begin{pmatrix}1&8n\\0&1\end{pmatrix}.
$$
极限 $u=(I-T)^{-1}f$ 由 $u_2/2=1$、$u_1/2-4u_2=0$ 得到 $u=(16,2)$。由于 $u=f+Tu$，从 $u_0=0$ 迭代时有 $u-u_{n+1}=T(u-u_n)$，所以
$$
u-u_n=T^n u=2^{-n}\bigl(16(1+n),\,2\bigr).
$$
误差向量依范数趋于零，即使算子初次作用时在某些方向上发生放大。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解 15.5。** 对有限支撑的 $x$，$\|Wx\|^2=\sum_{j\ge0}|x_j|^2/(j+1)^2\le\|x\|^2$，且同一坐标表达式对任意 $\ell^2$ 序列收敛，因此给出唯一的有界延拓。对正整数 $n$，
$$
W^n e_j=\frac{e_{j+n}}{(j+1)(j+2)\cdots(j+n)}.
$$
各个 $e_{j+n}$ 两两正交，且分母随 $j$ 增大，所以用 $\ell^2$ 范数求和得 $\|W^n\|\le1/n!$。输入 $e_0$ 即达上界，因此 $\|W^n\|=1/n!$。从 $n!$ 至少有 $\lceil n/2\rceil$ 个因子不小于 $n/2$，可知 $(n!)^{1/n}\to\infty$。定理 15.6 给出 $r(W)=0$，而谱由定理 15.4 非空，所以 $\sigma(W)=\{0\}$。

若 $Wx=0$，每个原坐标 $x_j$ 因 $1/(j+1)$ 非零都必须为零，故 $0$ 不是特征值。事实上 $W$ 不满射，第一格总是零。这与 $W^n e_0=e_n/n!\ne0$ 一样，都由坐标计算得出。于是幂的范数可以比任何固定速率的指数衰减还快，但每一个幂仍不为零。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解。** 需要 $p(-2)=p(0)=0$ 和 $p(3)=1$，故可取 $p(t)=t(t+2)/15$。逐项代入对角矩阵得到 $\operatorname{diag}(0,0,1)$，它把向量投到第三坐标轴。范数是 $1$；命题 16.3 同样给出三点上绝对值的最大值 $1$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

在三个对角值 $-2,0,3$ 处，$g$ 均为零，由命题 16.3 得 $\|g(A)\|=0$。故 $g(A)=0$，而 $f(A)=I+g(A)=I$。虽然 $g$ 在包含谱的区间内其他点处可以非零，但差 $f-1$ 在整个谱上恒为零；算子范数由函数在谱集上的值决定。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解。** $f(A)$ 乘以 $s(1-s)$。因 $f(s)=1/4-(s-1/2)^2$，$f([0,1])=[0,1/4]$，由定理 16.4，范数是 $1/4$，谱是 $[0,1/4]$。若 $f(A)x=(1/4)x$，则 $(s-1/2)^2x(s)=0$ 几乎处处。所以 $x$ 只能在单点 $1/2$ 上非零，仍表示零元素。故 $1/4$ 属于谱但不是特征值。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解。** $A^2=A^*A$ 是正算子。由定理 16.4，$|A|$ 为正，且 $|A|^2=(t\mapsto |t|^2)(A)=A^2$，故推论 16.5 的唯一性说明 $|A|$ 就是该正平方根。又因 $|t|$ 与 $t$ 的一致范数相同，等距性给 $\||A|\|=\|A\|$。取 $A=-I$ 作用于 $\mathbb C$，其谱为 $\{-1\}$，而 $|A|=I$ 的谱为 $\{1\}$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解。** $K_1,K_2$ 互为在 $K$ 中的补集，且各自在 $K$ 中闭，因而都在 $K$ 中开。这保证分段常数 $e$ 连续。$e^2=e$ 且 $\overline e=e$，故 $E=e(A)$ 满足 $E^2=E=E^*$。每个 $x$ 分解为 $Ex+(I-E)x$，前项属于 $\operatorname{ran}E$，后项属于 $\ker E$；由自伴性，$\langle Eu,v\rangle=\langle u,Ev\rangle=0$ 对 $v\in\ker E$ 成立。所以 $E$ 是正交投影。由定理 16.4 的等距性，$\|e(A)\|=\|e\|_K=1$、$\|I-e(A)\|=\|1-e\|_K=1$，所以它既非零也非恒等。最后，$e$ 和恒等函数 $t\mapsto t$ 在点态乘法中交换，故 $E$ 与 $A$ 交换。

</div>


## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 有限支撑序列属于 $D(A)$ 且在 $\ell^2$ 中稠密，故伴随有定义。令 $y\in D(A^*)$，取标准基向量 $e_n$ 作测试，得到 $(A^*y)_n=ny_n$。故 $y$ 必须在题设的最大对角域内；反之若 $(ny_n)\in\ell^2$，用 Cauchy–Schwarz 在伴随定义中即可得到表示。因此 $A^*=A$。$u_n=n^{-s}$ 属于该域恰在 $\sum n^{2-2s}<\infty$，即 $s>3/2$。对任意 $f\in\ell^2$，令 $u_n=f_n/(n-i)$；因 $|n/(n-i)|\le1$，$u\in D(A)$ 且 $(A-iI)u=f$，逐项解也唯一，所以逆算子逐项乘 $1/(n-i)$，范数是 $\sup_{n\ge1}|n-i|^{-1}=1/\sqrt2$，在第一基向量上取到。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 对任意 $u\in D(A)$，取其仅保留前 $N$ 项的截断 $u^{(N)}$，则所得向量及其像 $Au^{(N)}$ 分别依平方和范数收敛到 $u,Au$。因此最大对角算子的图像包含于限制算子图像的闭包。反之，若有限支撑序列的图像点收敛到 $(u,w)$，则逐坐标取极限得 $w_n=nu_n$，故 $u\in D(A)$、$w=Au$。例如 $u_n=n^{-2}$ 属于最大定义域，却不属于 $c_{00}$，故限制算子的图像不闭。闭图像定理要求定义域与陪域均完备，且算子定义在整个定义域空间上并有闭图像。在原 $\ell^2$ 范数下，限制算子的图像不闭，定义域 $c_{00}$ 不完备，而最大闭算子也未定义在整个 $\ell^2$ 上。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 在 $H^1$ 内解 $-iv'=\pm iv$。对正号给 $v'=-v$，故 $\ker(A^*-iI)=\operatorname{span}\{e^{-x}\}$；对负号给 $v'=v$，故 $\ker(A^*+iI)=\operatorname{span}\{e^{x}\}$。由（17.1）它们分别是 $\operatorname{ran}(A+iI)$、$\operatorname{ran}(A-iI)$ 的正交补。原算子闭且对称，平方范数下界使这两个值域闭（同定理 17.2 的闭值域论证），故各有余维一。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 新定义域包含稠密的 $C_c^\infty(0,1)$；紧支撑光滑测试仍给伴随向量在 $H^1$，其作用是 $-iv'$。对一般 $u$ 积分分部，边界项是 $-i u(0)(e^{i\theta}\overline{v(1)}-\overline{v(0)})$。测试函数的 $u(0)$ 可任取（取 $u(x)=c e^{i\theta x}$），所以它恒消失当且仅当 $v(1)=e^{i\theta}v(0)$，恰与原定义域相同。解 $-iu'=\lambda u$ 得 $u(x)=u(0)e^{i\lambda x}$，端点关系给 $\lambda=\theta+2\pi k$、$k\in\mathbb Z$。相应向量 $e^{i(\theta+2\pi k)x}$ 是标准 Fourier 基 $\{e^{2\pi ikx}:k\in\mathbb Z\}$ 乘一个模为一的函数，故为完备正交基。这里使用 Fourier 系在 $L^2(0,1)$ 中完备的标准结论；也可由圆周上的 Stone–Weierstrass 定理（三角多项式共轭封闭、含常数且分离点）及连续周期函数在 $L^2(0,1)$ 中的稠密性得到，后者因为包含 $C_c^\infty(0,1)$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 最大对角域包含所有有限支撑序列，故稠密；如 17.1 的逐坐标伴随测试所示，实系数保证 $A^*=A$。若 $\delta=\inf_n|a_n-z|>0$，给定 $f\in\ell^2$，逐项解 $u_n=f_n/(a_n-z)$。它属于 $\ell^2$，且 $|a_n/(a_n-z)|\le1+|z|/\delta$ 保证 $u$ 在算子域；逆有界且唯一。若 $\delta=0$，要么某个 $a_n=z$ 直接给非零核，要么找标准基向量序列使 $\|(A-zI)e_n\|\to0$，与有界逆的下界矛盾。故谱是序列值的闭包。若实聚点 $z$ 不等于任一 $a_n$，逐项本征方程只容许零向量，例如 $a_n=1/n$ 时的 $z=0$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 型范数平方是 $\sum(1+n)|u_n|^2$，逐项乘 $\sqrt{1+n}$ 把该空间等距送到全部 $\ell^2$，故完备。由（18.1）取各基向量作测试，表示向量的第 $n$ 项必须为 $nu_n$；反过来若这一序列平方可和，Cauchy–Schwarz 给所需表示。故 $D(A)=\{u:\sum n^2|u_n|^2<\infty\}$、$(Au)_n=nu_n$、$(Rf)_n=f_n/(n+1)$。取 $u_n=n^{-5/4}$，则型域所需的级数为 $\sum n^{-3/2}$，而算子域需要发散的 $\sum n^{-1/2}$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 对移位型 $q_c=q+c\langle\cdot,\cdot\rangle_H$ 应用定理，得非负自伴 $B$。令 $A=B-cI$，则自伴、下界为 $-c$，且在同一算子域满足原型的表示。若 $\beta>c$，内积 $q(u,v)+\beta\langle u,v\rangle_H=q_c(u,v)+(\beta-c)\langle u,v\rangle_H$ 与已知闭型内积等价，因此值 $u=(A+\beta I)^{-1}f$ 由
$$
q(u,v)+\beta\langle u,v\rangle_H=\langle f,v\rangle_H\quad(v\in V)
$$
唯一确定。取 $v=u$，下界给 $(\beta-c)\|u\|_H^2\le\|f\|_H\|u\|_H$，故预解范数至多 $1/(\beta-c)$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 两个算子的内部方程均为 $-u''+u=1$。在 Dirichlet 条件下，函数 $u(x)=1-\cosh(x-1/2)/\cosh(1/2)$ 满足方程及两端零值；由定理 18.1 的唯一性即得所求。在 Neumann 条件下，$u\equiv1$ 满足方程与两端零导数，同理为唯一解。内部方程允许在特解上叠加齐次解；不同型域施加了不同的端点条件，因而确定了不同的唯一解。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** $b\ge0$ 给非负性；两端迹由第十七章的 $|u(x)|\le\|u\|_2+\|u'\|_2$ 控制。新型范数在 $H^1$ 范数之上，又被其常数倍控制，故完备。用内部测试函数见 $Au=-u''$、$u\in H^2$。积分分部后附加边界项为
$$
(u'(1)+bu(1))\bar v(1)+(-u'(0)+bu(0))\bar v(0).
$$
$v\in H^1$ 的两个迹可独立取值，所以要求 $u'(0)=bu(0)$ 且 $u'(1)=-bu(1)$。反过来任何满足这两式的 $H^2$ 函数使边界项消失，故属于算子域。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 由定理 18.1，$R:H\to V$ 有界，再与紧包含映射 $V\hookrightarrow H$ 复合，即得 $H$ 上的紧算子。它是自伴非负算子，且 $\ker R=\{0\}$，故由第十三章有一组完备的正交特征向量，对应特征值 $\mu_j>0$；在无限维情形中，按重数排列的特征值趋于零。对每个满足 $R e_j=\mu_j e_j$ 的特征向量，有 $e_j=R(e_j/\mu_j)\in D(A)$，故 $Ae_j=(\mu_j^{-1}-1)e_j$。反之，若 $Ae=\lambda e$，则 $R e=(\lambda+1)^{-1}e$，故不存在另外的特征值。由 $R$ 的特征向量构成完备正交归一系，其对应的向量亦构成 $H$ 的完备特征基。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解答 19.1。** 对连续 $f$，$\langle f(A)x,x\rangle$ 是四个对角值按 $|x_j|^2$ 加权的和，$\langle f(A)x,y\rangle$ 则按 $x_j\bar y_j$ 加权。合并两个零坐标得
$$
\mu_x=\delta_{-2}+5\delta_0+9\delta_3,\qquad
\mu_{x,y}=2\delta_{-2}+3\delta_0-3\delta_3.
$$
$(-1,3]$ 含 $0$ 与 $3$ 而不含 $-2$，所以 $E((-1,3])x=(0,2,i,3)$。这里两个零特征值坐标对同一谱点的测度贡献相加，单点质量并不代表相应特征空间是一维的。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解答 19.2。** $E([1/3,2/3])$ 乘以该区间的指标，故
$$
\|E([1/3,2/3])x\|^2
=\int_{1/3}^{2/3}(1+t)^2dt
=\left[t+t^2+\frac{t^3}{3}\right]_{1/3}^{2/3}
=\frac{61}{81}.
$$
另外两区间不交，它们的投影和是中间区间对应的谱投影的正交补。因此第二个平方范数是 $\|x\|^2-61/81=7/3-61/81=128/81$，此处应使用正交分解的平方范数恒等式。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解答 19.3。** 因 $B\subseteq B_n$，有 $E(B_n)-E(B)=E(B_n\setminus B)$。后一个集合列递减到空集，各 $\mu_x$ 有限，故
$$
\|(E(B_n)-E(B))x\|^2=\mu_x(B_n\setminus B)\longrightarrow0.
$$
这给出强收敛。在 $L^2([0,1])$ 的 $M_t$ 模型中，取 $B_n=(0,1/n)$，则 $B=\varnothing$，但每个 $B_n$ 有正测度，故其投影非零、算子范数为 $1$。对于每个固定向量，其谱测度在上述集合上的质量趋于零；但求算子范数时可以随 $n$ 选取不同的单位向量。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解答 19.4。** 令 $B=\{|t-s|\ge\delta\}$。由 (19.5)，
$$
\|(A-sI)x\|^2
=\int |t-s|^2\,d\mu_x
\ge\delta^2\mu_x(B)=\delta^2\|E(B)x\|^2.
$$
取平方根即得。若 $H=\mathbb C$ 且 $A=(s+\delta)I$，则整个谱恰位于 $B$ 的边界，$E(B)=I$，而 $\|(A-sI)x\|=\delta\|x\|$。非零 $x$ 达到等号，所以该常数不能对所有此类算子一致降低 $\delta^{-1}$。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解答 19.5。** 令 $B=K\cap(\lambda-\varepsilon,\lambda+\varepsilon)$，取连续函数 $f(t)=\max(0,1-|t-\lambda|/\varepsilon)$。它在 $K\setminus B$ 为零，在 $\lambda$ 为一。若 $E(B)=0$，由 (19.5) 每个 $x$ 均有 $f(A)x=0$，但连续函数演算的等距性给出 $\|f(A)\|=\|f\|_K=1$，矛盾。故可在 $E(B)$ 的值域取单位向量 $x_\varepsilon$；其谱测度集中于 $B$，于是 $\|(A-\lambda I)x_\varepsilon\|^2=\int |t-\lambda|^2\,d\mu_{x_\varepsilon}\le\varepsilon^2$。此论证只要求每个邻域对应的谱投影非零，没有要求单点 $\{\lambda\}$ 的投影非零；例如 $M_t$ 没有这样的单点特征向量。

</div>

[返回第十九章习题](19_spectral_measures_and_bounded_borel_calculus.md#习题)

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解答 20.1。** 在乘法算子模型中，$\mu_x(B)=\int_B|x(t)|^2dt$，所以 $\mu_x$ 就是 Lebesgue 测度限制在 $[0,1/2]$。$f(A)x=f\mathbf1_{[0,1/2]}$；连续函数在这一测度的 $L^2$ 中稠密，故 $H_x$ 是所有支撑在 $[0,1/2]$ 内（按几乎处处理解）的函数。取另一个向量 $y=\mathbf1_{(1/2,1]}$，同理生成支撑在另一半的空间。这两个空间彼此正交，将任意函数按两区间分解并相加就得到整个 $L^2([0,1])$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解答 20.2。** $f(A)1=f$，而连续函数在 $L^2(\mu)$ 中稠密，所以 $1$ 循环。$T_g=M_g$：在质量 $1/3$ 的原子上取值 $2$，在其余部分取值单位圆。$2$ 的每个小邻域因原子而有正质量；单位圆每点的任一邻域的逆像包含正长度的弧参数区间，因而也有正质量。反之，离开紧集 $\{2\}\cup\mathbb T$ 就有一个邻域的逆像为空。故
$$
\|T_g\|=2,\qquad \sigma(T_g)=\{2\}\cup\mathbb T.
$$
乘法的特征向量只能支撑在对应的水平集上；对单位圆上每个值，水平集至多有限个参数点、Lebesgue 测度为零。只有 $\lambda=2$ 对应非零质量的原子，是唯一的特征值，对应原子方向。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解答 20.3。** 由 (20.3)，$f_\beta$ 属于 $A^{-1}$ 的定义域恰在
$$
\int_0^1 t^{2\beta-2}\,dt<\infty,
$$
也就是 $2\beta-2>-1$，即 $\beta>1/2$。此条件亦保证 $f_\beta\in L^2$；等号时仍是对数发散。取 $u_n=\mathbf1_{[1/n,1]}$，其除以 $t$ 后所得函数仍平方可积，故属于 $\operatorname{ran}A$。但 $\|u_n-1\|_2^2=1/n\to0$，而 $1/t$ 在 $(0,1)$ 上不平方可积，故 $1$ 不在 $\operatorname{ran}A$。这里的逆有稠密定义域，但该定义域在原空间的范数拓扑下并不闭。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解答 20.4。** $\mu(\{0\})=0$，而每个 $0$ 的邻域都包含某个 $1/n$ 并有正质量；对坐标乘法用 (20.2) 得 $0\in\sigma(A)$。直接地，单位向量 $2^{n/2}\mathbf1_{\{1/n\}}$ 被 $A$ 乘以 $1/n$，亦可证明 $A$ 不可能有有界逆。但 $t f(t)=0$ 几乎处处迫使 $f$ 支撑在零质量的 $\{0\}$，所以 $0$ 不是特征值。$T_g=M_g$ 仅由原子上的 $(-1)^n$，两个值的原像均有正测度，故谱为 $\{-1,1\}$。改动 $g(0)$ 不改动任何等价类上的乘法，因此 $17$ 不是谱点。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解答 20.5。** 对非零 $x=(u,v)$，令 $y=(-\bar v,\bar u)$。它仍在同一个 $L^2$ 直和，且 $\|y\|=\|x\|>0$。对任意连续 $f$，
$$
\langle (fu,fv),y\rangle
=\int_0^1\bigl(-fuv+fvu\bigr)\,dt=0.
$$
因而 $y$ 垂直于 $x$ 生成的循环子空间，该子空间不可能等于整个空间。零向量亦不是循环向量。另一方面，$(1,0)$ 与 $(0,1)$ 各自循环生成一个标准分量，因为连续函数在各自的 $L^2([0,1])$ 中稠密。此例表明谱重数会影响循环向量的存在性，仅给出谱集不能判定该性质。

</div>

[返回第二十章习题](20_cyclic_spectral_representation_and_unbounded_multipliers.md#习题)

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 各坐标的相位模为一，故构成酉群。对任意 $x\in\ell^2$，平方和中的每一项 $|(e^{ita_n}-1)x_n|^2$ 趋于零，并由 $4|x_n|^2$ 支配，所以强连续。若 $(a_nx_n)\in\ell^2$，由 $|(e^{ita_n}-1)/t|\le |a_n|$ 及平方和支配收敛，差商趋于 $(ia_nx_n)$。反过来差商若强收敛，每个坐标的极限都是 $ia_nx_n$，故必须平方可和。因此 $Gx=(ia_nx_n)$，定义域为 $\{x:(a_nx_n)\in\ell^2\}$。选 $|a_{n_j}|\to\infty$ 及 $t_j=\pi/|a_{n_j}|$，则 $U_{t_j}e_{n_j}=-e_{n_j}$，得 $\|U_{t_j}-I\|\ge2$；由酉性得相反方向的估计，故等号成立。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 平移平均区间后取差商，得到 $G x_a=(U_a x-x)/a$，故 $\|G x_a\|\le2\|x\|/a$。当 $a_n=n$、$x_n=1/n$ 时，$x$ 平方可和，而 $(n x_n)$ 恒为一，不在 $\ell^2$。直接积分得 $(x_a)_n=(e^{ina}-1)/(i n^2a)$，所以 $n(x_a)_n$ 由 $2/(an)$ 控制且平方可和，故 $x_a$ 属于生成元的定义域。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 有 $R_\pm(\lambda)x$ 的第 $n$ 个坐标为 $x_n\int_0^\infty e^{-(\lambda\mp in)t}\,dt=x_n/(\lambda\mp in)$。因此算子范数为 $\sup_{n\ge1}(\lambda^2+n^2)^{-1/2}=(\lambda^2+1)^{-1/2}$，由 $e_1$ 取到。它严格小于一般估计的 $1/\lambda$；后者只使用酉性，未利用该自伴生成元的谱至零点的距离。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 若 $c\ne0$，令 $s=ct$，则 $(U_{ct}x-x)/t=c(U_sx-x)/s$。由于 $s$ 可从两侧趋零，极限存在恰当且仅当 $x\in D(H)$，新差商生成元为 $ciH$、自伴生成元为 $cH$，定义域不变。若 $c=0$，所得算子族恒为 $I$，差商在全空间为零，所以自伴生成元为定义在全空间的零算子；原生成元的定义域可能为全空间的真子集，此时定义域随之改变。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 若 $\|U_t-I\|\to0$，则 $\|J_a-I\|\le\sup_{0\le s\le a}\|U_s-I\|\to0$，且 $\operatorname{ran}J_a\subseteq D(G)$。充分小的 $a$ 使 $J_a$ 由 Neumann 级数可逆，于是 $D(G)=\mathcal H$。$G$ 是闭算子，由闭图像定理知它有界，故 $H=-iG$ 有界。反过来若 $H$ 有界且定义在全空间，(21.2) 对每个 $x$ 都成立，因 $\|U_s\|\le1$ 得 $\|(U_t-I)x\|\le |t|\|H\|\|x\|$，即算子范数连续。此估计亦覆盖零 Hilbert 空间。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 有限支撑向量在 $D(A)$ 且稠密；若 $x_j\to x$ 与 $Ax_j\to y$ 于 $\ell^2$，逐坐标取极限得 $y_n=-nx_n$，证明闭性。逐坐标求逆得 $(R_\lambda x)_n=x_n/(\lambda+n)$，它确映入定义域，因为 $n/(\lambda+n)\le1$。所得逆映射为单值且在整个空间上定义，故 $\lambda I-A$ 双射。精确算子范数 $1/(\lambda+1)$ 由 $e_1$ 取到，并不超过 $1/\lambda$。半群为 $(T(t)x)_n=e^{-nt}x_n$，由平方和支配知强连续与收缩；在最大定义域上用 $(1-e^{-tn})/t\le n$ 支配差商的平方和，得生成元是 $A$；反过来用逐坐标极限证明生成元的定义域不更大。故由定理唯一。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** $J_\lambda$ 的第 $n$ 个对角元为 $\lambda/(\lambda+n)$，所以 $\|J_\lambda-I\|=\sup_{n} n/(\lambda+n)=1$。$A_\lambda$ 的第 $n$ 个对角元为 $-\lambda n/(\lambda+n)$，故 $T_\lambda(t)$ 的对应对角元是 $e^{-t\lambda n/(\lambda+n)}$，原半群是 $e^{-tn}$。对每个固定 $\lambda,t>0$，令 $n\to\infty$，二者之差趋于 $e^{-t\lambda}$，所以算子范数差至少此数。在时间区间 $[0,T]$ 中取 $t=1/\lambda$（$\lambda$ 足够大时属于该区间），下界为 $e^{-1}$，故并非算子范数一致收敛。正文结论为对**每个固定向量**在紧时间区间上一致收敛。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 解 $u'+\lambda u=f$、$u(0)=0$ 得
$$
u(x)=\int_0^x e^{-\lambda(x-s)}f(s)\,ds .
$$
将 $f$ 以零延拓至负半轴，右侧是与 $e^{-\lambda t}\mathbf1_{t>0}$ 的卷积；由卷积 $L^1*L^2$ 界，$\|u\|_2\le\|f\|_2/\lambda$。对局部原函数求导得 $u'=f-\lambda u\in L^2$，且 $x\downarrow0$ 时 $\lvert u(x)\rvert\le\sqrt x\,\|f\|_{L^2(0,x)}\to0$。乘 $e^{\lambda x}$ 可知零边界的齐次解只有零，所以所给公式确为逆。

$C_c^\infty(0,\infty)$ 包含于定义域，故定义域稠密；图收敛保留弱导数，而对绝对连续的 $w\in H^1(0,\infty)$，取 $R_j\to\infty$ 使 $w(R_j)\to0$，对 $|w|^2$ 积分分部可得 $|w(0)|^2\le2\|w\|_2\|w'\|_2$，所以零迹也保留，$A$ 闭。最后 $S(t)f(x)=\mathbf1_{\{x>t\}}f(x-t)$ 构成半群并保持范数，由零延拓后平移的强连续性得强连续。其 Laplace 积分即上述逆公式；因此 $S$ 的生成元与 $A$ 有同一个预解，定义域都是预解的值域，算子相同。故所求半群由零延拓及右平移构成。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** $e^{tA}=e^{-t}\left(\begin{smallmatrix}1&bt\\0&1\end{smallmatrix}\right)$。对解 $x'=Ax$，
$$
\frac{d}{dt}\|x\|_2^2=-2(x_1^2+x_2^2)+2b x_1x_2
\le (|b|-2)\|x\|_2^2 .
$$
所以 $|b|\le2$ 时欧氏范数不增，因此构成收缩半群。若 $|b|>2$，从 $x_1=\operatorname{sgn}(b)x_2\ne0$ 的初值出发，零时刻的平方范数导数为正，故不能收缩。所有这些矩阵的特征值都是 $-1$；由谱可知轨道渐近衰减，但不能排除非正规耦合造成的短时放大。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 第 $n$ 项为 $(1+t/n)^{-n}I$，准确极限为 $e^{-t}I$。展开指数，
$$
-n\log(1+t/n)=-t+\frac{t^2}{2n}+O(n^{-2}),
\qquad
(1+t/n)^{-n}-e^{-t}=\frac{e^{-t}t^2}{2n}+O(n^{-2}).
$$
因此固定 $t$ 时具体误差为 $O(1/n)$，优于仅由时间波动方差与轨道 Lipschitz 界所得的一般 $O(1/\sqrt n)$。此较快的收敛阶来自标量指数的二阶展开，不能只由一般半群假设推出同样误差常数。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 若 $\|g_n\|_\infty\le M$，且 $g_n(k)\to g(k)$，则 $|g(k)|\le M$。对 $x\in\ell^1$，
$$
\left|\sum_{k\ge1}(g_n(k)-g(k))x_k\right|
\le\sum_{k\le K}|(g_n(k)-g(k))x_k|+2M\sum_{k>K}|x_k|.
$$
先取充分大的 $K$ 控制尾项，再取充分大的 $n$ 控制有限和，得到弱星收敛。无共同范数界时，取 $g_n=2^n e_n$，每个固定坐标最终为零。但对 $x=(2^{-k})_{k\ge1}$，有 $g_n(x)=1$，所以不能弱星趋于逐坐标极限 $0$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 对任意 $x\in\ell^1$，$g_n(x)=\sum_{k\ge n}x_k\to0$，所以 $g_n$ 弱星趋零。收敛序列空间 $c$ 中的极限泛函 $L_0(a)=\lim_{k\to\infty}a_k$ 线性且范数为一，按 Hahn–Banach 可延为 $\ell^\infty$ 上的范数一线性泛函 $L$。每个固定 $g_n$ 本身是趋于一的收敛序列，故 $L(g_n)=1$。弱拓扑要求所有定义在 $\ell^\infty$ 上的连续线性泛函的取值均趋零，因此没有弱收敛到零。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 对每个 $n$，定义 $h_n(A)=1$ 若 $n\in A$，否则为 $0$，这里 $A\in I$。它定义范数不超过一的泛函 $x\mapsto\sum_{A\in I}x_A h_n(A)$，该和绝对收敛。对任意子列 $(n_j)$，取 $A=\{n_2,n_4,n_6,\ldots\}$，再用只在坐标 $A$ 为一的 $\ell^1(I)$ 向量测试，所得泛函取值在 $0,1$ 间交替。故子列不弱星收敛。定理 23.1 给出一般弱星紧性，而它的序列紧结论另有可分性假设；这里两两距离为二的单位坐标向量有不可数个，空间不可分。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 选 $N$ 使 $\sum_{k>N}|f_i(k)|<\epsilon$ 对每个 $i$ 同时成立；有限多个绝对可和数列各有这样的阈值，取其中最大者。$s_N$ 的范数为一，而 $|f_i(s_N)-\mathbf1(f_i)|\le\sum_{k>N}|f_i(k)|$。若 $s_N$ 在 $c_0$ 弱趋于 $s$，用坐标向量 $e_k\in\ell^1$ 测试，须有 $s_k=1$ 对所有 $k$ 成立；这样的 $s$ 不属于 $c_0$。所以因此每个有限组坐标取值均可任意逼近，但全部坐标取值不能由原空间中的同一向量同时实现。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 若 $\Lambda$ 弱星连续，在零附近存在由 $x_1,\ldots,x_m$ 与某 $\epsilon>0$ 指定的基本邻域，使其中 $|\Lambda(f)|<1$。令 $T(f)=(f(x_1),\ldots,f(x_m))\in\mathbb F^m$。当 $Tf=0$，任意实倍数 $tf$ 都在此邻域，故 $|\Lambda(tf)|=|t|\,|\Lambda(f)|<1$ 对所有实数 $t$ 成立，推出 $\Lambda(f)=0$。因此在 $\operatorname{im}T$ 上令 $\lambda(Tf)=\Lambda(f)$，所得泛函良定义并且对 $\mathbb F$ 线性。将 $\operatorname{im}T$ 的一组基补成 $\mathbb F^m$ 的基，在补出的基向量处取值零，即得延拓。这个延拓可以写成 $\lambda(y)=\sum_i\alpha_i y_i$，其中 $\alpha_i\in\mathbb F$。于是 $\Lambda(f)=f(\sum_i\alpha_i x_i)$。反之，单个向量上的评估按弱星拓扑定义连续。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 若有坐标绝对值小于一，沿这个坐标作相同大小的正负小扰动，得到两个不同的球内点以所选点为中点，因而它不是极点。若每个坐标是 $\pm1$，在任意非平凡凸分解中，该坐标取到区间的端值只能两端都等于它，故所选点是极点。$x_1-x_2$ 最大值为 $2$，达到当且仅当 $x_1=1,x_2=-1$，故这些条件定义一个面，其余坐标任在 $[-1,1]$。同样的逐坐标论证给出该面的极点：前两坐标固定，其余各取 $\pm1$。$r=2$ 时它只剩一个点。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 若有坐标 $|a_k|<1$，只改这一项作正负对称的小扰动，得到非平凡分解；若所有 $|a_k|=1$，任何凸分解的每个坐标都被区间端值强制相同。所以极点正是符号序列。两条符号序列等权平均在第一坐标只能取 $-1,0,1$，无法按第一个坐标的取值以误差小于 $1/2$ 近似 $a=\frac12 e_1$。式 (24.1) 则允许任意有限个极点与非负权重；对任意有限组求值泛函及正误差限，都能找出一组凸组合同时逼近，不限制为两个等权项。比如第一坐标的 $1/2$ 已可由 $1,-1$ 按 $3/4,1/4$ 得到。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 由三角不等式 $\|\mu-\nu\|\le2$。令 $A$ 为 $\nu$ 的有限支撑，取 $g_\delta(x)=\min(1,\operatorname{dist}(x,A)/\delta)$，再令 $f_\delta=2g_\delta-1$。它连续且范数至多一，在 $A$ 上为 $-1$，距 $A$ 至少 $\delta$ 处为 $1$。限制于 $[0,1]$ 的上述 $\delta$ 邻域的总长度至多 $2|A|\delta$，所以 $\mu(f_\delta)\ge1-4|A|\delta$，且 $\nu(f_\delta)=-1$。令 $\delta\downarrow0$，得到算子范数至少 $2$。有限矩求积只匹配预先指定的有限个测试函数；这里用于区分的 $f_\delta$ 可以随 $\nu$ 的支撑改变，因此并无矛盾。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 取两节点 $s=\pm1/\sqrt3$，各给权重 $1/2$，一阶与三阶矩因对称性为零，二阶矩为 $1/3$，与 $\frac12\int_{-1}^1 s^2\,ds=1/3$ 相符。若仅一个点，一阶矩零迫使它是 $0$，而这给二阶矩零，故不可能。指定的两点给四阶矩 $1/9$，均匀概率测度的四阶矩为 $1/5$，所以该求积公式不能精确积分四次幂函数。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 对二维点 $(j,j^2)$，$j=0,1,2,3$，取 $\beta=(1,-3,3,-1)$。直接相加有 $\sum\beta_j=\sum j\beta_j=\sum j^2\beta_j=0$。正分量在 $0,2$ 号，故 $t=\min(1/4,1/12)=1/12$。新权重为 $(1/6,1/2,0,1/3)$，仅有三个正权重且总和为一。新一阶矩 $1/2+3(1/3)=3/2$，二阶矩 $1/2+9(1/3)=7/2$；原一阶、二阶矩分别为 $(0+1+2+3)/4$ 和 $(0+1+4+9)/4$，故各阶矩保持不变。约简参数不得超过首次出现零权重的值，否则继续沿同一方向调整将使 $j=2$ 负权。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**习题 25.1 解。** 对 $\lambda\ge0$ 写 $r=(1+\lambda)^{-1}$，则 $(\alpha+\lambda)^{-1}=g_\alpha(r)$，其中
$$
 g_\alpha(r)=\frac{r}{1+(\alpha-1)r},\qquad g_\alpha(0)=0 .
$$
对每个 $\alpha>0$，分母在 $[0,1]$ 上有正下界，故引理 25.1 可用于 $g_\alpha$，可得对每个固定参数的强收敛。若 $\alpha,\beta\ge a>0$，则 $|(\alpha+\lambda)^{-1}-(\beta+\lambda)^{-1}|\le a^{-2}|\alpha-\beta|$，该 Lipschitz 常数与 $\lambda$ 无关。因而在任何正紧区间可以先应用有限参数网格上各点的强收敛，再用该一致界估计网格点间的误差，得到对固定向量的参数一致性。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**习题 25.2 解。** $P_n$ 在第 $n$ 个轴上本征值为一，其他方向为零。记 $u_n$ 为 $u$ 的第 $n$ 个坐标，则
$$
 (T_n(t)-T(t))u=-(1-e^{-t})u_n e_n .
$$
在 $0\le t\le T_*$ 上，固定初值的最大范数是 $(1-e^{-T_*})|u_n|\to0$。若还取所有单位初值的上确界，则取 $u=e_n$ 即得 $1-e^{-T_*}$，在 $T_*>0$ 时不趋于零。因此，当初值允许随 $n$ 变化而取遍单位球时，不能得到算子范数收敛。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**习题 25.3 解。** 给定固定正时刻的谱乘子 $r=e^{-t_0\lambda}$，则
$$
 (1+\lambda)^{-1}=g(r),\qquad g(r)=\frac{1}{1-t_0^{-1}\log r}\quad(0<r\le1).
$$
将 $g(0)$ 定为零后，它在 $[0,1]$ 上连续。热算子为正收缩算子，把引理 25.1 用于 $e^{-t_0A_n}$ 这列算子，得到 $g(e^{-t_0A_n})\to g(e^{-t_0A})$ 强收敛。由谱演算可知左右两端分别为 $R_n$ 和 $R$，再用定理 25.2 就得到包括零时刻在内的热半群收敛。上述论证仅使用有界连续函数演算，而不需对趋近零的热半群谱值取无界逆。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**习题 25.4 解。** 写 $P_n=\mathbf1_{[\eta,1]}(R_n)$，$P=\mathbf1_{[\eta,1]}(R)$。取连续函数 $g_\varepsilon$，在 $\eta-\varepsilon$ 以下为零，$\eta+\varepsilon$ 以上为一，中间线性连接。再取连续 $0\le h_\varepsilon\le1$，在 $[\eta-\varepsilon,\eta+\varepsilon]$ 上等于一，支撑在 $[\eta-2\varepsilon,\eta+2\varepsilon]$。于是
$$
 \|(P_n-g_\varepsilon(R_n))u\|^2\le
 \langle h_\varepsilon(R_n)u,u\rangle.
$$
固定 $\varepsilon$，由连续谱演算的强收敛，右端趋于极限谱测度下的 $\int h_\varepsilon\,d\mu_u$。$R$ 在 $\eta$ 处无本征向量，故 $\mu_u(\{\eta\})=0$，该积分随 $\varepsilon\downarrow0$ 而趋零。对 $R$ 应用同一 $g_\varepsilon$ 逼近估计，三角不等式给出 $P_nu\to Pu$。反例取 $R_n=(1-\frac1{n+1})\eta I$、$R=\eta I$，则 $P_n=0$、$P=I$；这些算子均可表示为相应非负标量算子的预解算子。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**习题 25.5 解。** $(I+A_n)^{-1}=(n+1)^{-1}I\to0$，且收敛依算子范数成立。零算子不是非零 $\mathcal H$ 上任何非负自伴算子的一处预解算子，因为这样的预解算子必须单射且值域稠密。对 $t>0$，$e^{-nt}I\to0$，而在 $t=0$ 每项仍是 $I$。对非零 $u$，极限在正时刻恒为零，不能在零时刻扩展为以 $u$ 为初值的强连续轨道，所以没有定理 25.2 所需的极限生成元。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**习题 26.1 解。** 由定理的证明，$J_n(u_n)\to J_\infty(u_\infty)$，又 $u_n\to u_\infty$ 强成立，所以
$$
 a_n[u_n]=J_n(u_n)-\|u_n-f\|^2
 \longrightarrow J_\infty(u_\infty)-\|u_\infty-f\|^2=a_\infty[u_\infty].
$$
(26.2) 的右端是两个非负项之和且趋零，因而 $a_n[u_n-u_\infty]\to0$。但 $u_n$ 不一定在 $D_\infty$；例如例 26.3 若 $f_k=1/k$，则 $f\in\ell^2$ 而每个固定 $n$ 的解在 $k>n$ 时等于 $1/((n+1)k)$，其 $\sum_k k|u_{n,k}|^2$ 发散。因此 $u_n$ 不属于极限二次型的定义域，扩展值 $a_\infty[u_n]=+\infty$，不能代替这里的 $a_n[u_n]$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**习题 26.2 解。** 在 $k\le n$ 上两算子相同。在 $k>n$ 上，预解乘子之差为 $(1+n)^{-1}-(1+k)^{-1}$，随 $k$ 递增，其上确界为 $(1+n)^{-1}$；所以这正是差的算子范数。同理，在固定 $t>0$，热乘子差的上确界为 $e^{-nt}$，即热算子之差的算子范数。若 $T>0$，对 $0<t\le T$ 取上确界却得到 $1$，与 $n$ 无关；$t=0$ 时算子之差为零亦不改变此上确界。这与定理对每个固定初值在包含零时刻的紧区间上强一致收敛不矛盾。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**习题 26.3 解。** 由二阶矩阵求逆公式得
$$
 (I+A_n)^{-1}=\frac1{3n+8}
 \begin{pmatrix}n+3&-1\\-1&3\end{pmatrix}
 \longrightarrow \begin{pmatrix}1/3&0\\0&0\end{pmatrix}.
$$
它与极限的差为 $(3n+8)^{-1}\begin{pmatrix}1/3&-1\\-1&3\end{pmatrix}$，是迹为 $10/[3(3n+8)]$ 的非负秩一矩阵，因此范数误差恰为这个量，属于 $O(n^{-1})$。形式是 $2x^2+2xy+(2+n)y^2$，有限极限要求 $y=0$。在极限子空间即水平轴上极限算子乘以 $2$，复合原空间到该子空间的正交投影后得 $(x,y)\mapsto(x/3,0)$。所得算子有非零核，不能是整个二维空间上任意非负自伴算子的预解算子。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**习题 26.4 解。** 在预解变分方程中取测试向量为 $u_n$ 并取实部，记 $r_n=\|u_n\|_{L^2(1/2,1)}$，得到
$$
 \|u_n\|_{L^2}^2+\|u_n'\|_{L^2}^2+n r_n^2
 =\operatorname{Re}\langle f,u_n\rangle
 \le\|f\|_{L^2}r_n .
$$
该估计利用了右端函数只支撑于右半区。若 $r_n=0$，由上式也得 $u_n=0$；否则除以 $r_n$ 得 $r_n\le\|f\|_{L^2}/n$。代回同式，舍去非负的梯度项及惩罚项，得到 $\|u_n\|_{L^2}^2\le\|f\|_{L^2}^2/n$。极限在这里必为零，因为源项支撑于吸收强度趋于无穷大的区域。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**习题 26.5 解。** 令 $P_{\le n}$ 为到前 $n$ 个坐标的正交投影。$A_n=P_{\le n}$、$a_\infty[u]=\|u\|^2$ 在整个 $\ell^2$ 上有限，所以 $A_\infty=I$。预解算子 $I-P_{\le n}/2$ 强趋 $I/2$，其差为 $(I-P_{\le n})/2$，算子范数始终为 $1/2$。热算子 $I+(e^{-t}-1)P_{\le n}$ 与极限 $e^{-t}I$ 的差为 $(1-e^{-t})(I-P_{\le n})$，固定正时刻的范数为 $1-e^{-t}$。故递增形式的强预解收敛并不一般蕴含算子范数收敛。

</div>

## 第二十七章

[返回章末习题](27_compact_convex_barycenters_and_extreme_probability_measures.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 区间的连续仿射函数由恒等函数与常数函数线性生成，因此重心正是一次矩：
$$
b(\mu)=\int_0^1 x\,(2x)\,dx=\tfrac23,\qquad
\int x^2\,d\mu=\int_0^1 2x^3\,dx=\tfrac12.
$$
于是 Jensen 差为 $1/2-(2/3)^2=1/18$。该概率测度不是 Dirac 测度，因此Jensen 差严格为正，与严格凸的 Jensen 不等式一致。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 对有限支撑概率直接逐坐标加权。第一测度集中于一对相对的顶点，重心为 $(1/2,1/2)$。第二测度的重心为 $\frac14(0,1)+\frac34(1,0)=(3/4,1/4)$。由重心映射的仿射性，混合概率的重心是
$$
\tfrac23(1/2,1/2)+\tfrac13(3/4,1/4)=(7/12,5/12).
$$
亦可将混合概率在四个顶点上分别计算测度质量并进行加权求和；两种算法相同是因为一次坐标积分本身是线性的。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 重心为 $x=(1/2,1/4)$，其凸函数值 $g(x)=1/4+1/16=5/16$。三点上的 $g$ 值分别是 $0,1,1$，故 $\int g\,d\mu=3/4$，差为 $7/16$。若要重心仍为 $x$ 且取得 Jensen 等号，因为 $g$ 在这个三角形上严格凸，唯一可能的测度是 Dirac 测度 $\delta_{(1/2,1/4)}$；它的均值确是 $x$，而对单点 Dirac 测度恰成立 Jensen 等式。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 取弱连续仿射函数 $u(y)=\langle x,y\rangle$。由 $\|x\|=1$ 与 $\|y\|\le1$，$u(y)\le1$；若 $u(y)=1$，则
$$
\|y-x\|^2=\|y\|^2+1-2u(y)\le0,
$$
所以等号集只有 $x$。具有重心 $x$ 的概率满足 $\int u\,d\mu=u(x)=1$，故非负函数 $1-u$ 的积分为零，得到 $u(y)=1$ 几乎处处。于是测度集中于 $\{x\}$，即 $\delta_x$。此处该单个仿射函数在单位球上的最大值点恰为指定极点。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 命题 27.4 给唯一的极点表示为 $\delta_*\sigma$，即 $S$ 上的 Lebesgue 概率测度在将 $s$ 映为 $\delta_s$ 的映射下的推前测度。因为 $\delta:S\to K$ 单射，任意单点 $\{\delta_s\}$ 的质量是 $\sigma(\{s\})=0$。函数 $\eta\mapsto\int t^2\,d\eta(t)$ 在 $\eta=\delta_s$ 时的取值为 $s^2$，故该函数的积分为 $\int_0^1 s^2\,ds=1/3$。集中在极点并不要求概率在单个极点上有原子。

</div>

## 第二十八章

[返回章末习题](28_metrizable_choquet_representation_and_nonclosed_extreme_points.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 设顶点 $(1,1)$ 质量为 $t$。由第一、第二坐标的重心方程，$(1,0)$ 与 $(0,1)$ 各自质量必须是 $p-t$ 与 $q-t$，剩下 $(0,0)$ 的质量则为 $1-p-q+t$。全部四个权重非负等价于
$$
\max(0,p+q-1)\le t\le\min(p,q).
$$
每个允许的 $t$ 都直接满足总质量和两条重心方程，故上述条件亦充分。中心 $p=q=1/2$ 的允许区间为 $[0,1/2]$，具有无穷多种表示；两个端点相当于分别使用两条对角线的端点。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 首先对 $e_1$ 赋予质量 $1/2$，对 $-e_2$ 赋予质量 $1/4$，总质量为 $3/4$，加权向量和已等于 $x$。余下的 $1/4$ 可分别给 $e_3,-e_3$ 各 $1/8$，构造第一种表示；也可给 $e_4,-e_4$ 各 $1/8$，构造第二种表示。这两份总和都是 $1/2+1/4+1/8+1/8=1$，所增的两个端点质量相等，对重心的贡献相互抵消，所以仍是 $x$。但第一测度在 $e_3$ 处有正质量，第二测度在该点无质量，因而确实不同。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 每个坐标在弱拓扑中连续，单位球上 $|y_j|\le1$，故以 $\sum_j2^{-j}$ 控制的级数一致收敛，$\Phi$ 弱连续。逐坐标展开平方有
$$
\frac{\Phi(y)+\Phi(z)}2-\Phi\left(\frac{y+z}2\right)
=\frac14\sum_{j\ge1}2^{-j}(y_j-z_j)^2.
$$
当 $y\ne z$ 时至少一项严格为正。类似地，任意 $0<t<1$ 的凸组合的差为 $t(1-t)$ 乘同一个正平方和，故严格凸。另一方面 $e_j$ 对任一 $\ell^2$ 连续线性泛函的取值趋于零，即 $e_j$ 弱趋零，但 $\|e_j\|_2^2=1$ 不趋 $\|0\|_2^2=0$。因此故范数平方不是弱连续函数，不能据此保证定理 28.2 所要求的测度积分泛函的弱星连续性。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 所有 $e_j$ 是极点，而对任意 $a\in c_0$，$\langle e_j,a\rangle=a_j\to0$，故 $e_j$ 弱星趋于非极点零。反过来 $(1-1/n)e_1$（$n\ge2$）的范数小于一，所以是非极点；它范数趋于 $e_1$，也弱星趋于极点 $e_1$，故非极点集也不闭。对给定的 $\mu$，零的每个弱星邻域都含某个 $e_j$，从而有正 $\mu$ 质量，所以零属于闭支撑；但 $\mu(\{0\})=0$，其原因是所有原子都在 $e_j$，没有一个等于零。这表明闭支撑的定义并不要求支撑上的每个点有正单点质量。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 在正方形上 $a^2+b^2\le a+b$，且等号恰在四个角点。对重心为 $(1/2,1/2)$ 的任意概率，有 $\int(a+b)=1$，故 $\int\Phi\le1$。中心可以由对角两点各一半得到，而它们都取等号，故最大值是一。若某个概率测度达到最大值，非负函数 $a+b-\Phi(a,b)$ 的积分为零，因此该测度集中于四个顶点；反过来任意集中于四个顶点且重心为指定点的概率测度均达到最大值一。由练习 28.1，它们的权重在 $(0,0),(1,0),(0,1),(1,1)$ 顺序下为 $(t,1/2-t,1/2-t,t)$，其中 $0\le t\le1/2$。$\Phi$ 对点是严格凸的，但 $\mu\mapsto\int\Phi\,d\mu$ 对概率是线性的；这两个层面的性质不能混为一谈。

</div>


## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**练习 29.1 解。** 由 Hilbert 空间的 Riesz 表示，每个连续线性泛函均可表示为与某个 $\ell^2$ 向量的内积。该向量的第 $j$ 项趋于零，所以泛函在 $e_j$ 上的值趋于零。对 $y=\sum_{\ell=1}^m a_\ell e_{j_\ell}$，由基向量的正交性得 $\|y\|^2=\sum_\ell a_\ell^2$，而 Cauchy–Schwarz 给 $1=(\sum_\ell a_\ell)^2\le m\sum_\ell a_\ell^2$。等权 $a_\ell=1/m$ 达到该下界，故所求最小范数为 $m^{-1/2}$；它不超过 $\epsilon$ 当且仅当 $m\ge \epsilon^{-2}$（同时 $m$ 为正整数）。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**练习 29.2 解。** 由定理 29.1，范数闭的单位球弱闭，所以球面的弱闭包包含于闭球。若 $\|x\|<1$，在 $x^\perp$ 中选一个正交归一序列 $u_j$。由 Bessel 不等式，任意固定向量与 $u_j$ 的内积趋于零，故 $u_j\rightharpoonup0$。于是 $x+\sqrt{1-\|x\|^2}\,u_j$ 的范数恒为一，且弱收敛到 $x$。结合单位球面本身，得弱闭包恰为整个闭球。函数 $F(x)=-\|x\|$ 范数连续，但在单位弱零序列处 $\liminf F(u_j)=-1<F(0)=0$，所以不弱下半连续。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**练习 29.3 解。** 任一连续泛函在第 $j$ 块取同一个值 $f(e_j)$，这个值随块序号趋零；当序列下标趋于无穷时，块序号亦趋于无穷，所以原序列弱收敛到零。令 $N_j=\sum_{i=1}^j 2^i=2^{j+1}-2$，在第 $j$ 块结束处，平均向量的 $e_j$ 坐标是 $2^j/N_j>1/2$，所以其范数大于 $1/2$，不能范数趋零。不过对每个连续泛函标量算术平均仍趋零，所以这些平均向量也弱收敛到零。此反例否定预定等权平均的范数收敛性，并不否定 Mazur 引理所允许的适当凸权选择。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**练习 29.4 解。** 范数的平方是凸函数：先对范数用三角不等式，再应用非负实数平方函数的凸性。$Ax-b$ 为仿射连续映射，所以 $F$ 连续且凸。又有 $F(x)\ge\lambda\|x\|^2$，从而所有有限次水平集有界；定理 29.4 应用于 $C=X$ 即得极小点。若 $X$ 的范数严格凸，对 $x\ne y$，当两者范数不同，平方对两个不同非负数的凸性给严格不等式；当范数相同并且正，则单位化后严格凸性给严格的范数不等式，平方仍严格。因此 $\|\cdot\|^2$ 严格凸，乘以正系数并与另一凸函数相加后仍严格凸，极小点唯一。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**练习 29.5 解。** 线性泛函 $\ell(x)=\sum_j2^{-j}x_j$ 绝对收敛且 $|\ell(x)|\le\|x\|_\infty$，故其水平集 $C$ 闭且凸。取前 $N$ 项都为 $(1-2^{-N})^{-1}$、其余为零的向量 $x^{(N)}$，便有 $\ell(x^{(N)})=1$，所以非空。对任意 $x\in C$ 有 $\|x\|_\infty\ge1$，而 $\|x^{(N)}\|_\infty=(1-2^{-N})^{-1}\to1$，故下确界为一。若有 $x\in C$ 取到一，则每个 $x_j\le1$，且 $\sum_j2^{-j}(1-x_j)=0$。各项非负、权均正，只能每个 $x_j=1$，这不是 $c_0$ 中的向量。范数本身连续且凸，所有有限次水平集有界；此例与定理 29.4 的区别在于缺少 $c_0$ 的反身性，故反身性假设不能一般省去。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**练习 30.1 解。** 若 $0\le u\le1$，凹函数 $t^{1/p}$ 在 $t=1$ 的切线给 $(1-u)^{1/p}\le1-u/p$。用 (30.2) 取 $u=(\epsilon/2)^p$ 得所求模量下界。令 $h=\|x-y\|$，由 (30.5) 取 $c=1/(p2^p)$、$s=p$，得到
$$
\|P_Cx-P_Cy\|_p\le (2^{p+1}p)^{1/p}R_0^{1-1/p}h^{1/p}.
$$
另一方面，$(d+2h)^p-d^p\le2pR_0^{p-1}h$，代入 (30.6) 得上界 $2p^{1/p}R_0^{1-1/p}h^{1/p}$，等于前一个常数除以 $2^{1/p}$。后一估计利用了一个残差范数精确等于 $d$ 而非仅以 $R_0$ 估计的条件。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**练习 30.2 解。** 对 $x=(x_1,x_2)$，最小化 $\|(x_1-t,x_2)\|_4$ 时 $t=x_1$，而将 $x_2$ 换为 $x_2-b$ 最小值点仍为同一 $t$。所以 $P_Cx=(x_1,0)$、$P_Dx=(x_1,b)$，投影点间距离恒为 $b$。在任一条直线上，每个点到另一条直线的距离恰为 $b$，故 Hausdorff 距离是 $b$。一般地，$c\in C$ 与对应点 $c+v\in D$ 的距离不超过平移向量的范数，反向亦然，故 $d_H(C,D)\le\|v\|$。最小化 $c\mapsto\|x-(c+v)\|$ 同最小化 $c\mapsto\|(x-v)-c\|$ 完全相同，由最近点的唯一性得到 $P_Dx=P_C(x-v)+v$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**练习 30.3 解。** $\ell^p$ 距离的 $p$ 次幂是各坐标代价的和，被约束为零的坐标对该和式的贡献固定，其余坐标的最优取值为 $x$ 的对应坐标。所以 $P_Cx=(0,x_2,x_3,\ldots)$、$P_{C_N}x=(0,x_2,\ldots,x_N,0,\ldots)$。于是
$$
d(x,C_N)^p-d(x,C)^p=\sum_{j>N}|x_j|^p
=\|P_{C_N}x-P_Cx\|_p^p .
$$
式（30.8）给出同一尾和的 $1/p$ 次幂乘 $2^{1-1/p}$，在这个可逐坐标求解的特例中最优常数为一。若 $j>N$ 且 $j\ge2$，$t e_j\in C$ 到 $C_N$ 的距离是 $|t|$，令 $|t|\to\infty$ 即得无限 Hausdorff 距离。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**练习 30.4 解。** 记近似点为 $y$，先取 $c=P_Cy$，所以 $\|c-y\|_4\le\eta$，且 $\|x-c\|_4\le d+\epsilon+\eta$，其中 $d=d(x,C)$。令 $p=P_Cx$。式（30.2）作用于 $x-c,x-p$，由凸性，中点属于可行集，故
$$
d^4+2^{-4}\|c-p\|_4^4
\le\tfrac12\big((d+\epsilon+\eta)^4+d^4\big).
$$
从而 $\|y-p\|_4\le \eta+2^{3/4}\big((d+\epsilon+\eta)^4-d^4\big)^{1/4}$。第一项 $\eta$ 估计由近似可行点移至可行集的距离；第二项中的 $\eta$ 反映该修正对目标距离的影响。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**练习 30.5 解。** 非负函数的凸组合仍非负；若 $g_j\ge0$ 且 $g_j\to g$ 于 $L^p$，则 $g_-=\max(-g,0)\le|g_j-g|$ 几乎处处，故 $g_-=0$，所以集合闭凸。对实数 $a$，在 $b\ge0$ 中最小化 $|a-b|$ 的唯一解是 $a_+=\max(a,0)$。对函数逐点应用并积分得 $P_C f=f_+$，它在 $L^p$ 中，因为 $|f_+|\le|f|$。标量不等式 $|a_+-b_+|\le|a-b|$ 直接给非扩张。该非扩张性来自约束集的逐点结构，是比一般一致凸空间中的连续性估计更强的性质。

</div>

## 第三十一章

[返回章末习题](31_order_units_states_and_kadison_representation.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 逐点序下的 $p(v)$ 是函数在 $[0,1]$ 上的最大值。配方 $t-t^2=\tfrac14-(t-\tfrac12)^2$ 得最大值 $1/4$ 在 $t=1/2$ 取得，最小值 $0$ 在任一端点取得。故 $p(v)=1/4,\ p(-v)=0,\ \|v\|_e=1/4$。在 $1/2$ 处的点求值态使 $v$ 的取值达到最大；在 $0$ 或 $1$ 处的点求值态使 $-v$ 的取值达到最大。每个点求值都是正的且在常值函数 $1$ 上取值 $1$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 以标准坐标基 $e_j$ 记 $p_j=s(e_j)$。正性等价于每个 $p_j\ge0$：必要性由 $e_j\ge0$，充分性来自正向量是这些基的非负线性组合。全一序单位的归一化要求 $\sum_jp_j=1$。所以态恰对应标准概率单纯形，对应的态为 $s(v)=\sum_j p_jv_j$。对偶弱星收敛在有限维中恰等价于所有 $p_j$ 逐坐标收敛，也就是这个单纯形的通常拓扑。由于态的取值为各坐标的凸组合，$|s(v)|\le\max_j|v_j|$，选择对应绝对值最大坐标的点求值态即可取等，所以序单位范数为 $\max_j|v_j|$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 实对称矩阵上的迹配对非退化（若 $D\ne0$，则 $\operatorname{tr}(D^2)>0$），故每个实线性泛函恰有一个对称矩阵代表 $D$。将正性条件应用于半正定矩阵 $uu^{\mathsf T}$，得 $u^{\mathsf T}Du=s(uu^{\mathsf T})\ge0$，故 $D$ 必为半正定。反过来若 $D$ 半正定，把它写成非负权重的正交秩一投影之和，则当 $A$ 半正定时 $\operatorname{tr}(DA)\ge0$。归一化正好是 $\operatorname{tr}D=1$。

给定矩阵的单位特征向量 $(1,1)/\sqrt2$ 和 $(1,-1)/\sqrt2$ 分别有特征值 $3,-1$。条件 $-RI\le A\le RI$ 恰是两特征值均落在 $[-R,R]$，故 $\|A\|_e=3$。取 $D$ 为第一特征向量张成的子空间的秩一投影，得 $s(A)=3$，达到等号。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 若拉回满射，按态的范数公式，
$$
\|Jv\|_e=\sup_{s\in S(W)}|s(Jv)|
=\sup_{r\in S(V)}|r(v)|=\|v\|_e.
$$
反过来，若 $J$ 等距，则单射，且任一态 $r$ 经同构转移到 $J(V)$ 上得到范数一、在 $J(e_V)=e_W$ 上取一的线性泛函。Hahn–Banach 将其保范数延拓至 $W$；这个延拓仍在 $e_W$ 上取一，依第三十一章的范数一归一化判据为正，故是 $W$ 的态。其拉回等于 $r$，所以满射。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 写 $v(t)=|t-\tfrac12|$，取实多项式 $p_j$ 一致逼近 $v$（例如 Bernstein 多项式）。逐点序给多项式的序单位范数就是一致范数；由定理 31.1，态上的 $\widehat p_j$ 是一致 Cauchy 序列，故一致收敛到某个连续仿射函数 $F$。若 $F=\widehat p$ 对应某个多项式 $p$，则对每个点求值态 $s_t$，有
$$
p(t)=\widehat p(s_t)=F(s_t)=\lim_j p_j(t)=|t-\tfrac12|.
$$
但右边在 $1/2$ 不可微而多项式可微，矛盾。因此该表示的像为真子空间；它在整个 $A(K)$ 中的一致稠密性正是定理 31.2。

</div>

## 第三十二章

[返回章末习题](32_bauer_simplices_and_affine_vector_lattices.md#习题)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 两函数在端点 $0,1$ 的值分别为 $(-1,1)$ 与 $(1,0)$。仿射上确界由端点处的逐点最大值 $(1,1)$ 作仿射延拓，故为常值 $1$；下确界由端点最小值 $(-1,0)$ 作仿射延拓，故为 $x-1$。在中点 $x=1/2$，两原函数值为 $0,1/2$，逐点最大为 $1/2$、最小为 $0$。仿射上、下确界值则分别为 $1,-1/2$，因此两个格运算在内部都不同于逐点运算。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** $1$ 是两个坐标函数的上界；而 $x+y+1-x=y+1\ge0$、$x+y+1-y=x+1\ge0$，故后者也是上界。若存在最小仿射上界 $h$，则 $\max(x,y)\le h\le\min(1,x+y+1)$。在顺序为 $(-1,-1),(-1,1),(1,-1),(1,1)$ 的四个角点上，两端界均依次取值 $(-1,1,1,1)$，所以 $h$ 必取这些值。然而两条对角线有同一个中点，任一仿射函数在一条对角线两端的和等于在另一条两端的和，但上述取值分别给出 $-1+1=0$ 与 $1+1=2$。矛盾，故不存在最小仿射上界。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 极点恰为 Dirac 概率 $\delta_t$，而 $\mu$ 在这一极点边界上的代表测度为映射 $t\mapsto\delta_t$ 下 $\mu$ 的推前测度。这可由第二十七章关于概率空间的重心计算得到。两函数的边界值分别为 $t,1-t$，故由定理 32.2 其仿射下确界为
$$
(f\wedge g)(\mu)=\int\min(t,1-t)\,d\mu .
$$
在 $\mu=(\delta_0+\delta_1)/2$ 处，两端都使 $\min(t,1-t)$ 为零，故下确界值为零；但 $f(\mu)=g(\mu)=1/2$，逐点最小值是 $1/2$。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 凸集乘积中的 $(x,y)$ 是极点恰当 $x,y$ 分别是因子的极点：若某一分量具有非平凡凸分解，保持另一分量不变即可构造该点的非平凡凸分解；若两分量都是极点，则任何严格凸组合在两坐标上均只能为平凡凸分解。于是乘积极点集为闭集 $\operatorname{ext}K_1\times\operatorname{ext}K_2$。由极点生成，两个非平凡因子各有至少两个不同极点，分别取 $x_1,x_2$ 与 $y_1,y_2$。各给一半权重的两份概率
$$
\tfrac12(\delta_{(x_1,y_1)}+\delta_{(x_2,y_2)}),\qquad
\tfrac12(\delta_{(x_1,y_2)}+\delta_{(x_2,y_1)})
$$
均集中于乘积极点集，且为不同的概率测度。它们的重心却同为 $((x_1+x_2)/2,(y_1+y_2)/2)$，所以边界代表不唯一，乘积不是 Bauer 单纯形。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 由定理 32.2，$A(K)\cong C(E,\mathbb R)$，其中 $E$ 是紧极点集。若 $E$ 有 $m$ 个互异点，可在任意两点之间用仿射分点函数构造分别取值为 $1$ 和 $0$ 的函数。对每个选定点，将对该点与其余各点所构造的函数在 $E$ 上相乘，得到在它取 $1$ 而在其余各点取 $0$ 的连续函数。这样 $m$ 个函数线性独立，故 $m\le n$。因此 $E$ 有限；若有 $k$ 个点，则 $C(E,\mathbb R)\simeq\mathbb R^k$，给 $k=n$。

若这 $n$ 个极点仿射相关，其关系系数和为零且不全零，把正、负部分分别归一得到两个不同的极点代表测度，重心相同；这与定理 32.2 的唯一性相矛盾，所以它们仿射独立。由极点生成，$K$ 是这些点的凸包。反过来，对有限单纯形，任意顶点取值均可通过重心坐标唯一延拓为连续仿射函数，且正性由各顶点判定，得到到 $\mathbb R^n$ 逐坐标序的同构，故是向量格。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 令 $Tx=(\sum_j x_j)e_1$，其中 $e_1\in\ell^2$。所得算子秩为一且范数为一；对 $e_{N+1}$，有 $TQ_Ne_{N+1}=e_1$，故 $\|TQ_N\|=1$。而 $P_NT=T$ 对 $N\ge1$ 成立。输入截断判据在该端点失效的原因是尾部向量未必弱收敛于零：$(\ell^1)^*=\ell^\infty$，无穷常数泛函的尾部范数始终为一，且单位向量列在此泛函上的值恒为一。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 这里 $1/r=1/2-1/4=1/4$，故有界当且仅当 $\sum j^{-4\beta}<\infty$，即 $\beta>1/4$。由积分比较，
$$
 \int_{N+1}^\infty x^{-4\beta}\,\mathrm dx
 \le\sum_{j>N}j^{-4\beta}
 \le\int_N^\infty x^{-4\beta}\,\mathrm dx .
$$
两端具有相同的渐近首项 $N^{1-4\beta}/(4\beta-1)$，取四次方根即得
$$
 \|D_w-P_ND_w\|\sim(4\beta-1)^{-1/4}N^{1/4-\beta}.
$$
当 $\beta=1/4$ 时乘子不存在有界延拓，因而不能谈论随 $N$ 趋于无穷而衰减的有界算子范数误差。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 由输入、输出块各自的支撑不交，
$$
 a m^{1/q}-E\le \left\|T\sum_{j=1}^m x_j\right\|_q
          \le M m^{1/p}.
$$
若 $E\le a m^{1/q}/2$，则 $(a/2)m^{1/q}\le M m^{1/p}$。由于 $q<p$，得到 $m\le(2M/a)^{1/(1/q-1/p)}$。因此若块逼近误差不超过输出主块范数下界的一半，就该维数上界仍具有相同的增长指数。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 由 Pitt 定理，$T$ 紧。输出截断判据给 $\|T-P_NT\|\to0$。对每个 $N$，$(P_NT)^*=T^*P_N^*$ 是有限秩，并且 $\|T^*-(P_NT)^*\|=\|T-P_NT\|$。故 $T^*$ 是有限秩算子的范数极限，从而紧。即使 $q=1$ 使伴随的定义域成为 $\ell^\infty$，上述论证仅依赖原算子的输出截断所给出的有限秩逼近，不要求在 $\ell^\infty$ 中逐一截坐标。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 取 $\ell^q$ 的恒等算子。对任何固定 $x$，由序列范数的定义， $\|Q_Nx\|_q\to0$；取 $e_{N+1}$ 即得 $\|Q_N\|=1$，恒等不紧。后一假设等价于 $\|Q_NT\|^q\to0$，于是 $P_NT$ 有限秩且按范数逼近 $T$。两种条件的区别在于收敛是否对整个输入单位球一致。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 由 (34.2)，$b_n(I_{2,4})=n^{-1/4}$。每个有限维 $E$ 的单位球面紧，定义中的最小值达到。因此当 $n^{-1/4}\le\delta$ 时，对每个 $E$ 都能选到所求单位向量；最小维数为 $\lceil\delta^{-4}\rceil$。若维数再低，前 $n$ 个坐标的子空间上，$\|x\|_4/\|x\|_2$ 的最小值恰为 $n^{-1/4}>\delta$，由等模坐标的向量达到。故所给维数下界不能减小。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 对任意 $n$ 维候选子空间 $E$，若 $A|_E$ 具有非零核，则 $BTA$ 在 $E$ 上的最小值为零。若 $A|_E$ 单射，$AE$ 是 $n$ 维。取其中单位向量 $y$，使 $\|Ty\|\le b_n(T)$（固定有限维子空间的单位球面紧，故最小值可达到）。令 $x\in E$ 满足 $Ax=y$，则 $\|x\|\ge1/\|A\|$。将 $x$ 归一后，$\|BTA(x/\|x\|)\|\le\|B\|\|A\|\|Ty\|$。对所有 $E$ 取上确界即得，包括算子为零的显然情形。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 令 $1/r=1/p-1/q$。精确式为 $b_n=(\sum_{j=1}^n j^{\beta r})^{-1/r}$。将和乘 $n^{-(\beta r+1)}$ 得到对 $x^{\beta r}$ 在 $[0,1]$ 上的 Riemann 和，极限 $1/(\beta r+1)$，故
$$
 b_n\sim (\beta r+1)^{1/r} n^{-\beta-1/r}.
$$
若 $\beta>0$，对角截除误差等于或至多为 $\sup_{j>N} w_j$，趋于零；有限秩逼近给紧性。若 $\beta=0$ 是恒权包含，单位向量的像不构成相对紧集。改变的是紧性及 $b_n$ 的衰减率；这对 $q=\infty$ 同样成立。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** (34.2) 给 $b_n=1/n$。秩小于一的有界线性算子只能为零算子，故 $a_1=1$。取题中秩一 $F$，$I-F$ 的每个列向量仅具有 $\pm1/2$ 两种坐标。从 $\ell^1$ 到 $\ell^\infty$ 的算子范数等于列范数的上确界：上界由绝对收敛求和，下界由逐个代入标准基向量得到。因此 $\|I-F\|=1/2$，给 $n\ge2$ 的上界。对任意有限秩 $G$，$(Ge_j)$ 有 Cauchy 子序列，故可取 $j\ne k$ 使 $\|Ge_j-Ge_k\|_\infty<\varepsilon$。于是
$$
 \|I-G\|\ge\frac{\|(I-G)(e_j-e_k)\|_\infty}{\|e_j-e_k\|_1}
            \ge\frac{1-\varepsilon}{2}.
$$
令 $\varepsilon\downarrow0$，得 $a_n=1/2$ 对所有 $n\ge2$ 成立。该秩一修正利用了无穷常数序列属于目标空间的事实；有限 $q$ 时该性质不成立。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 当 $n\le m$，在 $P_m$ 的值域内取一个 $n$ 维空间，每个单位向量在投影下保持不变，所以 $b_n(P_m)=1$。当 $n>m$，任意 $n$ 维空间都有非零投影核，故 $b_n(P_m)=0$。固定 $n$ 总能取 $m\ge n$，所以 $\lim_n\sup_m b_n(P_m)=1$；但每个固定 $m$ 最终为零，故 $\sup_m\lim_n b_n(P_m)=0$。因此该算子族不存在统一的 Bernstein 数消失维数，各算子的有限严格奇异性不蕴含相应的一致性质。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 八个向量依次为 $(+,+,+),(+,+,-),(+,-,+),(+,-,-),(-,+,+),(-,+,-),(-,-,+),(-,-,-)$。$r_2=-1$ 限定于第三、四、七、八个子区间，仅第四个子区间的另外两个符号为 $(1,-1)$，条件概率为 $1/4$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 三者的方差都为 $1$。由 (35.3)，四阶矩依次为 $1,2,3-2/N$。对任意方差为一的和，$\sum a_j^4\le(\sum a_j^2)^2=1$，故四阶矩至少为 $1$，一个非零系数时达到。若采用越来越多的等系数符号，则四阶矩趋于 $3$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** 在 $\sigma=1$ 的条件下上界为 $5!!=15$。三个随机符号之和在归一化前的绝对值以概率 $1/4$ 等于 $3$，以其余概率取值为 $1$。归一化后六阶矩为 $(3^6/4+3/4)/3^3=61/9$，小于 $15$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** $S=r_1-r_2$ 取 $2$、$-2$ 的概率各为 $1/4$，取零的概率为 $1/2$。因此所求三种范数依次为 $1,\sqrt2,2$；$p=1$ 的定理下界为 $\sqrt{2/3}$。使绝对值达到 $2$ 的是符号向量 $(+,-)$ 与 $(-,+)$ 对应的第二、第三个长度为四分之一的子区间。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** $\sum_jj^{-2}<\infty$，由 (35.4) 得到每个有限指数的收敛。各指数下的收敛都推出依测度收敛，而依测度极限几乎处处唯一，故可用同一个 $f$ 表示。与前 $N$ 位对应的划分上的条件平均保留前 $N$ 项，后续各项的条件平均为零；用它在 $L^1$ 上的收缩性将该结论推广到极限函数。因此在第一个子区间（所有前 $N$ 位都为正）上，$f$ 在该子区间上的平均值等于 $\sum_{j=1}^N1/j$。由于该平均值无界，故 $f$ 不本质有界。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 常数与所有 $r_j$ 正交；对二次项，$r_1r_2r_j$ 至少有一个独立符号出现奇数次，所以积分也为零。线性项的系数由正交性得 $b_1=2,b_2=-1$，其余为零，故 $P f=2r_1-r_2$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** $N=1$ 的模恒为一；$N=2$ 的绝对值分别以二分之一的概率取零或二，期望为一。$N=3$ 的绝对值在 $1,3$ 取值，概率分别 $3/4,1/4$，均值 $3/2$。$N=4$ 的绝对值在 $0,2,4$ 取值，概率依次为 $6/16,8/16,2/16$，均值也是 $3/2$。对 $N=3$，令 $f(y)=\operatorname{sgn}(y_1+y_2+y_3)$，在 $x=(1,1,1)$ 处的投影值正好为随机符号和绝对值的期望 $3/2$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 变换 $x\mapsto-x$ 保持测度，偶函数 $f$ 与 $x_j$ 的乘积为奇函数，积分为零；(36.2) 故得零投影。反例取 $f=x_1x_2x_3$：它为奇函数，却与每个 $x_j$ 正交（乘后总有某个奇次坐标），故其投影亦为零。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 均匀测度下该点的质量为 $2^{-N}$，所以 $\|f_N\|_1=1$，且每个 $\mathbb E(f_N x_j)=1$。因而 $\|Q_Nf_N\|_1=\mathbb E|\sum_{j=1}^N x_j|=M_N$。分析系数的欧氏范数为 $\sqrt N$，不存在一个与 $N$ 无关的 $L^1$ 到 $\ell^2$ 界；此外输出投影算子的范数随 $N$ 发散。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 对每个 $p$，$U_\eta$ 都是等距，故平均投影的范数不超过原投影。基 $w_J$ 的特征性质不依赖范数，仍迫使平均投影等于 $Q_N$，故 $Q_N$ 达到投影范数的最小值。用 (36.1) 的有限维证明，这个最小值对内部指数至多为 $C_p C_{p'}$。对称化论证只确定一个最小范数的投影，不能直接计算此最小范数；两次矩估计也未必在同一个输入达到等号。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** 由 (37.1)，$T_\rho f=2+\rho x_1-3\rho x_2+5\rho^2x_1x_2$。不同 Walsh 字符正交，所以二阶矩为 $4+10\rho^2+25\rho^4$（即 $L^2$ 范数的平方）。常数项不变，二次 Walsh 字符的特征乘子为 $\rho^2$，不同于两个一次项的特征乘子 $\rho$ 不同。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 六次矩展开为 $a^6+15\rho^2a^4b^2+15\rho^4a^2b^4+\rho^6b^6$。代入 $\rho=1/\sqrt5$，四个系数为 $1,3,3/5,1/125$，不大于 $(a^2+b^2)^3$ 的 $1,3,3,1$。首项及 $a^4b^2$ 的系数恰好相等，另外两项的系数严格小于相应系数（若相应的单项式非零）。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** 对非负标量变量 $\|S\|_X$ 用 Hölder，有 $\mathcal M_2\le \mathcal M_1^{1/3}\mathcal M_4^{2/3}$。代入给定的四阶估计，得到 $\mathcal M_2^{1/3}\le3^{1/3}\mathcal M_1^{1/3}$（零范数矩时结论显然成立），即 $\mathcal M_1\ge\mathcal M_2/3$。上述 Hölder 插值应用于标量范数函数，四阶矩估计则由 Banach 空间的三角不等式及正平均算子给出，不要求内积。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** 取 $\rho=(2m-1)^{-1/2}$，定义 $h=\sum_{|J|\le k}\rho^{-|J|}c_J w_J$。那么 $T_\rho h=f$，且按 Walsh 标量正交，
$$
 \|h\|_2^2=\sum_{|J|\le k}\rho^{-2|J|}|c_J|^2
          \le \rho^{-2k}\sum_{|J|\le k}|c_J|^2
          =\rho^{-2k}\|f\|_2^2.
$$
结合 (37.3) 得结论。其中利用了标量 Walsh 字符的正交性，一般 Banach 值系数不满足同样的平方和恒等式。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** 对每个 $\eta$，对应的坐标和为 $\sum_j\varepsilon_j\eta_j$，模至多 $N$；在 $\eta=\varepsilon$ 的坐标上恰为 $N$。因此随机和的范数恒为 $N$，对任意 $1\le p<\infty$ 有 $\mathcal M_p(S)=N$，而未经开方的 $p$ 阶矩为 $N^p$。每个 $x_j$ 的范数为一，故个体范数的平方和根为 $\sqrt N$。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** 这时随机和是 $(\sum_j\varepsilon_j)x$，由独立性可知符号和的方差为 $N$，所以 $R_X=\sqrt N\|x\|$。型估计右边是 $T_r N^{1/r}\|x\|$，若 $r>2$ 右端增长指数严格小于左端，不等式不能对所有维数成立。余型若 $s<2$，左边的 $N^{1/s}$ 又比 $\sqrt N$ 增长快，故余型估计也不能成立。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 单个范数都为一，个体的平方和根恒为 $\sqrt N$。随机和在上述 $N$ 个坐标上的模均为一，因此 $p=1,2,4$ 时范数依次为 $N,\sqrt N,N^{1/4}$。$p=1$ 的这个例子排除型二，但不排除余型二；$p=4$ 排除余型二，但不排除型二；$p=2$ 两种估计均取等号。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 将 $(|a_{j,k}|^p)_j$ 视为 $\ell^{2/p}$ 向量，关于 $k$ 求和并用三角不等式：
$$
 \left(\sum_j(\sum_k|a_{j,k}|^p)^{2/p}\right)^{p/2}
 \le \sum_k\left(\sum_j|a_{j,k}|^2\right)^{p/2}.
$$
两边取 $1/p$ 次幂，便得个体范数的平方和根不超过 $B_p$。当 $p=2$，所用的 $\ell^{2/p}$ 就是 $\ell^1$，而各项都非负，三角不等式为等式。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** Hilbert 空间的 $T_2=C_2=1$，因而 (38.4)、(38.5) 分别都给 $D\ge\sqrt N$。对恒等映射 $\ell^1_N\to\ell^2_N$，$\|J\|=1$（由单位坐标达到）、$\|J^{-1}\|=\sqrt N$（各坐标相等达到）。对恒等映射 $\ell^\infty_N\to\ell^2_N$ 则有，$\|J\|=\sqrt N,\|J^{-1}\|=1$。故两种嵌入均达到相应的失真下界。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 每个 $\|x_j\|_p=1$。由于各支撑两两不交，任意符号和的 $p$ 次范数是 $\sum_j\int_{I_j}|I_j|^{-1}=N$，所以随机和范数恒为 $N^{1/p}$。故型指数不能大于 $p$，余型指数不能小于 $p$；再结合指数的一般取值范围即可。单点测度空间等价于一维标量空间，无法选任意多个不相交的正测度支撑，因此不能使用这个反证。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 由 Hahn–Banach 定理，
$$
 \sup_{\|c\|_{p'}\le1}\left\|\sum_i c_i x_i\right\|
 =\sup_{\|a\|\le1}\sup_{\|c\|_{p'}\le1}
                   \left|\sum_i c_i a(x_i)\right|.
$$
交换两个上确界不改变对全部 $(a,c)$ 的上确界。固定 $a$，写 $z_i=a(x_i)$。Hölder 给内层上界 $\|z\|_p$。对 $p>1$ 且 $z\ne0$，令非零坐标上的 $c_i=\overline{z_i}|z_i|^{p-2}/\|z\|_p^{p-1}$，零坐标取零，则 $\|c\|_{p'}=1$ 且和为 $\|z\|_p$。对 $p=1$，选 $c_i=\overline{z_i}/|z_i|$ 于非零坐标，零坐标仍取零，同样取等号。若固定 $a$ 给出的 $z=0$，内层上确界与 $\|z\|_p$ 都为零。外层上确界正是 (39.1)。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** $x\mapsto x_j e_j$ 是由一个范数为一的坐标泛函及一个单位向量确定的秩一算子，故其 $\pi_p$ 为一。由三角不等式，$M>N$ 时 $\pi_p(S_M-S_N)\le\sum_{j=N+1}^M 2^{-j}\le2^{-N}$。所以 $(S_N)$ 在 $\pi_p$ 下收敛，且极限 $S$ 满足 $\pi_p(S-S_N)\le2^{-N}$。由于 $\|\cdot\|\le\pi_p(\cdot)$，该极限必与算子范数极限一致。逐坐标计算得 $Sx=(2^{-j}x_j)_j$；这个坐标式本身给出有界线性算子，并且其截断误差的算子范数至多 $2^{-N-1}$，故的确是所求极限。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 正交分解 $x=Px+(I-P)x$ 给 $\|Px\|\le\|x\|$，在非零像中的单位向量取等，所以 $\|P\|=1$。在像中取正交归一基 $f_1,\ldots,f_r$。对任意有限输入列 $(x_i)$，有 $\sum_i\|Px_i\|^2=\sum_{k=1}^r\sum_i|\langle x_i,f_k\rangle|^2\le r\,w_2((x_i))^2$，因为每个 $f_k$ 定义一个单位泛函。反之以 $(f_1,\ldots,f_r)$ 为输入列，弱二范数为一（Bessel 不等式并取其中一个单位探针），输出平方和为 $r$，故 $\pi_2(P)=\sqrt r$。这个证明也适用于不可分的 $H$。如像为无限维，可直接取其中任意长的正交单位向量列；其弱二范数为一，输出平方和根为 $\sqrt m$，因而不存在有限常数。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 列向量平方范数分别是 $5$ 和 $4$，故 $\pi_2(T)=\sqrt{5+4}=3$，取输入列为相应的标准基向量列 $(e_1,e_2)$ 即达到该求和范数。矩阵实对称，其特征多项式为 $\lambda^2-\lambda-4$，两根是 $(1\pm\sqrt{17})/2$；欧氏算子范数为特征值的绝对值最大者，故 $\|T\|=(1+\sqrt{17})/2<3$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 令 $P_N$ 截取前 $N$ 个坐标。对单位向量 $x$，
$$
 \|D(I-P_N)x\|^2\le (N+1)^{-2\alpha}\|x\|^2.
$$
因此相应有限秩截断依算子范数收敛至 $D$，故 $D$ 紧。由 (39.5)，$\pi_2(D)^2=\sum_{j=1}^\infty j^{-2\alpha}$，该级数当且仅当 $2\alpha>1$ 时收敛。该范围内对截断误差再用同一公式，并利用被积函数递减，得到
$$
 \pi_2(D-DP_N)
 =\left(\sum_{j>N}j^{-2\alpha}\right)^{1/2}
 \le\frac{N^{1/2-\alpha}}{\sqrt{\,2\alpha-1\,}}
 \qquad(N\ge1).
$$

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** 当 $a_0\ne0$，令 $\mu=\delta_{a_0/\|a_0\|}$，那么 $\bigl(\int|a(x)|^p\,d\mu(a)\bigr)^{1/p}=|a_0(x)|/\|a_0\|$。取 $C=\|a_0\|\|y\|$，(40.1) 对任意 $x$ 均成立等号。由单个输入向量的估计可知最优常数不小于 $\|T\|=\|a_0\|\|y\|$。若 $a_0=0$ 或 $y=0$，$T=0$，取零泛函处的点质量及 $C=0$ 即可。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** 记 $a_j(x)=x_j$、$\mu=n^{-1}\sum_j\delta_{a_j}$。$p=2$ 时右边的积分平方根恰为 $\|x\|_2/\sqrt n$，故 $\sqrt n$ 是最优支配常数。对 $p=4$，概率测度上的 $L^4$ 范数不小于 $L^2$ 范数，所以仍可取 $\sqrt n$。另一方面，取所有坐标相等且非零的 $x$，在该测度下函数 $|a(x)|$ 是常数，两个积分范数相等，故对于这一固定测度无法进一步减小支配常数。这一测试不排除存在其他概率测度为 $p=4$ 给出更好的常数。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 由一致有界原理，$M=\sup_m\|x_m-x\|<\infty$。弱收敛使每个 $a\in K$ 的 $a(x_m-x)$ 趋于零，且其 $p$ 次绝对值不超过 $M^p$。概率测度有限，支配收敛给 $\int_K|a(x_m-x)|^p\,d\mu(a)\to0$。由 (40.1) 得 $\|T x_m-Tx\|\to0$。若输入是任意 Hilbert 空间，任给一个有界序列，先考虑该序列闭线性张成的可分子空间。对该子空间的正交基逐坐标选取收敛子列并取对角子列，坐标极限的平方和由原有界性控制，因而确定一个 Hilbert 向量。对具有有限基展开的测试向量，内积收敛，逼近任意测试向量时由序列的统一界控制尾项，故子列弱收敛；由正交分解可知同样在全空间中弱收敛。该子列在 $T$ 下的像依范数收敛，故 $T$ 紧。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** 写 $S=\sum_j |d_j|^2>0$，取 $\mu=S^{-1}\sum_j |d_j|^2\delta_{a_j}$，其中 $a_j(x)=x_j$。于是
$$
 \int|a(x)|^2\,d\mu(a)=S^{-1}\sum_j|d_j x_j|^2
                    = S^{-1}\|Dx\|^2.
$$
取 $C=\sqrt S$ 达到 (39.5) 的最优值。$L^2(\mu)$ 是对指标 $J_0=\{j:d_j\ne0\}$ 按质量 $|d_j|^2/S$ 赋权的 $\ell^2$。每个在 $J_0$ 上有限支撑的序列均为 $\ell^2$ 中相应有限支撑序列在 $J$ 下的像，并且这些序列在该加权空间中稠密，故 $Z=L^2(\mu)$。该满稠密性为本例的特有性质，不能一般推广。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** 取全部 $2^n$ 个符号向量 $\varepsilon$ 作为输入列，每个 $\|\varepsilon\|_1=n$，故输出范数之和为 $2^n n$。任意对偶探针 $a=(a_j)$ 若 $\|a\|_\infty\le1$，则
$$
 \sum_\varepsilon\left|\sum_j\varepsilon_j a_j\right|
 \le 2^n\left(\mathbb E_\varepsilon
                       \left|\sum_j\varepsilon_j a_j\right|^2\right)^{1/2}
 = 2^n\left(\sum_j|a_j|^2\right)^{1/2}
 \le 2^n\sqrt n.
$$
故输出和与弱一范数的比至少为 $\sqrt n$。反过来，将均匀符号向量视为单位对偶泛函，并记其均匀分布为 $\mu$。给定实 $x$，第三十五章的不等式及 Cauchy–Schwarz 给
$$
 \int |a(x)|\,d\mu(a)\ \ge\ \frac{\|x\|_2}{\sqrt3}
                            \ \ge\ \frac{\|x\|_1}{\sqrt{3n}} .
$$
这是 $p=1$ 的支配式，故 $\pi_1(I)\le\sqrt{3n}$。

为得到精确值，令 $F(x)=\mathbb E_\varepsilon|\sum_j\varepsilon_j x_j|$，并记 $m_n=F(1,\dots,1)$。$F$ 对逐坐标变号和坐标置换不变，且为凸函数。对 $|x|$ 的全部坐标置换取平均向量 $(\|x\|_1/n,\dots,\|x\|_1/n)$ 应用 Jensen 不等式，得 $F(x)\ge m_n\|x\|_1/n$。因此同一均匀符号测度提供支配常数 $n/m_n$。对前面全体符号向量的测试，$F(a)$ 在对偶立方体的最大值可在某一顶点取得（每个点均为顶点的凸组合），而每个顶点的值都为 $m_n$。于是该测试的弱一范数恰为 $2^n m_n$，给出相同的下界，故 $\pi_1(I)=n/m_n$。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** 取全为正的符号，得到原级数收敛。对任何子集 $G\subset\mathbb N$，令 $\epsilon_j=1$ 于 $G$、$-1$ 于其余下标，则 $\mathbf 1_G(j)x_j=(x_j+\epsilon_j x_j)/2$，故在原下标次序下，每个子集的子级数都收敛。若尾条件 (41.1) 失败，可递归找有限块 $F_k$，使下一块的最小下标大于上一块的最大下标，且各块向量和范数至少为固定的 $\delta>0$。取 $G=\bigcup_k F_k$，则这条子级数相应的部分和差恰为各块的向量和，其范数具有共同正下界，与 Cauchy 性矛盾。所以 (41.1) 成立。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 对任一探针 $a=(a_j)\in\ell^1$，$\sum_j|a_jd_j|\le\|d\|_\infty\|a\|_1$，故一定弱无条件 Cauchy。综合算子是对角乘子 $Sc=(d_jc_j)_j$，其尾范数为 $\sup_{j>N}|d_j|$：这是逐坐标的上界，用单坐标系数可逼近。由本章定理 41.2，它无条件收敛恰在 $d_j\to0$。而 $\|x_j\|_\infty=|d_j|$，故绝对收敛须且只须 $d\in\ell^1$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 无条件收敛保证所有有限支撑、系数模不超过一的线性组合具有统一范数界 $M$。对前 $n$ 项取独立对称随机符号，由内积与符号正交性，
$$
 \sum_{j=1}^n\|x_j\|^2
   =\mathbb E_\epsilon\left\|\sum_{j=1}^n\epsilon_j x_j\right\|^2
   \le M^2.
$$
令 $n$ 增大得平方和有限。反过来取一个固定单位向量 $v$ 并令 $x_j=v/j$。虽有 $\sum j^{-2}<\infty$，其部分和为 $\bigl(\sum_{j\le n}j^{-1}\bigr)v$，在范数中发散，故不可能无条件收敛。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 取 $X$ 的一组基 $v_1,\dots,v_d$ 及连续对偶坐标 $a_1,\dots,a_d$，$x_j=\sum_{i=1}^d a_i(x_j)v_i$。故
$$
 \sum_j \|x_j\|
  \le\sum_{i=1}^d\|v_i\|\sum_j|a_i(x_j)|
  <\infty .
$$
只有有限个坐标，因此各坐标的绝对收敛保证右端有限。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 在有限支撑系数上，$\|Sc\|_2^2=\sum_j |a_j|^2|c_j|^2$。若 $a\in\ell^2$，此式给 $\|S\|\le\|a\|_2$，而取支撑逐渐增大的有限首段，且支撑上系数均为一，可逼近相反的下界。若 $a\notin\ell^2$，后者还直接证明该映射在有限支撑序列上无界。因此弱无条件 Cauchy 恰等价于 $a\in\ell^2$。同样取支撑于尾部有限初段的单位系数序列，得 $\|S(I-P_N)\|=(\sum_{j>N}|a_j|^2)^{1/2}$；当存在 $S$ 时，这个量必趋于零。所以该族向量级数的弱无条件 Cauchy 与无条件收敛在本例中等价；绝对收敛则恰等价于 $a\in\ell^1$。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1** 对标准基列，$w_1((e_j))=\sup_{\|a\|_1\le1}\sum_j|a_j|=1$，而 $\sum_j\|I e_j\|_\infty=d$，故 $\pi_1(I)\ge d$。反过来，$x\mapsto x_je_j$ 为秩一算子，其输入坐标泛函和输出向量的范数均为一，所以 $\pi_1(x\mapsto x_j e_j)=1$。将这 $d$ 个秩一算子相加得到 $I$，三角不等式给 $\pi_1(I)\le d$，所以精确值为 $d$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2** 由 $\Gamma(1)=1$、$\Gamma(1/2)=\sqrt\pi$、递推 $\Gamma(s+1)=s\Gamma(s)$，(42.2) 在 $d=1,2,3$ 分别为 $1,\pi/2,2$。比较维数 $d+2$ 与 $d$ 时的表达式，分子乘 $(d+1)/2$，分母乘 $d/2$，故两个常数的比值为 $(d+1)/d$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3** 在第 $k$ 个维数为 $d_k$ 的子空间内选取 John 接触向量列，乘以 $t_k$ 后，每个块的任意子集和的范数至多 $t_k$。整个序列尾部有限子集和的范数受 $\sum_{k\ge K}t_k$ 控制，这个上界趋零，所以级数无条件收敛。每块的绝对长度恰为 $t_k\sqrt{d_k}$，因此绝对和发散恰在 $\sum_k t_k\sqrt{d_k}=+\infty$。例如取 $d_k=k^2$，绝对和为 $\sum_{k\ge1}1/k$，而各块的弱一范数上界之和 $\sum k^{-2}$ 有限。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** 对每个初段，弱 $p$ 范数不超过弱一范数，而后者至多综合算子的 $\|S\|$。应用 (39.2) 并令有限初段逐渐增大，便有
$$
       \left(\sum_j\|Tx_j\|^p\right)^{1/p}\le \pi_p(T)\|S\|.
$$
当 $p>1$，令 $r=(1+1/p)/2$，于是 $1/p<r<1$。在 $c_0$ 上令 $(Tx)_j=d_jx_j$，$d_j=j^{-r}\in\ell^p$。若 $(z_i)$ 为 $c_0$ 中任意有限输入列，
$$
 \sum_i\|Tz_i\|_\infty^p
 \le\sum_j |d_j|^p\sum_i|z_{i,j}|^p
 \le\|d\|_p^p w_p((z_i))^p,
$$
因为每个坐标泛函均有范数一。故 $T$ 为绝对 $p$-求和。现在令 $x_j=j^{-(1-r)}e_j$；由习题 41.2 的对角尾判据，$\sum_j x_j$ 无条件收敛，但 $\|Tx_j\|_\infty=1/j$，所以输出不绝对收敛。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 取 $E$ 中一个无条件收敛而不绝对收敛的级数 $\sum_j x_j$，由定理 42.2 保证存在。$E$ 的范数由 $X$ 继承，故任意重排在 $X$ 中同样收敛。可是 $\sum_j\|Tx_j\|\ge c\sum_j\|x_j\|=+\infty$。这与命题 42.3 的条件 3 矛盾，故 $T$ 非绝对一求和。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1** 取 $E$ 的单位基向量 $e$。在 $E$ 上令 $a(te)=t$，该泛函范数为一。用 Hahn–Banach 延拓为 $X$ 上的 $\varphi$，仍有 $\|\varphi\|=1$。于是 $Px=\varphi(x)e$ 有范数一，并且 $P(te)=te$，故为所求投影。任意非零投影的范数均不小于一，故最优。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2** 任意从 $X$ 到 $E$ 的投影限制到 $Y$ 仍是投影，且范数不增；取下确界即得第一个不等式。若给定 $Q:X\to Y$，取范数任意逼近 $\lambda(E,Y)$ 的 $P:Y\to E$。$PQ$ 在 $E$ 上就是恒等，因为 $Q$ 固定 $Y$，$P$ 固定 $E$。所以 $\lambda(E,X)\le\|PQ\|\le c\|P\|$。令 $\|P\|$ 逼近相对下确界，得到第二个不等式。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3** 记 $J$ 为等距嵌入。定义于 $E=J(\ell_d^\infty)$ 上的坐标泛函 $a_j(Jx)=x_j$ 范数一，用 Hahn–Banach 延拓成 $\varphi_j$ 后取 $Px=J((\varphi_j(x))_{j=1}^d)$。它在 $E$ 上保持各坐标不变，并且 $\|Px\|=\max_j|\varphi_j(x)|\le\|x\|$，故范数一。若 $E=J(\ell_d^2)$，各坐标泛函仍分别满足相同的上界，但合成后的范数为 $\bigl(\sum_j|\varphi_j(x)|^2\bigr)^{1/2}$；若只知道各项不超过 $\|x\|$，则只能得 $\sqrt d\,\|x\|$ 上界，不能推出不扩张。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4** 对两个最小范数投影 $P_i:X_i\to E_i$ 取直积，得到投影 $(x_1,x_2)\mapsto(P_1x_1,P_2x_2)$，在最大范数下其范数是两个投影范数的最大值，由此得上界。反之，任取直积上的投影 $P$，先将 $x_1$ 等距嵌入为 $(x_1,0)$，再作用 $P$ 并取第一坐标。所得是由 $X_1$ 到 $E_1$ 的投影，因为 $(e_1,0)$ 是目标子空间中的向量，故其范数不超过 $\|P\|$。对第二坐标同理。对 $P$ 取下确界即得下界。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5** 单位球紧，行列式连续，故绝对值在所考虑的乘积集上取得最大值；由于可将一组基向量逐个缩放至单位球内，最大值为正。记使行列式绝对值最大的有序组为 $(e_1,\dots,e_d)$。若某个 $\|e_j\|<1$，可将该列除以它的范数，放大行列式，矛盾。若对偶坐标 $a_j$ 的范数大于一，可在单位球中取 $x$ 使 $|a_j(x)|>1$；以 $x$ 替换第 $j$ 列，按该列用原基展开，行列式只保留 $a_j(x)$ 那一项，亦矛盾。又因 $a_j(e_j)=1$，其范数恰为一。将这些 $a_j$ 分别作保范延拓，记为 $\varphi_j$，再取 $Px=\sum_j\varphi_j(x)e_j$，由三角不等式得 $\|P\|\le d$。Kadets–Snobar 利用接触点分解与 Cauchy–Schwarz 不等式，将该线性上界改进为 $\sqrt d$。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1** 将各维数代入 (44.3)，由 $\Gamma(1/2)=\sqrt\pi$、$\Gamma(1)=1$ 与 $\Gamma(t+1)=t\Gamma(t)$ 得 $d=1,2,3$ 时分别为 $1,4/\pi,3/2$。为研究大维数渐近令 $t=d/2$；由 Stirling 公式的商渐近式得 $\Gamma(t)/\Gamma(t+1/2)\sim t^{-1/2}$，所以 $d a_d\sim d/(\sqrt\pi\sqrt{d/2})=\sqrt{2d/\pi}$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2** 对给定投影 $P$，对所有坐标置换下的等距共轭取平均；仍得到投影到 $E$，且范数不超过 $\|P\|$。平均算子与所有坐标置换交换，所以矩阵对角项都是同一个 $a$，非对角项都是同一个 $b$。它在零和向量上等于恒等，故 $a-b=1$；其像属于 $E$，故每列和 $a+(d-1)b=0$。解得平均矩阵为 $I-\mathbf 1\mathbf 1^\top/d$。它按行的绝对值和都是 $(d-1)/d+(d-1)/d=2-2/d$，而 $\ell^\infty$ 上矩阵范数恰是这个最大的行绝对值和（测试相应一行的符号可达）。因此任何原投影的范数不低于该数，此平均投影本身达到该下界。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3** 二面体群对六个坐标作置换，在 $\ell^\infty_6$ 上等距，并保持 $F$。对任意投影在该群下的等距共轭取平均，得到范数不增的等变投影。将平均算子表示为 $JT$，其中 $J$ 是到 $F$ 的线性同构、$TJ=I$；这个 $T$ 对输入坐标置换和输出平面正交作用等变。若某个反射固定方向 $u_i$，也固定第 $i$ 个坐标向量 $e_i$，故 $Te_i$ 在反射的不动直线 $\mathbb R u_i$ 上。旋转子群传递地作用于六个方向，所以 $Te_i=c u_i$ 的系数 $c$ 与 $i$ 无关。由 $\sum_i u_i u_i^\top=3I_2$，$TJ=I$ 推出 $c=1/3$。

因此唯一的等变投影具有矩阵表示矩阵 $Q_{ji}=(u_j\cdot u_i)/3$。每行绝对值和为 $(1+1/2+1/2+1+1/2+1/2)/3=4/3$，故平均投影范数为 $4/3$，该算子为 $F$ 上的投影。整个计算均在 $\ell^\infty_6$ 的继承范数下进行，无需假设 $J$ 为欧氏等距嵌入。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4** 任取等距嵌入所得的子空间 $F\subset X$。设 $B=B_{E^*}$、$J:E\to\ell^\infty(B)$ 为典范嵌入。对每个 $a\in B$，将 $a\circ A^{-1}$ 从 $F$ 延拓到 $X$，范数保留且不超过 $\|A^{-1}\|$。这些泛函组成 $L:X\to\ell^\infty(B)$，$\|L\|\le\|A^{-1}\|$，$L|_F=JA^{-1}$。由 43.1 和 43.2，存在由 $\ell^\infty(B)$ 到 $J(E)$ 的最小范数投影 $Q$，$\|Q\|=\lambda(E)$。于是 $A J^{-1}QL$ 是 $X$ 到 $F$ 的投影，范数至多 $\|A\|\|A^{-1}\|\lambda(E)$。对 $F$ 的所有等距嵌入取上确界即得。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5** 若 $\|g\|_\infty=1$ 且 $\|T_0g\|=d a_d>0$，以 $v=T_0g/\|T_0g\|$ 取内积，得
$$
  \int_S \bigl(|v\cdot u|-g(u)(v\cdot u)\bigr)\,d\sigma(u)=0.
$$
积分中的函数连续且非负，且 $\sigma$ 在每个非空球面开集上都为正，所以被积函数处处为零。于是 $g$ 在开正半球等于一，在开负半球恒为负一。$d\ge2$ 时赤道非空，每个赤道点都可从这两侧逼近，连续性矛盾。$d=1$ 时球面只有离散的两点，令 $g(1)=1,g(-1)=-1$ 连续，并且直接算得 $T_0g=1$，故算子范数可达。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1** 各泛函取值 $f(y_i)$ 落在 $[-M,M]$。将每个坐标轴分成宽度不超过 $\eta$ 的小区间，至多 $1+\lceil2M/\eta\rceil$ 个。仅保留与取值集相交的坐标区域，在每个区域中选取一个相应的 $f$ 作为代表。于是网点数至多 $(1+\lceil2M/\eta\rceil)^m$；同一区域对应的两个泛函的取值之最大差不超过 $\eta$，故由 (45.1) 得到半径 $2\varepsilon+\eta$ 的网。复数情形对各坐标的实部和虚部分别作分割，每轴宽度不超过 $\eta/\sqrt2$，可用 $(1+\lceil2\sqrt2 M/\eta\rceil)^{2m}$ 个网点。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2** 用线性泛函配对 $f(x)=\sum_j f_j x_j$，$c_0^*=\ell^1$，所以 $(T^*f)_j=a_j f_j$。对 $T$ 和 $T^*$，截断至前 $N$ 项，算子范数误差恰为 $\sup_{j>N}|a_j|$，上界由对应空间的范数定义、下界由单位坐标向量得到。若 $a_j\to0$，两个算子均为有限秩算子的算子范数极限，因而紧。若某个子列 $|a_{j_k}|\ge c>0$，对应输出 $a_{j_k}e_{j_k}$ 在 $c_0$ 的两两距离至少为 $c$、在 $\ell^1$ 至少为 $2c$，因此两者均非紧算子。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3** 给定范数紧的函数族 $\mathcal F$ 和误差 $\varepsilon>0$。先取 $\varepsilon/8$ 有限网，由各网点函数的一致连续性，存在统一的 $\delta>0$，当 $d(x,x\prime)<\delta$ 时，各网点函数的取值之差小于 $\varepsilon/4$。由三角不等式，整个函数族中的每个函数在相应点对上的取值之差小于 $\varepsilon/2$。取覆盖 $K$ 的有限个半径 $\delta/2$ 的球，中心为 $x_i$，设 $w_i(x)=(\delta-d(x,x_i))_+$。至少一个 $w_i(x)>0$，故
$$
           P f(x)=\sum_i \frac{w_i(x)}{\sum_jw_j(x)}f(x_i)
$$
有定义且连续。值域包含于有限个连续权函数的线性张成空间；由非负权重之和为一可得 $\|P\|\le1$。任意取得正权的中心与 $x$ 的距离均小于 $\delta$，所以对每个 $f\in\mathcal F$ 有 $\|Pf-f\|_\infty\le\varepsilon/2<\varepsilon$，证明所求性质。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4** $T^*(B_{Y^*})$ 有范数紧闭包。对它取有限网，用 $\|P_j-I\|\le C+1$ 估计网点邻域内的误差，再用逐点收敛估计有限网点上的误差，得到 $\|P_jT^*-T^*\|\to0$。按定理 45.3，利用复合中的 $T^{**}$ 将坐标泛函表示为 $Y$ 中向量的求值，构造 $S_j$ 使 $S_j^*=P_jT^*$。则
$$
    \|S_j\|=\|P_jT^*\|\le C\|T\|,\qquad
    \|S_j-T\|=\|P_jT^*-T^*\|\longrightarrow0 .
$$
此处只需证明 $P_j$ 与 $T^*$ 的复合存在原空间上的前伴随，并不要求前者本身为伴随算子。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5** $J_{c_0}$ 是趋于零的数列空间到有界数列空间的包含映射。恒等算子的二次伴随是 $\ell^\infty$ 的恒等，因此将全一数列映为自身，而它不在 $J_{c_0}(c_0)$。此时 $J_{c_0}(\overline{I(B_{c_0})})$ 为 $c_0$ 单位球的自然像，严格包含于 $\ell^\infty$ 单位球。对 $a_j\to0$ 的对角乘子，二次伴随仍按 $(D^{**}z)_j=a_j z_j$ 作乘法；每个有界 $z$ 都被送进 $c_0$。若 $\|z\|_\infty\le1$，截断 $z$ 至有限支撑后再作用 $D$，误差不超过 $\sup_{j>N}|a_j|$，趋于零；反向包含由命题 45.2 得到。双对偶像的包含关系取决于算子，而非自然嵌入的改变。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1** $A(B_X)$ 包含于 $Z$ 的一个有界闭球中，而 $Z$ 反射保证该球弱紧。$B$ 是弱到弱的连续映射：对每个 $y^*\in Y^*$，相应的复合泛函为 $B^*y^*$ 在 $Z$ 上的求值。故 $BA(B_X)$ 包含在弱紧集内，$T$ 弱紧，进而 $T^*$ 弱紧。无限维 Hilbert 空间上取 $A=B=I$，满足全部分解条件，但恒等算子非紧，故分解本身不足以保证范数紧。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2** 自然配对下，$I^*:\ell^1\to\ell^\infty$ 仍为自然包含映射。对 $\Lambda=x^{**}\in(\ell^\infty)^*$，取任意有限指标集 $F$，并选取单位模标量 $\alpha_j$，使 $\alpha_j\Lambda(e_j)=|\Lambda(e_j)|$。由于 $\|\sum_{j\in F}\alpha_j e_j\|_\infty\le1$，
$$
                \sum_{j\in F}|\Lambda(e_j)|\le\|\Lambda\|.
$$
因此 $b=(\Lambda(e_j))_j\in\ell^1\subset c_0$。对 $a\in\ell^1$，取其有限支撑截断并利用范数收敛，$(I^{**}\Lambda)(a)=\Lambda(I^*a)=\sum_j a_j b_j$。所以 $I^{**}\Lambda=J_{c_0}b$，用 (46.2) 即证弱紧。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3** $D^{**}$ 在 $\ell^\infty$ 上仍按 $a_j$ 逐坐标乘。若 $a_j\to0$，全部有界输入均映入 $c_0$，故弱紧；反之，若系数列不趋于零，取全一数列，输出就是 $(a_j)$，不在 $c_0$，故不弱紧。由第 45 章的尾部截断估计及标准基反例，范数紧性也是同一条件。对于此类对角算子，弱紧性与紧性等价，但此等价关系不能推广至一般 Banach 空间上的有界线性算子。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4** 每个 $P_n$ 有限秩，因而紧且弱紧。对固定 $x\in c_0$，$\|x-P_nx\|_\infty=\sup_{j>n}|x_j|\to0$，因此有强算子收敛。但 $I^{**}=I_{\ell^\infty}$，其值域不包含于 $J_{c_0}(c_0)$，故 $I$ 不弱紧。对任何 $n$，$\|I-P_n\|\le1$，而在 $e_{n+1}$ 上达到一，故算子范数差恒为一。这不是范数收敛，因而并不冲突。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5** 任取有界输入列，缩放后使它位于单位球。其输出位于一个弱紧闭包，这里可用 Eberlein–Šmulian 定理的外部输入方向：Banach 空间中的弱紧集内任意序列都有弱收敛于该集一点的子列（参见 [Eberlein, Weak Compactness in Banach Spaces I, PNAS 33 (1947), 51–53](https://doi.org/10.1073/pnas.33.3.51)；此处不重证一般定理）。因此能从中抽取弱收敛子列。对本题还可直接得到这一步：$\ell^1$ 的坐标泛函分点，把弱紧的输出闭包连续单射地映入可度量 Hausdorff 乘积 $\mathbb F^{\mathbb N}$，所以该闭包在弱拓扑下与紧度量的像同胚，自然具有序列紧性。$\ell^1$ 的 Schur 性（第十二章的例子）把这条子列的弱收敛提升为范数收敛，因此满足紧算子的序列判据。$\ell^2$ 仍可使用 Eberlein–Šmulian，却没有 Schur 性：$e_j\rightharpoonup0$ 而范数等于一；$\ell^2$ 恒等算子也正是反例。

</div>

## 第四十七章

[返回本章](47_chernoff_core_and_contraction_product_limits.md)

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1** $V^nx=(-1)^n$ 而 $e^{n(V-I)}x=e^{-2n}$，所以差为偶数步的 $1-e^{-2n}$ 或奇数步的 $1+e^{-2n}$，都趋于一。右边是 $2\sqrt n$，并不趋零。乘积公式的证明利用单步算子随步长变化，且在核心上 $\|(F(t/n)-I)y\|=O(t/n)$，故不能以一个与 $n$ 无关的固定算子差替代此估计。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2** 记 $q=at$。在 $y$ 上的误差是 $\bigl((1+q/m)^{-m}-e^{-q}\bigr)\|y\|$，差的非负性由 $\log(1+q/m)\le q/m$ 确定。展开 $-m\log(1+q/m)=-q+q^2/(2m)+O_q(m^{-2})$，故误差为
$$
           e^{-q}\frac{q^2}{2m}\|y\|+O_q(m^{-2})\|y\|.
$$
引理的一般误差上界是 $q\|y\|/\sqrt m$，只利用随机时间的绝对偏差；本例由一阶中心矩为零进一步得到更高的收敛阶。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3** 生成元是 $Gf=-s f$，定义域为 $sf\in L^p$ 的函数：正向结论由差商的模以 $s|f(s)|$ 为上界及支配收敛定理得出，反向结论利用强收敛差商中存在几乎处处收敛的子列，极限必为 $-sf$。定义域上的截断 $f\,1_{\{s\le M\}}$ 同时逼近 $f$ 与 $Gf$，所以支撑包含于有限区间的函数组成核心。对这些向量，$(F(h)-I)f/h=-sf/(1+hs)\to-sf$，且 $F(h)$ 是收缩。也可以直接证明：
$$
            (F(t/n)^nf)(s)=(1+ts/n)^{-n}f(s)\longrightarrow e^{-ts}f(s).
$$
对固定 $s$，标量极限对 $0\le t\le T$ 一致；关于 $t$ 的误差上确界仍以 $2|f(s)|$ 为上界，所以支配收敛也给出关于时间的一致强收敛。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4** 直接代入得 $R_hL_hf=1_{\{x\ge h\}}f$，但 $L_hR_hf=f$。前一乘积为乘子投影，所以 $(R_hL_h)^n=R_hL_h$；当 $h=t/n$ 时，其与恒等算子在 $f$ 上的差范数为 $(\int_0^{t/n}|f|^2)^{1/2}\to0$。可在整个紧时间区间上将积分上限换成 $T/n$。然而对每个 $h>0$，有单位范数向量支撑于 $(0,h)$，该向量属于乘子投影的核，所以范数差恰为一。另一种因子次序对应的乘积恒为恒等算子。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5** 对具有紧支撑的光滑函数 $f$，充分小的平移不涉及端点条件，两个差商均趋于 $-f'$；这样的 $f$ 在 $L^2$ 中稠密。但周期右移半群在时刻一为恒等算子，补零右移半群则在时刻一为零算子。若取 $F(h)$ 为补零右移而 $G$ 为周期右移生成元，尽管两个生成元在上述稠密子集上一致，时刻一的乘积极限仍不同。它不是周期生成元的核心：常数一在周期定义域且生成元值为零，如果由紧支光滑 $f_j$ 图范数逼近常数，就有 $\|f_j'\|_2\to0$；另一方面从左端积分并应用 Cauchy–Schwarz 得 $\|f_j\|_2\le\|f_j'\|_2$，与 $f_j\to1$ 矛盾。

</div>

## 第四十八章

[返回本章](48_lie_strang_commutators_and_unbounded_frequency.md)

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1** 若 $K=0$，定理的两种误差上界均为零，故一步和全程都精确。引入标量衰减后，各步分别乘以相应的指数标量；因标量交换，在总时间 $t$ 时，Lie、Strang 近似及精确半群均乘以 $e^{-(\alpha+\beta)t}$。因此真实误差也乘同一个因子。交换子及双交换子没有改变，定理中不计衰减的上界仍成立，而上述误差关系给出乘以相同因子的改进上界。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2** 令 $J_vx=v\times x$。向量三重积公式得 $[J_v,J_w]=J_{v\times w}$。于是
$$
              K_0=J_{e_3},\qquad [A_0,K_0]=-B_0,\qquad [B_0,K_0]=A_0.
$$
每一个范数为一：旋转轴包含于算子的核，算子在垂直平面上的限制为旋转四分之一周的等距映射。故 Lie 第一块全程界是 $t^2/(2n)$，Strang 第一块全程界是 $t^3/(8n^2)$。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3** 记 $K=[A,B]$。展开首个余项中的 $K e^{sA}-e^{sA}K=-s[A,K]+O(s^2)$，进而将其余指数算子展开为 $I+O(t)$，积分主项为 $-t^2[A,K]/8$。第二个余项中 $e^{(t-r)B}K-Ke^{(t-r)B}=(t-r)[B,K]+O((t-r)^2)$；考虑外部系数 $-1/2$，故又有 $-t^2[B,K]/4$。因此
$$
 D_J(t)=-t^2\left(\frac{[A,K]}8+\frac{[B,K]}4\right)+O(t^3).
$$
在 Duhamel 积分公式中 $e^{(h-t)(A+B)}=I+O(h)$，故
$$
         J(h)-e^{h(A+B)}=-\frac{h^3}{24}\bigl([A,K]+2[B,K]\bigr)+O(h^4).
$$
上述符号及系数对应于 $A$ 的两个半步位于乘积两端的约定。当交换 $A,B$ 时，相应交换子也必须按新的次序计算。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4** 第 $k$ 块的两个双交换子范数都是 $k^3$，所以在 $0\le t\le T$ 时其误差算子范数不超过 $T^3 k^3/(8n^2)$。若向量的支撑满足 $k\le K$，平方求和后得到
$$
           \|\text{误差作用于 }x\|\le \frac{T^3K^3}{8n^2}\|x\|.
$$
常数随截断频率的三次方增长，不能对所有 $K$ 使用同一个常数；本章反例中的分量指标 $k=n$ 即随分裂步数增大而增大。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5** 由
$|e^{2\pi i\sqrt2}-1|\le |e^{2\pi i(n+1)\sqrt2}-1|+|e^{2\pi i n\sqrt2}-1|$
知存在 $c>0$，使得无穷多个 $n$ 的旋转误差至少是 $c$。从这些整数中选取严格递增的 $n_j\ge2^{j^2}$。固定单位向量 $v$ 垂直于合成旋转的轴，定义 $x_{n_j}=v/j$，其余块为零，则 $x\in H$。当步数为 $n_j$，该块的分裂演化为恒等，精确演化的该块误差至少 $c/j$，从而整体误差也至少 $c/j$。对任意 $r>0$，$n_j^r c/j\to\infty$，所以误差不满足任何指定的正幂次上界。命题 48.2 仍保证每个这样的固定向量有强收敛。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

对应矩阵是 $\operatorname{diag}(3,-2)$，奇异值为 $3,2$，故 $\varepsilon=3$、$\pi=5$。为证明射影范数下界，取 $b(x,y)=x_1y_1-x_2y_2$。该形式等于将 $y$ 的第二坐标变号后与 $x$ 作内积，因而范数不超过一。对应泛函在该张量上的取值为 $3\cdot1+(-2)\cdot(-1)=5$，与所给分解的范数乘积之和相等。该双线性形式的两项贡献同号，因而不相消。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

两个输出向量的范数均为 $\sqrt5$，由 (49.5) 有 $\pi(u)=2\sqrt5$。$X^*=\ell^\infty_2$；设其坐标为 $(a,b)$，则 $T_u(a,b)=a(1,2)+b(-2,1)$。两个输出正交且等长，范数的平方为 $5(a^2+b^2)$。在 $|a|,|b|\le1$ 上的最大值为 $10$，所以 $\varepsilon(u)=\sqrt{10}$。若误用欧氏圆盘 $a^2+b^2\le1$，会得到 $\sqrt5$，未包含单位球的顶点。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

对任意分解 $u=\sum_j x_j\otimes y_j$，其像写为 $\sum_j Ax_j\otimes By_j$，因而
$$
 \pi((A\otimes B)u)\le
       \|A\|\|B\|\sum_j\|x_j\|\|y_j\|.
$$
对分解取下确界即得射影范数估计。内射情形下，令 $f',g'$ 分别在两输出空间的对偶单位球中变化。其双线性配对等于原张量与 $f'\circ A,g'\circ B$ 的配对，后两泛函的范数各自不超过 $\|A\|,\|B\|$；归一化后得到内射范数的相同上界。若某个算子为零则像直接为零。两个有界映射都由稠密代数张量积唯一连续延拓。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

记子空间的包含映射为 $i:U\to X$、$j:V\to Y$。任一对 $X^*,Y^*$ 的单位泛函限制后仍属于 $U^*,V^*$ 单位球，故 $\varepsilon((i\otimes j)u)\le\varepsilon(u)$。反过来，对任一对 $U^*,V^*$ 的单位泛函分别用 Hahn–Banach 作保范数延拓，得到在原张量上取值相同的一对延拓泛函。由此得反向不等式，所以两个上确界相等，且因此该包含映射保持范数。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

当 $M>N$ 时，$\varepsilon(u_M-u_N)=1/(N+1)$，而 $\pi(u_M-u_N)=\sum_{j=N+1}^M1/j$（有限分解给上界，双线性形式 $(x,y)\mapsto\sum_{j=N+1}^M x_j y_j$ 在整个 $\ell^2\times\ell^2$ 上范数至多一，给出同一下界），所以分别得到 Cauchy 与非 Cauchy 的结论。内射极限对应的算子是对角 $D e_j=j^{-1}e_j$。若存在射影完备化中的 $u$ 也给出 $D$，对两张量因子同时施加前 $N$ 坐标的正交投影 $P_N$。所得是有限维张量，其算子为 $P_N D P_N$，因此由有限张量的单射性就是 $u_N$。两投影的范数为一，由习题 49.3 有 $\pi(u_N)\le\pi(u)$。但 $u_N$ 的射影范数为 $\sum_{j=1}^N1/j$：双线性形式 $b(x,y)=\sum_{j=1}^N x_j y_j$ 的范数至多一，连无限维空间中的其它写法都不能把这条下界压低。这与调和级数发散矛盾。

</div>

[返回第四十九章习题](49_projective_and_injective_banach_tensor_norms.md#习题)

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

射影范数由所给级数估计，其上界为 $\sum_{j=1}^\infty2^{-j}=1$，所以级数在射影完备化中收敛。$\Gamma u$ 是坐标乘子 $x_j\mapsto2^{-j}x_j$，而
$$
 \tau(u)=\sum_{j=1}^\infty2^{-j}e_j^*(e_j)=1 .
$$
因 $\|\tau\|\le1$，由此得 $\pi(u)\ge1$，故 $\pi(u)=1$。对应的算子范数为 $1/2$：即对角系数绝对值的最大值。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

每个有限部分和约束均确定闭集，故 $K$ 闭；尾部平方范数一致地不超过 $4^{-(N+1)}$，因为前 $N$ 项之外的权至少为 $4^{N+1}$。前 $N$ 个坐标处于有限维的有界集，可取任意给定半径的有限网，再由统一尾界推出 $K$ 全有界。$\ell^2$ 完备，故 $K$ 紧。令 $z_j=2^{-j/2}e_j$，有 $z_j\to0$。对 $x\in K$，以 $a_j=2^{j/2}x_j$ 作为系数，由 Cauchy–Schwarz 得
$$
 \sum_j |a_j|=\sum_j (2^j|x_j|)2^{-j/2}
       \le\left(\sum_j4^j|x_j|^2\right)^{1/2}
          \left(\sum_j2^{-j}\right)^{1/2}\le1.
$$
故 $\sum_j a_j z_j$ 的部分和均属于所构造绝对凸包，极限为 $x$。这给出了所求的闭绝对凸包表示。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

利用 $P$ 的表示，$\tau((I\otimes P)u)=\sum_j f_j(Px_j)=\sum_{j,i}f_j(y_i)g_i(x_j)$。关于有限指标 $i$ 和绝对收敛级数指标 $j$ 的求和可交换次序，所以等于 $\sum_i g_i(\sum_j f_j(y_i)x_j)=\sum_i g_i((\Gamma u)y_i)$。进一步，将该张量表示为 $\sum_i(\sum_jg_i(x_j)f_j)\otimes y_i$。若 $\Gamma u=0$，括号内的各泛函对任意 $v$ 的取值为 $g_i((\Gamma u)v)=0$，故括号内均为零泛函。因此新张量为零，而不只是它的迹为零。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

令 $P_N f$ 在每个长 $2^{-N}$ 的二进区间 $I$ 上等于均值 $|I|^{-1}\int_I f$。其像有限维；由凸性，
$$
 \int_I|P_N f|^p\le\int_I|f|^p,\qquad \|P_N\|_{p\to p}\le1 .
$$
连续函数的一致连续性使各区间均值与函数值之差一致地不超过尺度 $2^{-N}$ 下的连续模，故在 $L^p$ 范数下误差趋于零。连续函数在此 $L^p$ 中稠密：先以简单函数近似任意函数，再对其中各可测集用 Lebesgue 正则性夹在闭集与开集之间，使二者的测度差任意小。对非空闭集 $K$ 与开集 $U$，若 $K\subset U\subsetneq[0,1]$，可取连续函数 $x\mapsto d(x,U^c)/(d(x,K)+d(x,U^c))$，它在 $K$ 上为一、在 $U^c$ 上为零且取值于 $[0,1]$；若 $K$ 为空或 $U=[0,1]$ 则分别可取零、一常函数。由此得到指示函数的连续近似。再利用 $\|P_N\|\le1$ 与三角不等式将强收敛推广至任意 $f\in L^p$。

最后，对紧集选半径 $r$ 的有限网。统一选取足够大的 $N$ 控制各网点的误差；任意点与其相应网点之间的误差增量由 $\|P_N-I\|\le2$ 控制在 $2r$。令 $r$ 任意小，得到任何紧集上的一致收敛，这些 $P_N$ 因而给出逼近性质。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

记 $P_N$ 为 $\ell^2$ 上前 $N$ 个坐标的正交投影。它的算子范数为 $1$，迹为 $N$。若线性泛函关于算子范数有界、界为 $C$，在 $P_N$ 上的绝对值至多 $C$，不可能等于所有 $N$。定理 50.3 刻画射影张量上的有界迹，以及有逼近性质时对同一算子的张量迹唯一性。它并不控制迹与算子范数的比值：$P_N$ 对应的射影范数等于 $N$，故这些迹值与射影范数连续性相容。

</div>

[返回第五十章习题](50_approximation_property_and_the_nuclear_tensor_kernel.md#习题)

## 第五十一章

[返回本章](51_trace_class_singular_values_and_trace_duality.md)

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1** 若 $x,y$ 都非零，$R_{x,y}$ 将单位向量 $y/\|y\|$ 映为 $\|y\|x$，并将其正交补映为零，故唯一非零奇异值为 $\|x\|\|y\|$。有任一向量为零时算子为零，因此统一有 $\|R_{x,y}\|_1=\|x\|\|y\|$。用任一正交归一基 $(e_i)$，
$$
 \operatorname{Tr}R_{x,y}
 =\sum_i\langle e_i,y\rangle\langle x,e_i\rangle
 =\langle x,y\rangle .
$$
若二者非零且正交，迹恰为零，但迹范数仍严格为正。迹可以因不同项的不同相位而发生抵消，迹范数则为非负奇异值之和。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2** 奇异值为对角元的绝对值 $s_n=1/n$。有限对角截断的算子范数误差为 $1/(N+1)$，所以 $T$ 紧。平方和 $\sum n^{-2}$ 收敛，所以 $T\in\mathcal S_2$；但是 $\sum n^{-1}$ 发散，所以 $T\notin\mathcal S_1$。原基的对角和 $\sum(-1)^n/n$ 是条件收敛级数，不满足本章的绝对收敛要求。重排原正交基可改变该级数的求和次序。不能用某一个固定排列的数值代替这里定义的、对所有正交基都绝对收敛且不依赖基的迹。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3** $A,B$ 的奇异值均为 $1/n$，故它们属于 $\mathcal S_2$ 且 $\|A\|_2\|B\|_2=\sum n^{-2}$。积 $AB$ 的对角元为 $(-1)^n/n^2$，奇异值为 $1/n^2$，因此
$$
 \|AB\|_1=\sum_{n\ge1}n^{-2}=\|A\|_2\|B\|_2 .
$$
它的迹为 $\sum_{n\ge1}(-1)^n/n^2$，绝对收敛，若记对应绝对和为 $C=\sum_{n\ge1}1/n^2$，则偶项和为 $C/4$、奇项和为 $3C/4$，所以该迹等于 $-C/2$。因此乘积迹范数的上界可达，而迹的绝对值可以严格小于迹范数。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4** 单边移位是等距算子，故 $S^*S=I$。其像为 $e_1^\perp$，所以 $SS^*=I-P_{\mathbb C e_1}$，其中 $P_{\mathbb C e_1}$ 是投影到首个基向量的秩一投影。因此
$$
 S^*S-SS^*=P_{\mathbb C e_1},\qquad
 \operatorname{Tr}(S^*S-SS^*)=1 .
$$
但在无限维空间中，$I$ 和 $I-P_{\mathbb C e_1}$ 都不是紧算子，更不属于迹类，所以两个积的迹均未在本章定义，不能直接使用循环性。$S,S^*$ 自身也不是迹类；循环迹的定理没有适用的假设。一个交换子属于迹类并不自动保证其迹为零。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5** 先对秩一算子使用 $P_N R_{x,y}P_N=R_{P_Nx,P_Ny}$。将二者之差表示为两个秩一算子之和，可估计
$$
 \|R_{x,y}-P_N R_{x,y}P_N\|_1
 \le\|x-P_Nx\|\,\|y\|+\|P_Nx\|\,\|y-P_Ny\|\ \longrightarrow 0
$$
（完整基上的投影强收敛于恒等）。对有限秩算子求有限和，同样收敛。任取迹类 $T$，给定 $\varepsilon>0$，选择有限秩 $F$ 使 $\|T-F\|_1<\varepsilon$。由投影范数不超过一与理想估计，
$$
 \|T-P_NTP_N\|_1
 \le 2\varepsilon+\|F-P_NFP_N\|_1 .
$$
先令 $N\to\infty$ 再令 $\varepsilon\downarrow0$，得所求收敛。迹的绝对值由迹范数控制，因此 $|\operatorname{Tr}(P_NTP_N)-\operatorname{Tr}(T)|\to0$。因此结论对任意完整正交归一基成立，而不限于奇异向量基。

</div>

## 第五十二章

[返回本章](52_fredholm_determinants_and_exterior_power_series.md)

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1** 由秩至多一知所有二阶及更高的外幂都为零，故
$$
 D(zT)=1+z\operatorname{Tr}T=1+z\langle x,y\rangle .
$$
根据非零判据，若 $\langle x,y\rangle\ne0$，唯一的不可逆参数为 $z=-1/\langle x,y\rangle$。若内积为零，则行列式恒为一，对应的恒等扰动对所有参数均可逆。事实上此时 $T^2=\langle x,y\rangle T=0$，直接相乘可得 $(I+zT)^{-1}=I-zT$；因此非零秩一扰动也可能对所有参数均可逆。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2** 在 $P$ 的像空间上，$I+zP$ 是 $(1+z)I$；在核上是恒等。故 $d(z)=(1+z)^r$。对 $z\ne-1$，$(I+zP)^{-1}P=(1+z)^{-1}P$，且 $\operatorname{Tr}P=r$。代入公式，得到
$$
 d(z)\operatorname{Tr}((I+zP)^{-1}P)
   =(1+z)^r\frac{r}{1+z}=r(1+z)^{r-1}=d'(z).
$$
若 $r=0$，行列式恒为一、导数为零；若 $r>0$，$z=-1$ 正是不可逆参数，原导数公式中出现的逆算子在此点不存在。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3** 迹范数为 $\|T\|_1=\sum_{j\ge1}2^{-j}=1$。截断 $T_N$ 到前 $N$ 项并用有限维行列式，得到 $D(zT_N)=\prod_{j=1}^N(1+z2^{-j})$。对 $|z|\le R$，尾部满足 $\sum |z|2^{-j}<\infty$ 且充分靠后的因子可取在一附近定义的解析对数，其对数尾部绝对一致收敛；所以乘积在紧集上一致收敛。由行列式关于迹范数的连续性，极限为 $D(zT)$。零点在 $-2^j$（$j\ge1$），每个零点恰有一个因子为零，其余因子的乘积在附近仍全纯且非零（因为充分靠后的对数级数绝对一致收敛，前面的有限个因子也非零）。其他点所有因子非零，故乘积非零。因此这些零点都是简单零点。最后 $d'(0)=\operatorname{Tr}T=\sum_j 2^{-j}=1$。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4** 对角截断误差是尾部对角元 $1/j$，故 $\|T-T_N\|=1/(N+1)\to0$，$\|T-T_N\|_2^2=\sum_{j>N}j^{-2}\to0$。然而
$$
 D(T_N)=\prod_{j=1}^N(1+1/j)=\prod_{j=1}^N\frac{j+1}{j}=N+1 .
$$
该行列式数列发散至无穷，而截断算子按两种较弱范数均收敛于 $T$，故普通 Fredholm 行列式不能按这两种范数连续延拓至该算子。这并不排除在 Hilbert–Schmidt 类中采用另一正规化定义，但与有限维普通行列式相容的连续延拓在 $T$ 处不存在。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5** 先在共同有限维空间内计算
$$
 \begin{pmatrix}I&A\\-B&I\end{pmatrix}.
$$
左乘 $\begin{pmatrix}I&0\\B&I\end{pmatrix}$，得到块上三角矩阵，其对角块为 $I,I+BA$；另一种左乘 $\begin{pmatrix}I&-A\\0&I\end{pmatrix}$，得到块下三角矩阵，其对角块为 $I+AB,I$。两个左乘矩阵的行列式均为一，因此 $\det(I+AB)=\det(I+BA)$。

对一般 $A,B\in\mathcal S_2$，取有限秩奇异值截断 $A_n,B_n$，在 $\mathcal S_2$ 范数下分别收敛。每对 $A_n,B_n$ 可选择共同有限维子空间包含其正奇异值对应的左右奇异向量，故上述有限维结论成立。从上一章的Hilbert–Schmidt 乘积估计，
$$
 \|A_n B_n-AB\|_1
 \le \|A_n-A\|_2\|B_n\|_2+\|A\|_2\|B_n-B\|_2\ \longrightarrow0 .
$$
同理可得 $B_n A_n\to BA$ 在迹范数下收敛。由行列式的连续性，得到所求 $D(AB)=D(BA)$。尽管一般 Hilbert–Schmidt 算子不具有普通 Fredholm 行列式，但两个乘积均为迹类，故上式两端有定义。

</div>

## 第五十三章

[返回本章](53_schatten_norms_von_neumann_and_holder.md)

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1** 对非负奇异值列 $s_j$，总有 $s_j\le \|T\|_p$。若 $\|T\|_p=0$ 则 $T=0$，结论平凡；否则
$$
 \sum_j s_j^q\le \|T\|_p^{q-p}\sum_j s_j^p
            =\|T\|_p^q .
$$
从而 $\|T\|_q\le\|T\|_p$。在 $\ell^2(\mathbb N)$ 上取对角算子 $T e_j=j^{-1/p}e_j$，其对角元趋于零，故为紧算子；这些正对角元就是其奇异值。由于 $q/p>1$，$\sum j^{-q/p}$ 收敛，而 $\sum j^{-1}$ 发散。因此 $T\in\mathcal S_q\setminus\mathcal S_p$，证明含有关系是严格的。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2** 正交投影 $P$ 的正奇异值全部是一，共有 $n$ 个，所以对有限 $p$ 有 $\|P\|_p=n^{1/p}$；算子范数为一，这也符合 $n^{1/\infty}=1$。若 $1/r=1/p+1/q$，由 $P^2=P$，
$$
 \|P^2\|_r=n^{1/r}
 =n^{1/p}n^{1/q}=\|P\|_p\|P\|_q .
$$
因此常数一为最佳常数。即便其中一个指数为 $\infty$，同一个指数关系仍成立。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3** 对任意向量 $z$ 计算，
$$
 ABz=\langle z,v\rangle\langle u,y\rangle x,\qquad
 AB=\langle u,y\rangle R_{x,v}.
$$
秩一算子的唯一可能非零奇异值为两向量范数的乘积，因此对任意 $r\in[1,\infty]$，
$$
 \|AB\|_r=|\langle u,y\rangle|\|x\|\|v\|.
$$
而 $\|A\|_p\|B\|_q=\|x\|\|y\|\|u\|\|v\|$。两式的比较来自 Cauchy–Schwarz 不等式。四向量非零时，等号成立当且仅当 $u,y$ 线性相关；若它们正交，则乘积为零，尽管两个因子的范数严格为正。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4** $T$ 把标准基 $e_2$ 映到 $2e_1$，把 $e_1$ 映到 $e_2$，故奇异值是 $2,1$。于是 $\|T\|_3=(2^3+1^3)^{1/3}=9^{1/3}$。由定理 53.2 沿相同的奇异方向构造测试算子，并取权重为奇异值平方除以 $9^{2/3}$，即
$$
 F=9^{-2/3}\begin{pmatrix}0&4\\1&0\end{pmatrix}.
$$
它的奇异值为 $4/9^{2/3}$ 和 $1/9^{2/3}$，故 $\|F\|_{3/2}=((4^{3/2}+1)/9)^{2/3}=1$。直接计算矩阵迹得 $\operatorname{Tr}(F^*T)=(8+1)/9^{2/3}=9^{1/3}$，故该算子达到对偶上确界。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5** 算子奇异值是 $j^{-1/3}$：其四次幂之和 $\sum j^{-4/3}$ 收敛，而平方和 $\sum j^{-2/3}$ 发散。$A^2$ 的正对角元是 $j^{-2/3}$，所以其平方和收敛而绝对和发散。取 Hölder 指数 $p=q=4$、$r=2$，可得到 $\|A^2\|_2\le\|A\|_4^2$，而此处取等
$$
 \|A^2\|_2=\left(\sum_{j\ge1}j^{-4/3}\right)^{1/2}=\|A\|_4^2 .
$$
该不等式保证乘积属于 $\mathcal S_2$，但不保证属于 $\mathcal S_1$，本例否定了后一结论。

</div>

## 第五十四章

[返回本章](54_hilbert_schmidt_regularized_determinant_and_anomaly.md)

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1** 设 $\lambda=\langle x,y\rangle$。该算子有限秩，故由兼容式及普通秩一行列式公式得
$$
 D_2(zT)=(1+z\lambda)e^{-z\lambda}.
$$
若 $\lambda=0$，行列式恒为一；此时即使 $T$ 非零，也有 $T^2=0$，所以 $I+zT$ 对所有 $z$ 可逆。若 $\lambda\ne0$，则指数因子永不为零，唯一零点仍是 $z=-1/\lambda$，与普通行列式相同。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2** 该对角算子属于 $\mathcal S_2$，因为 $\sum j^{-2}<\infty$，有限对角截断 $T_N$ 在Hilbert–Schmidt 范数下收敛。由有限秩行列式及正规化恒等式，
$$
 D_2(T_N)=\left(\prod_{j=1}^N(1+1/j)\right)
                         e^{-\sum_{j=1}^N j^{-1}}
         =(N+1)e^{-H_N},
 \qquad H_N=\sum_{j=1}^N j^{-1}.
$$
$H_N-\log N$ 的极限存在：由积分比较知该数列非负，且相邻差 $1/(N+1)-\log(1+1/N)<0$，故单调收敛。于是
$$
 \log D_2(T_N)=\log(N+1)-H_N
  =\log(1+1/N)-(H_N-\log N)\longrightarrow-\gamma .
$$
用 $D_2$ 的Hilbert–Schmidt 范数连续性得 $D_2(T)=e^{-\gamma}>0$。相应截断的普通行列式为 $D(T_N)=N+1\to\infty$；该对角算子并非迹类，不能为它直接使用普通行列式的定义。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3** 当 $|z|\|T\|<1$ 时，由迹幂表达式得
$$
 d_2(z)=\exp\left(-\tfrac12z^2\operatorname{Tr}(T^2)
                                      +O(|z|^3)\right)
        =1-\tfrac12z^2\operatorname{Tr}(T^2)+O(|z|^3).
$$
余项估计来自 $\|T^m\|_1\le\|T\|_2^2\|T\|^{m-2}$ 对 $m\ge3$ 的求和；当 $T=0$ 时结论直接成立。故 $d_2(0)=1$、$d_2'(0)=0$、$d_2''(0)=-\operatorname{Tr}(T^2)$。这与普通行列式的一阶导数为 $\operatorname{Tr}T$ 形成对照；$T$ 的迹即使没有定义，$T^2$ 仍为迹类并具有良定义的迹。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4** 因 $P^2=P$、$\operatorname{Tr}P=1$，有 $T+S+TS=(t+s+ts)P$，且 $\operatorname{Tr}(TS)=ts$。由秩一正规化公式得，
$$
 D_2(T+S+TS)=(1+t+s+ts)e^{-(t+s+ts)} .
$$
另一方面
$$
 D_2(T)D_2(S)e^{-\operatorname{Tr}(TS)}
 =(1+t)(1+s)e^{-t-s-ts},
$$
两式相等。当 $t=s=1$，左边为 $4e^{-3}$，而不含修正因子的两个正规化行列式的乘积是 $4e^{-2}$，两者的比值为 $e^{-1}$。所以正规化行列式不能无条件沿用普通行列式的乘法性。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5** 自伴紧算子的所有非零本征值均实，且除零外不可能有聚点。因此小于 $-1$ 的本征值只有有限个（按重数计）。取谱截断 $T_N$，在Hilbert–Schmidt 范数下收敛于 $T$，则
$$
 D_2(T_N)=\prod_{j\le N}(1+\lambda_j)e^{-\lambda_j},
$$
每个指数因子是正实数。充分大的截断已经包含所有 $\lambda_j<-1$，且没有 $\lambda_j=-1$，所以所有充分大的截断行列式均具有符号 $(-1)^m$。又由紧算子的 Fredholm 择一定理，$-1$ 非本征值使 $I+T$ 可逆；故由定理 54.2 知 $D_2(T)\ne0$。由连续性知这些同号的有限积收敛于非零实数，其极限保持相同符号。若 $I+T$ 正定可逆，就没有小于 $-1$ 的本征值，$m=0$，所以正规化行列式为正。

</div>

## 第五十五章

[返回本章](55_hilbert_fredholm_atkinson_and_index.md)

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1** 由于每个对角元 $1/n$ 均非零，故 $\ker T=0$。该算子自伴，故 $\ker T^*=\ker T=0$。它的值域包含全部有限支撑序列，因而稠密；但 $(1/n)_{n\ge1}$ 在 $\ell^2$ 中而不在值域中，因为所需原像的各坐标均为一。故值域是真稠密子空间，不闭。

也可由命题 55.1 证明：这里 $(\ker T)^\perp=\ell^2$，而 $\|e_n\|_2=1$、$\|Te_n\|_2=1/n\to0$，闭值域所要求的严格正范数下界不成立。因此虽然核与伴随核均为零，但因值域不闭而非 Fredholm 算子；此处不能定义 Fredholm 指数为零。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2** $V^p e_j=e_{j+p}$，它是等距单射，值域正交补由 $e_0,\ldots,e_{p-1}$ 张成。于是
$$
 \dim\ker V^p=0,\qquad \dim\operatorname{coker}V^p=p,\qquad
 \operatorname{ind}V^p=-p.
$$
模紧近似逆取 $(V^*)^p$。计算得到
$$
 (V^*)^pV^p=I,\qquad V^p(V^*)^p=I-P_p,
$$
其中 $P_p$ 投影到前 $p$ 个基向量的空间，秩为 $p$。两个复合与恒等算子之差分别为零与 $-P_p$，都是有限秩，故由 Atkinson 判别得 $V^p$ Fredholm。指数复合公式给 $\operatorname{ind}V^p=p\operatorname{ind}V=-p$，与直接利用核、余核的维数所得结论一致。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3** $T$ 在 $\operatorname{span}(e_0)$ 上为零，而在其正交补中是等距移位，所以 $\ker T=\operatorname{span}(e_0)$、$\operatorname{ran}T=\overline{\operatorname{span}}\{e_2,e_3,\ldots\}$。值域闭且余核由 $e_0,e_1$ 张成。故
$$
 \operatorname{ind}T=1-2=-1.
$$
另一方面 $T-V$ 的非零作用仅为 $(T-V)e_0=-e_1$，因而是秩一算子。定理 55.3 保证 $T$ 与 $V$ 的 Fredholm 指数相同；直接计算结果与指数 $-1$ 一致。本例中核维数及余核维数均增加一，但指数不变。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4** 因为 $J$ 把标准正交基映到所有偶数编号的基向量，$J$ 是等距嵌入，所以 $J^*J=I$。$JJ^*$ 为到偶数编号坐标所张成的闭子空间的正交投影，因而 $JJ^*-I$ 是到整个奇数编号坐标子空间的负投影。它在无限多个标准正交单位向量 $e_{2n+1}$ 上的像为 $-e_{2n+1}$，没有范数收敛子列，所以不紧。$J$ 虽然单射且值域闭，其余核却是无限维的奇坐标空间，故不 Fredholm。该算子具有左逆，但不存在同时满足两侧模紧逆条件的有界算子；Atkinson 定理中的两侧模紧逆条件不可省略。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5** 对 $\epsilon=0$，核为 $\mathbb C\oplus0$、值域为 $0\oplus\ell^2$，余核维数也为一，因此 $\operatorname{ind}T_0=1-1=0$。若 $\epsilon\ne0$，$T_\epsilon$ 的逆为 $\epsilon^{-1}I_{\mathbb C}\oplus I$，于是核及余核均为零，指数仍为零。扰动 $T_\epsilon-T_0$ 是秩至多一的算子，其范数为 $|\epsilon|$。所以即使扰动任意小，也可能同时使核维数与余核维数减小一。但定理 55.3 保证的是 Fredholm 性与指数的稳定，不是核维数和余核维数各自不变，本例表明这两种稳定性要求并不等价。

</div>

## 第五十六章

[返回本章](56_essential_spectrum_weyl_sequences_and_essential_norm.md)

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**56.1** 有界对角算子的谱为全部对角元集合的闭包：若 $\lambda$ 在闭包外，则各 $|a_n-\lambda|$ 具有统一严格正下界，可以逐坐标定义有界逆；若 $\lambda$ 在闭包内，则存在对角元等于或趋近 $\lambda$，由相应的单位基向量可证算子不具有有界逆。因此
$$
 \sigma(A)=\{5,1,0\}\cup\{1/3,1/5,1/7,\ldots\}.
$$
尾部聚点为零和一，所以 $\sigma_{\mathrm{ess}}(A)=\{0,1\}$，由定理 56.4，本质范数为一。

零不是特征值（所有对角元皆正），但它是普通谱的聚点，是本质谱点；一是孤立的特征值，而其重数无限，因为所有偶数坐标都对应它；五是特征空间由第一标准基向量张成，故为重数一的孤立特征值，所以不在本质谱中。上述区别说明孤立性与有限重性必须同时满足，才能成为普通谱与本质谱之间的差集。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**56.2** 函数 $x$ 的本质值域为 $[0,1]$：任一该区间中的点的任意邻域都与 $(0,1)$ 的某个正长度子区间相交，而区间外的点有邻域与 $(0,1)$ 不相交。命题 56.3 给 $\sigma_{\mathrm{ess}}(M_x)=[0,1]$。

以下直接构造对应于零谱点的 Weyl 序列：取 $I_j=(2^{-(j+1)},2^{-j})$（$j\ge1$），令 $u_j=|I_j|^{-1/2}\mathbf1_{I_j}$。这些区间两两不交，所以 $(u_j)$ 为标准正交向量列，从而弱收敛为零。又在其支撑上 $x\le2^{-j}$，故
$$
 \|M_xu_j\|_2\le2^{-j}\|u_j\|_2=2^{-j}\longrightarrow0.
$$
从而由定理 56.1 验证零属于本质谱点，而不依赖该乘法算子的全部谱。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**56.3** $A|_M=I_M$、$A|_{M^\perp}=0$，且两个空间均非零，故普通谱为 $\{0,1\}$。谱点零为重数一的孤立特征值，谱点一为无限重的孤立特征值。由本质谱的有限重孤立点刻画，$\sigma_{\mathrm{ess}}(A)=\{1\}$。定理 56.4 给 $\|A\|_{\mathrm{ess}}=1$。也可在 $M$ 中任取正交归一向量列，满足 $(A-I)x_j=0$ 且弱收敛于零，所以一属于本质谱；而零点的足够小谱邻域所对应的谱投影的值域为 $M^\perp$，仅一维，故零不属于本质谱。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**56.4** $J$ 的余核为无限维的奇数坐标子空间，故不是 Fredholm 算子。因此根据本质谱定义，$0\in\sigma_{\mathrm{ess}}(J)$。另一方面 $J$ 是等距嵌入，对任何单位向量 $x$ 都有 $\|Jx\|_2=1$，所以不存在单位向量列使该范数趋于零。定理 56.1 明确限定自伴算子，而 $J$ 不自伴（例如 $Je_1=e_2$，但 $J^*e_1=0$）。单侧近似零向量反映算子范数下界的失效；本例的 Fredholm 性失效却来自无限维余核。因此自伴算子的 Weyl 序列判据不能直接推广到一般有界算子。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**56.5** 普通范数为 $\sup_{n\ge1}|a_n|=3$，尾部聚点只有二，因此 $\sigma_{\mathrm{ess}}(A)=\{2\}$，本质范数为二。取 $Ke_n=e_n/n$，它非零且紧，因为其截断到前 $N$ 个对角元的有限秩算子与它的范数差为 $1/(N+1)\to0$。此时 $A-K=2I$，取得本质范数值。

若改用任意有限秩 $F$，记其秩为 $r$。在 $\operatorname{span}(e_1,\ldots,e_{r+1})$ 中存在单位向量 $x$ 满足 $Fx=0$（由该空间维数大于 $F$ 的秩可得）。于是
$$
 \|(A-F)x\|=\|Ax\|
 \ge\left(2+\frac1{r+1}\right)\|x\|>2.
$$
故任何有限秩修正都不能达到下确界二，但可以用上述紧算子的有限对角截断任意逼近本质范数二。这个例子说明本质范数的下确界可以在紧算子范围内取得，而在有限秩算子范围内未必可达。

</div>

## 第五十七章

[返回本章](57_analytic_fredholm_and_meromorphic_inverse.md)

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**57.1** 由 $P^2=aP$，在 $1-za\ne0$ 时直接验证算子复合得
$$
 (I-zP)^{-1}=I+\frac{z}{1-za}P.
$$
若 $a=0$，$P^2=0$，上述公式成为 $I+zP$，对所有复参数均给出逆算子；没有极点。若 $a\ne0$，唯一不可逆参数为 $z_0=1/a$，因为 $(I-z_0P)u=0$ 且 $u\ne0$。在该点附近，
$$
 \frac{z}{1-za}=-\frac{1}{a^2(z-z_0)}-\frac1a.
$$
因此逆算子的极点为一阶，留数为 $-P/a^2$。$a\ne0$ 保证 $P$ 非零，故留数的秩为一，极点不可去。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**57.2** 在 $z\ne0$ 时算子可逆，因此为 Fredholm 指数零；在 $z=0$ 时，核为 $\mathbb C\oplus0$、值域为 $0\oplus H$，值域闭且余核一维，故指数仍为零。唯一不可逆点是零，逆为
$$
 A(z)^{-1}=z^{-3}I_{\mathbb C}\oplus I_H.
$$
其 Laurent 主部为 $z^{-3}P_{\mathbb C}$，其中 $P_{\mathbb C}$ 为到第一坐标的秩一投影，所以极点阶数为三，负二次与负一次系数均为零。虽然核和余核均为一维，但 $A'(0)=0$，命题 57.4 的导数非零条件不满足，因此不能由之推出一阶极点。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**57.3** 按给定分块有 $L=1$、$B=C=z$、$D_0=z^2+z^3$，故
$$
 F(z)=z^2+z^3-z\cdot1^{-1}\cdot z=z^3,
 \qquad \det A(z)=z^3.
$$
当 $z\ne0$ 时直接求逆得，
$$
 A(z)^{-1}=\frac1{z^3}
       \begin{pmatrix}z^2+z^3&-z\\-z&1\end{pmatrix}
 =\begin{pmatrix}1+z^{-1}&-z^{-2}\\-z^{-2}&z^{-3}\end{pmatrix}.
$$
负一、二、三次项系数分别为
$$
 \begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
 \begin{pmatrix}0&-1\\-1&0\end{pmatrix},\qquad
 \begin{pmatrix}0&0\\0&1\end{pmatrix}.
$$
原右下块在零点的零点阶数为二，Schur 补因耦合项抵消二次项而具有三阶零点。这说明仅考察原缺陷块的行列式不足以确定原算子族的不可逆参数及其局部解析性质；决定局部可逆性的是有限维规约的 Schur 补局部可逆性。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**57.4** 第一个圆盘上的恒等算子全纯且可逆，指数为零。在第二个圆盘上，$I-P$ 为到 $\ker P$ 的正交投影，核与余核均为 $\operatorname{ran}P$（同为非零有限维空间），值域闭，指数为零，但处处不可逆。该族在非连通开集上局部常值，所以是全纯 Fredholm 指数零族。然而全域既有可逆参数，也有由不可逆参数组成的开子集，故不满足定理 57.2 的全域二择一。应分别在各连通分支上应用定理：第一圆盘适用逆处处全纯的情形，第二圆盘适用全域不可逆的情形。两部分之间不存在完全包含于参数域内的连续路径，故不能应用同一连通域内的解析延拓原理。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**57.5** 算子在标准基上的对角元为 $1-z/n$，对某个正整数 $n$ 为零当且仅当 $z=n$，故这些参数不可逆。若 $z$ 不是正整数，则各对角元的倒数均存在，而当 $n\to\infty$ 时 $1-z/n\to1$，故倒数列有界，从而
$$
 A(z)^{-1}e_n=\frac{n}{n-z}e_n.
$$
在固定整数 $m$ 附近，除第 $m$ 项之外的对角算子全纯且有界：有限个较小指标对应的分母在足够小的圆盘内都远离零，而足够大的 $n$ 满足 $|z/n|<1/2$，可用一致收敛的 Neumann 级数描述尾部。因此唯一奇异分量是 $-m/(z-m)$ 作用在 $\operatorname{span}(e_m)$ 上，故极点一阶、留数为 $-mP_m$（投影秩一）。不可逆参数正好为所有正整数，没有有限聚点，在复平面内没有聚点，符合解析 Fredholm 定理的结论。

</div>

## 第五十八章

[返回本章](58_riesz_projections_and_algebraic_spectral_multiplicity.md)

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**58.1** 写 $J=2I+N$，其中 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$ 满足 $N^2=0$、$N\ne0$。在 Jordan 块上，
$$
 (zI-J)^{-1}=\frac{I}{z-2}+\frac{N}{(z-2)^2}.
$$
在额外零算子分量上，预解为 $z^{-1}I$，它在二附近全纯，故 Laurent 主部仅来自该块，其他直和分量为零。Riesz 投影为 $I_{\mathbb C^2}\oplus0$，秩为二。普通特征向量满足 $Nx=0$，其在 Jordan 块上是一维；而广义特征向量满足 $N^2x=0$，整个块为二维，其余直和分量不含对应于谱点二的非零根向量。故几何重数为一、代数重数为二，预解极点阶数也是二。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**58.2** 预解为
$$
 R_T(z)=\begin{pmatrix}
 (z-1)^{-1}&b/((z-1)(z-2))\\
 0&(z-2)^{-1}
 \end{pmatrix}.
$$
在仅包围谱点一的围道上积分，由留数定理得
$$
 P=\begin{pmatrix}1&-b\\0&0\end{pmatrix}.
$$
因为 $P(x,y)^T=(x-by,0)^T$，故其值域为 $\operatorname{span}(1,0)^T$、核为 $\operatorname{span}(b,1)^T$。它们分别就是对应谱点一和二的特征空间。由于 $b\ne0$，这两个空间并不正交，且 $P\ne P^*$，因此该算子虽满足 $P^2=P$、与 $T$ 交换，却不是正交投影。此例体现了非正规算子的 Riesz 投影不必为正交投影。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**58.3** 圆周内部包含谱点一、二，外部是谱点四。根据对角预解的围道积分，各对角分量只在谱点被包围时取值为一，否则为零。所以
$$
 P_\Gamma=\operatorname{diag}(1,1,1,0),
$$
其秩为三。谱点一代数重数一、二代数重数二，两者相加为三。若半径变成一，谱点一落在圆周上，$zI-T$ 在积分路径经过该点时不可逆，预解算子的定义域不包含整条围道；所以不满足定理 58.2 的假设。若要改变簇所包含的谱点，应先找到新的、整条落在预解集内的围道。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**58.4** 扰动满足 $M\|E\|\le4/100=0.04<1$。又 $\operatorname{length}(\Gamma)/(2\pi)=1/2$，所以定理 58.3 给
$$
 \|P_\Gamma(T+E)-P_\Gamma(T)\|
 \le \frac12\frac{16/100}{1-4/100}=\frac1{12}.
$$
该上界严格小于一，故新投影的秩也为三。若原投影的秩来自簇内各特征值的总重数，则簇内的总代数重数三在扰动下保持；但但各个谱点的代数重数未必保持不变。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**58.5** 原矩阵是二阶幂零 Jordan 块，唯一谱点为零，代数重数二、几何重数一。扰动后矩阵的特征多项式是
$$
 \det(zI-(T+E))=z^2-\epsilon.
$$
两根为 $+\sqrt\epsilon,-\sqrt\epsilon$，各为简单谱点。若圆周的固定半径为 $r>0$，当 $0<\epsilon<r^2$ 时两根都在圆周内，两个矩阵在圆周内的总代数重数均为二，因此两者的围道投影均为整个二维空间上的恒等投影。扰动的算子范数为 $\epsilon$，而两个谱点与原零点的距离都是 $\sqrt\epsilon$。因此非正规算子谱值的移动量可显著大于扰动范数，但沿谱始终避开围道的连续扰动路径，整个谱簇的总代数重数仍不变。

</div>

## 第五十九章

[返回本章](59_holomorphic_functional_calculus_and_spectral_mapping.md)

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**59.1** 写 $A=2I+N$，$N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，$N^2=0$。因此对任何在二附近全纯的 $f$，$f(A)=f(2)I+f'(2)N$。取指数函数，得
$$
 e^A=e^2\begin{pmatrix}1&1\\0&1\end{pmatrix},
$$
而在二处取正值的平方根分支，得
$$
 A^{1/2}=\sqrt2\,I+\frac1{2\sqrt2}N.
$$
展开平方，常数项为 $2I$，一次交叉项为 $2\sqrt2/(2\sqrt2)N=N$，二次项因 $N^2=0$ 消失。故平方为 $A$。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**59.2** 在由两个不相交邻域组成的定义域上，$f$ 全纯且 $f^2=f$，故 $P=f(A)$ 满足 $P^2=P$。全纯函数演算的乘法性与坐标函数的对应给 $AP=(zf)(A)=(fz)(A)=PA$。因为谱是紧集且全部包含在两个不相交的开圆盘中，每个谱簇都紧包含于相应圆盘，可以选与原圆盘同心、半径稍小的正向圆周 $\Gamma_1,\Gamma_2$ 分别包住两簇并避开整个谱。原函数可在这两个圆盘内分别延拓为常数一与零，不改变谱邻域上的函数芽。因此第二圈上 $f=0$，第一圈上 $f=1$，所以
$$
 P=\frac1{2\pi i}\int_{\Gamma_1}R_A(z)\,dz.
$$
这正是第五十八章定义的 Riesz 谱簇投影；结果不依赖该簇是否由有限个特征值组成。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**59.3** 圆盘 $D(2,1)$ 完全位于右半平面且不含零，可选在正实轴取实值的主对数分支。$L=(\log)(A)$ 由全纯演算定义。取整函数 $g(w)=e^w$，复合定理给
$$
 e^L=(e^{\log z})(A)=(z)(A)=A.
$$
全纯谱映射定理又给
$$
 \sigma(L)=\{\log\lambda:\lambda\in\sigma(A)\},
$$
其中每个标量对数均用同一个选定分支。因此谱集不仅依赖原谱的模，也依赖所选连续辐角。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**59.4** $f(1)=1,f'(1)=-1,f''(1)=2$，故公式 (59.3) 给 $A^{-1}=I-N+N^2$。直接相乘，
$$
 (I+N)(I-N+N^2)=I+N^3=I.
$$
若只用 $f(1)$，则仅得到 $I$，它并非 $A$ 的逆，因为 $N^2\ne0$ 推出 $N\ne0$。幂零部分的作用取决于全纯函数的相应阶导数。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**59.5** $\varepsilon\le1/20$ 给 $M\varepsilon\le1/10<1$。代入共同围道扰动界，并利用其右侧随 $\varepsilon$ 单调增加，得到
$$
 \|f(B)-f(A)\|\le 3\cdot\frac{4/20}{1-1/10}=\frac23.
$$
这里共同围道及谱的包含关系已知，故可直接使用该估计；否则必须另行验证扰动后的谱仍包含于围道内部。

</div>

## 第六十章

[返回本章](60_gelfand_characters_and_wiener_inverse_closedness.md)

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**60.1** 令 $e_1=(1,0),e_2=(0,1)$，则 $e_1^2=e_1,e_2^2=e_2,e_1+e_2=1$。所以任何字符 $\chi(e_i)$ 均为零或一，且和为一。两种可能的取值分别给出 $\chi_1(a,b)=a$、$\chi_2(a,b)=b$，它们都保持乘法。因此
$$
 \sigma_{\mathfrak A}((a,b))=\{a,b\}.
$$
元素可逆当且仅当 $a,b$ 均非零，此时逆为 $(1/a,1/b)$。也可直接从 $\lambda1-(a,b)=(\lambda-a,\lambda-b)$ 的可逆性验证谱等式。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**60.2** 当 $a\ne0$，利用 $\varepsilon^2=0$ 得
$$
 (a+b\varepsilon)^{-1}=\frac1a-\frac{b}{a^2}\varepsilon.
$$
当 $a=0$，元素平方为零、不可逆。任意字符满足 $\chi(\varepsilon)^2=0$，故只能是 $\chi(a+b\varepsilon)=a$；此映射本身是字符。因此 $\sigma(a+b\varepsilon)=\{a\}$。给定范数下 $\|\varepsilon\|=1$，但 $\widehat\varepsilon=0$，Gelfand 变换既不保范数，也非单射，但仍保持所述谱刻画。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**60.3** 令 $u=\delta_1$，则 $\|\alpha u\|_1=|\alpha|<1$。Neumann 级数给
$$
 b=(\delta_0-\alpha u)^{-1}=\sum_{n=0}^\infty\alpha^n\delta_n,
 \qquad\|b\|_1=\frac1{1-|\alpha|}.
$$
由字符在 $u$ 处取遍单位圆，
$$
 \sigma(a)=\{1-\alpha\zeta:|\zeta|=1\}.
$$
所以谱是中心为一、半径 $|\alpha|$ 的圆周（当 $\alpha=0$ 时退化为单点），不是该圆周所围的整个圆盘。由 $|\alpha|<1$ 该谱不含原点。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**60.4** 加权环域为 $1/2\le|z|\le2$。三个函数的零点分别为 $3,2,4/3$。第一个零点在环域外，故对应元素可逆；其逆系数为 $3^{-n}$（$n\ge0$），加权范数为
$$
 \sum_{n=0}^\infty (2/3)^n=3.
$$
第二与第三个零点分别属于闭环域的外边界与内部。以 $2$、$4/3$ 为参数的字符在对应元素上的取值为零，故对应元素不可逆。虽然它们在单位圆上无零点，在指定加权代数中却无法取逆。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**60.5** 在单位圆上，$F(e^{it})=3-2\cos t\ge1$，因而普通卷积代数中可逆。设逆元形式为 $b_n=Cq^{|n|}$，当 $n>0$ 时
$$
 (a*b)_n=Cq^{n-1}(3q-q^2-1).
$$
当 $n<0$ 时由对称性得相同的条件。为使所有非零指标处的卷积值为零，取方程 $q^2-3q+1=0$ 在 $(0,1)$ 中的根 $q=(3-\sqrt5)/2$。在指标零处，
$$
 (a*b)_0=C(3-2q)=C\sqrt5.
$$
令 $C=1/\sqrt5$ 可使卷积等于单位元 $\delta_0$，且逆系数绝对可和。加权范数为
$$
 \|b\|_\rho=\frac1{\sqrt5}\left(1+2\sum_{k=1}^\infty(\rho q)^k\right),
$$
它有限当且仅当 $\rho q<1$，即 $1<\rho<(3+\sqrt5)/2$。这也可由 $F(z)=3-z-z^{-1}$ 的两个零点 $q,q^{-1}$ 及闭环域无零判据推出；达到临界值时级数发散。

</div>

## 第六十一章

[返回本章](61_normal_operators_commutative_cstar_and_continuous_calculus.md)

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**61.1** 谱为 $\{1+i,2-i\}$，对角矩阵的连续函数演算可逐对角元计算。因此
$$
 |N|=\operatorname{diag}(\sqrt2,\sqrt5),\qquad
 \operatorname{Re}N=\frac{N+N^*}{2}=\operatorname{diag}(1,2).
$$
由等距性得 $\||N|\|=\sqrt5$ 与 $\|\operatorname{Re}N\|=2$，前者也等于 $\|N\|$。算子模对应复谱上的连续实值函数 $|z|$，无需选取复平方根分支。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**61.2** 由谱上的函数恒等式 $|z|^2=9$ 以及连续演算的伴随保持性，
$$
 N^*N=(\overline z z)(N)=9I.
$$
又 $N$ 正规，所以 $NN^*=N^*N=9I$。令 $U=N/3$ 则 $U^*U=UU^*=I$，故为酉算子。正规性保证两个乘积同时为恒等算子，故结论强于等距性。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**61.3** 因谱紧且不含零，$g(z)=1/z$ 在谱上连续有界。由乘法保持性 $Ng(N)=g(N)N=I$，故 $g(N)=N^{-1}$。再由等距公式，
$$
 \|N^{-1}\|=\|g\|_{\infty,K}=\frac1{\min_{\lambda\in K}|\lambda|}.
$$
该等式由正规算子的连续函数演算等距性得到，强于一般预解范数的反谱距下界。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**61.4** 两个不相交紧集均为谱空间中的既开又闭子集，所以 $f=1_{K_1}$ 为实值连续函数且 $f^2=f$。由连续演算，$P=f(N)$ 自伴且幂等，是正交投影。因 $K_1,K_2$ 均非空，$f$ 与 $1-f$ 的范数都为一，由等距性得 $P\ne0,I-P\ne0$。取两个互不相交的开邻域包含 $K_1,K_2$，在其中分别令函数为一和零，得到在谱邻域内全纯的延拓。命题 61.4 表明
$$
 P=\frac1{2\pi i}\int_{\Gamma_1}(wI-N)^{-1}\,dw,
$$
其中 $\Gamma_1$ 取第五十九章允许的有限分段光滑有向边界，绕数在 $K_1$ 上为一、在 $K_2$ 上为零，不必是单个圆周（例如两簇可能互相环绕）。这与该谱簇的 Riesz 谱投影相同且在正规情形是正交投影；当第一簇可由一个正向圆周单独包围时，直接还原为第五十八章的围道公式。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**61.5** 谱中任意 $z$ 的实部为零，故 $\overline z=-z$ 在谱上成立。演算得到 $N^*=-N$。对于实 $t$，$e^{tz}$ 在虚轴上的模为一，由全纯与连续演算的一致性，
$$
 (e^{tN})^*e^{tN}=(|e^{tz}|^2)(N)=I,
 \quad e^{tN}(e^{tN})^*=I.
$$
因此 $e^{tN}$ 为酉算子。也可由幂级数 $e^{tN^*}=e^{-tN}$ 及指数的乘法公式直接验证。

</div>

## 第六十二章

[返回本章](62_normal_spectral_measures_and_borel_functional_calculus.md)

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**62.1** 谱为 $\{1,i\}$。对连续函数 $f$，在向量 $v$ 上的二次型取值为
$$
 \langle f(N)v,v\rangle=|1|^2 f(1)+|2|^2 f(i)+|3|^2 f(1)
 =10 f(1)+4 f(i).
$$
故 $\mu_v=10\delta_1+4\delta_i$（总质量十四等于 $\|v\|^2$）。$E(\{1\})$ 为对应于特征值一的第一、第三坐标子空间的正交投影，故 $E(\{1\})=\operatorname{diag}(1,0,1)$。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**62.2** 先直接确定谱：非圆周点由有界的坐标分式乘法给预解；对圆周点 $\lambda$，每个集合 $\{|z-\lambda|<\epsilon\}$ 都有正圆周测度，取其归一化指标函数 $v$ 则 $\|(N-\lambda I)v\|_2<\epsilon$。因此谱恰为整个圆周。此模型中对连续 $f$，乘法算子 $M_f$ 保单位、乘法和伴随，且因圆周测度全支撑而保一致范数；又因 $z,\overline z$ 的多项式在圆周连续函数空间一致稠密，其像恰为 $C^*(I,N)$，由定理 61.3 的唯一性即为连续演算。由标量测度唯一性（定理 62.2），对应 $E(B)=M_{1_B}$。圆周角度均匀测度无原子，每个单点指示函数几乎处处为零，故相应乘法算子为零。任意非空开弧 $O$ 的测度为正，$1_O$ 是非零平方可积向量且 $E(O)1_O=1_O$，所以投影非零。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**62.3** 函数 $f$ 与常数一在圆周均匀测度下几乎处处相等，故乘法算子 $f(N)=I$，于是 $\sigma(f(N))=\{1\}$。但函数的点态像集 $f(K)=\{1,2\}$。值二只在一个谱投影为零的单点上出现，故不属于本质值域。连续函数的谱映射公式不能直接推广为任意 Borel 函数的点态像集公式。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**62.4** 每个指标函数 $1_{B_n}$ 逐点趋于零，且一致地以一为上界，所以定理 62.3 给强收敛。或对 $v\in L^2$ 直接计算
$$
 \|E(B_n)v\|^2=\int_{B_n}|v(z)|^2\,d\mu(z)\longrightarrow0.
$$
但是 $B_n$ 对每个 $n$ 均有正测度，$E(B_n)$ 为非零正交投影，其范数为一（对该投影值域中的任一单位向量均可取等），故算子范数不趋零。强收敛对每个固定向量成立，但令单位向量依赖于 $n$，可使其支撑集中在相应弧内。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**62.5** 记 $P_i=E(\{\lambda_i\})$，由单点集的互不相交性知 $P_iP_j=0$（$i\ne j$），且 $\sum_iP_i=E(K)=I$。由 (62.5) 知 $P_iH=\ker(N-\lambda_i I)$，故原空间为这些特征空间的正交直和。任意 Borel 函数在有限谱集均有界，相应谱积分化为有限和：
$$
 N=\sum_{i=1}^m\lambda_iP_i,\qquad f(N)=\sum_{i=1}^m f(\lambda_i)P_i.
$$
全支撑性保证每个谱点投影都非零。因此此时函数的点态像集与谱测度本质值域又一致。

</div>

## 第六十三章

[返回本章](63_numerical_range_convexity_and_resolvent_bounds.md)

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**63.1** 对单位向量 $x=(x_1,x_2)$，
$$
 \langle Ax,x\rangle=|x_1|^2(1+i)+|x_2|^2(3-i),\qquad |x_1|^2+|x_2|^2=1.
$$
这两个权重可取任意非负且和为一的一对实数，因此 $W(A)$ 是连接 $1+i$ 与 $3-i$ 的闭线段，而 $\sigma(A)$ 只含这两个端点。由模的凸性，最大值可在某个端点取得，故 $w(A)=\max(\sqrt2,\sqrt{10})=\sqrt{10}$。数值域与谱不相同，但闭数值域正是正规矩阵谱的凸包。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**63.2** $\langle Ax,x\rangle=4x_2\overline{x_1}$，单位向量的两坐标绝对值之积至多 $1/2$。改变两坐标模的比值及相对相位，该乘积可遍历半径 $1/2$ 的圆盘，所以 $W(A)=\{z:|z|\le2\}$，$w(A)=2$。另一方面 $A^2=0$，谱为单点零，其凸包仍为零。这说明一般非正规算子的数值域可显著大于谱的凸包。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**63.3** 若 $\operatorname{Re}z<2$ 而 $w\in\overline{W(A)}$，则 $\operatorname{Re}w\ge2$，因此 $|z-w|\ge\operatorname{Re}w-\operatorname{Re}z\ge2-\operatorname{Re}z>0$。对相应闭数值域取下确界得 $d_z\ge2-\operatorname{Re}z$。应用定理 63.4，$zI-A$ 可逆且
$$
 \|(zI-A)^{-1}\|\le d_z^{-1}\le(2-\operatorname{Re}z)^{-1}.
$$
该论证依赖数值域的半平面界，并不要求 $A$ 自伴。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**63.4** 自伴性给 $\langle Ax,x\rangle=\overline{\langle Ax,x\rangle}$，即数值域为实值。自伴算子正规，且谱为实紧集，所以推论 63.5 给
$$
 \overline{W(A)}=[\min\sigma(A),\max\sigma(A)].
$$
端点未必属于数值域。例如下一题的乘法算子，其谱端点为零与一，不存在二次型取值等于任一端点的单位向量；可用支撑于端点邻域的单位向量列逼近端点。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**63.5** 对单位向量 $f$，$\langle Af,f\rangle=\int_0^1t|f(t)|^2dt$。由于 $t>0$ 且 $1-t>0$ 几乎处处，该积分严格介于零与一之间。反之对任意 $a\in(0,1)$，取充分小的 $\delta>0$ 使 $(a-\delta,a+\delta)\subset(0,1)$，并令 $f=1_{(a-\delta,a+\delta)}/\sqrt{2\delta}$。则该积分等于函数 $t$ 在该区间上的均值，恰为 $a$。所以 $W(A)=(0,1)$。谱为 $[0,1]$，因为区间外可以乘以 $1/(t-z)$ 构造有界逆；区间中任一点的任意足够小相对邻域均有正测度，给出归一化向量使 $\|(A-zI)f\|$ 任意小，故不可能有有界逆。谱和闭数值域相同，但数值域不闭。

</div>

## 第六十四章

[返回本章](64_pseudospectra_and_rank_one_perturbation_equivalence.md)

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**64.1** 对角矩阵正规且谱为 $\{1,3i\}$。由定理 64.2，
$$
 \sigma_{1/2}(A)=\{z:|z-1|<1/2\}\cup\{z:|z-3i|<1/2\}.
$$
两个圆盘均为开圆盘；两中心的距离为 $\sqrt{10}>1$，故每个圆周上的点均不属于另一开圆盘。因此伪谱不包含这两个边界圆周。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**64.2** 由 (64.4) 半径为
$$
 \sqrt{\frac14(4+\frac14)}=\frac{\sqrt{17}}4.
$$
零算子在同样误差尺度下的半径为 $1/4$。因此前者半径是后者的 $\sqrt{17}$ 倍，两者的原谱均仅为零，但预解范数及扰动后的可能谱点集合并不相同。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**64.3** 由扰动等价，$\sigma(A+E)\subset\sigma_{1/5}(A)$；正规性再给 $\operatorname{dist}(z,\sigma(A))<1/5$ 对所有 $z\in\sigma(A+E)$ 成立。但该不等式仅估计扰动后谱到原谱的单向距离，并不控制相反方向。反例可取 $c=4/25$，
$$
 A=\begin{pmatrix}0&c&0\\c&0&c\\0&c&0\end{pmatrix},\quad
 E=\begin{pmatrix}0&0&0\\-c&0&0\\0&-c&0\end{pmatrix}.
$$
$A$ 自伴，故正规；$\|E\|=c<1/5$，而 $A+E$ 为严格上三角幂零矩阵，谱只有零。$A$ 的谱为 $\{0,\pm\sqrt2c\}$（直接计算特征多项式为 $\lambda(\lambda^2-2c^2)$）。因此原谱的非零点到新谱距离 $\sqrt2c>1/5$，Hausdorff 距离并不小于 $1/5$。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**64.4** 由推论 64.3，任何伪谱点都距闭数值域严格小于 $1/3$。若闭数值域位于半径二的闭圆盘，则
$$
 \sigma_{1/3}(A)\subset\{z:|z|<2+1/3=7/3\}.
$$
该包含关系未必为等号。例如零算子满足同一个数值域上界，却只有半径 $1/3$ 的伪谱开圆盘。即使确定了闭数值域本身，所给普遍上界也未必达到。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**64.5** 记 $R=(zI-A)^{-1}$，谱非空。对任意 $w$ 满足 $|w-z|<\|R\|^{-1}$，
$$
 wI-A=[I+(w-z)R](zI-A)
$$
由 Neumann 级数知该算子可逆，因而以 $z$ 为心、半径 $\|R\|^{-1}$ 的开圆盘包含于预解集。于是 $\operatorname{dist}(z,\sigma(A))\ge\|R\|^{-1}$，即所需预解下界。若算子正规，连续演算直接给逆算子的范数等于谱上分式 $1/(z-\lambda)$ 的最大模，这恰等于距离的倒数，所以达到等号。对非正规算子，该论证仅给出范数下界，等号一般不成立。

</div>

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**65.1** 由于 $T^k=(-1)^kI$，若 $N$ 为偶数，各相邻项两两抵消，$A_N=0$；若 $N$ 为奇数，则另有一项为单位算子，$A_N=I/N$。因此非零空间上的算子范数为
$$
 \|A_N\|=\begin{cases}0,&N\text{ 为偶数},\\1/N,&N\text{ 为奇数}.\end{cases}
$$
虽然原算子的幂序列不收敛，平均在算子范数中趋于零。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**65.2** 此算子满足 $T^2=T$，不动点空间为 $E=\{(s,0):s\in\mathbb R\}$。又 $(I-T)(x_1,x_2)=(-x_2,x_2)$，故 $Y$ 为 $(-1,1)$ 所张成的一维闭子空间。$A_N=(I+(N-1)T)/N$，故极限为 $T$。但 $T(0,1)=(1,0)$，而 $(0,1)$ 与 $E$ 正交；但到不动点空间的正交投影将该向量映为零。因此所得平均极限是非正交投影。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**65.3** 若 $Sx=x$，比较第一坐标得到 $x_1=0$，关于第 $j$ 个坐标得 $x_j=x_{j-1}=0$，所以不动点空间为零。在 $\ell^1$ 上定义连续线性泛函 $\sigma(x)=\sum_jx_j$，它满足 $\sigma(Sx)=\sigma(x)$。因此 $\sigma((I-S)x)=0$，连续性使它在差分算子值域的闭包上仍为零。但 $\sigma(e_1)=1$，故 $e_1$ 不属于该闭包。定理 65.2 的分解条件不能满足。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**65.4** 由引理 65.1，
$$
 \|A_Ny\|=\frac1N\|x-T^Nx\|
 \le\frac{(1+3)2}{N}=\frac8N.
$$
若要求该上界不超过 $0.01$，需 $N\ge800$。这是由幂有界性及差分表示估计所得的充分步数，不必为实际误差满足要求的最小步数。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**65.5** 若 $T$ 为收缩算子且 $Te=e$，有 $\|T^*e\|\le\|e\|$ 和 $\langle T^*e,e\rangle=\|e\|^2$（若采用另一内积约定则取共轭）。展开 $\|T^*e-e\|^2$ 由上界知其等于零，所以 $T^*e=e$。于是
$$
 \langle(I-T)x,e\rangle
 =\langle x,(I-T^*)e\rangle=0 .
$$
因此差分算子值域的范数闭包仍与不动点空间正交。幂有界算子未必为收缩算子，例如习题 65.2 的斜投影，其不动方向 $(1,0)$ 与差分方向 $(-1,1)$ 并不正交。

</div>

## 第六十六章

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**66.1** 用几何级数或预解公式，
$$
 S_r=(1-r)\sum_{k=0}^\infty(-r)^k I
     =\frac{1-r}{1+r}I .
$$
当 $r\uparrow1$，标量系数趋于零，故在算子范数中趋于零，与 Cesàro 平均的极限一致。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**66.2** 因 $P^k=P$ 对 $k\ge1$，由级数立即得到
$$
 S_r=(1-r)I+(1-r)\sum_{k=1}^\infty r^kP
 =(1-r)I+rP=P+(1-r)(I-P).
$$
因此误差算子是 $(1-r)(I-P)$，其范数为 $(1-r)\|I-P\|$，趋于零；上述计算不依赖投影的正交性。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**66.3** 代入 $\lambda_j=1-1/(j+1)$，
$$
 A_2 e_j=\frac{1+\lambda_j}{2}e_j
        =\left(1-\frac1{2(j+1)}\right)e_j,
 \qquad
 S_{1/2}e_j=\frac1{2-\lambda_j}e_j
            =\frac{j+1}{j+2}e_j.
$$
两类对角系数均小于一且随着 $j$ 增大趋于一。$\ell^2$ 对角算子的范数等于系数绝对值的上确界，故二者范数均恰为一。因此尽管每个固定 $j$ 的系数都小于一，对全部 $j$ 的统一上界却不能严格小于一。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**66.4** 在 $Y$ 内，定理 66.4 的两个误差上界分别为 $4/N$ 和 $4(1-r)$。因此要求 $4/N\le0.01$，即 $N\ge400$；要求 $4(1-r)\le0.01$，即 $r\ge0.9975$。上述条件保证平均算子在 $Y$ 上的限制满足所给误差界；若要给出全空间的界，应再乘以补投影 $I-P$ 的范数。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**66.5** 从有限几何级数求导，
$$
 \sum_{N=1}^K N r^{N-1}
 =\frac{1-(K+1)r^K+K r^{K+1}}{(1-r)^2}.
$$
因此前 $K$ 个权重的总和为 $1-(K+1)r^K+K r^{K+1}$，当 $K$ 固定、$r\uparrow1$ 时趋于 $1-(K+1)+K=0$。若 Cesàro 平均的误差序列收敛至零，先选取 $K$ 控制尾部误差；再令 $r\uparrow1$ 使前有限个权重的总和趋于零。因各权重非负且总和为一，尾部加权误差由统一尾界控制，而有限首项的加权误差趋于零，于是加权 Abel 平均也趋于同一极限。

</div>

## 第六十七章

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

**67.1** 对任意固定的 $z\in H$，由 Bessel 不等式得 $\sum_j|\langle h_j,z\rangle|^2\le\|z\|^2$，所以这些内积随指标增大趋于零。由 Hilbert 空间上的 Riesz 表示定理，所有连续线性泛函均可表示为相应的内积，因此 $h_j\rightharpoonup0$。任意选出的 $m$ 个不同向量仍正交，每个范数为 $1$；故
$$
 \left\|\frac1m\sum_{k=1}^m h_{j_k}\right\|^2
 =\frac1{m^2}\sum_{k=1}^m \|h_{j_k}\|^2=\frac1m.
$$
因此不能对所有弱零列保证存在平均范数为 $o(m^{-1/2})$ 的子列。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**67.2** 第 $J$ 块末尾，平均为 $N_J^{-1}\sum_{j=1}^J2^j e_j$，$N_J=2^{J+1}-2$。各坐标正交，其范数是
$$
 \frac{\sqrt{\sum_{j=1}^J 4^j}}{2^{J+1}-2}
 =\frac{\sqrt{(4^{J+1}-4)/3}}{2^{J+1}-2}
 \longrightarrow \frac1{\sqrt3}.
$$
若每块只选第一个向量，得到标准正交序列，前 $m$ 项平均范数为 $m^{-1/2}$。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**67.3** 记 $u_k=x_{n_{j_k}}-x$。任意 $\ell<k$ 有 $|\langle u_\ell,u_k\rangle|\le2^{-k}$，且 $\|u_k\|\le M$。展开平方范数，令 $w_*=\max_k w_k$，得到
$$
 \begin{aligned}
 \left\|\sum_{k=1}^m w_k u_k\right\|^2
 &\le M^2\sum_{k=1}^m w_k^2
       +2\sum_{k=1}^m 2^{-k}w_k\sum_{\ell<k}w_\ell \\
 &\le M^2 w_*+2 w_*\sum_{k=1}^m2^{-k}
 \le (M^2+2)w_*.
 \end{aligned}
$$
第二个不等式利用 $\sum_k w_k=1$ 以及每个部分和不超过 $1$。因此对于一列具有上述形式的加权平均，若最大权重趋于零，则相应加权平均按范数趋于 $x$；权重不必相等，也允许所选指标随平均改变。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**67.4** 将 $p=4$、$M=2$、$m=16$ 代入式（67.2），得到
$$
 2\cdot16^{-3/4}+\frac1{16}=\frac5{16}.
$$
对标准坐标向量，$m$ 个不同坐标各为 $1/m$，故实际误差为 $(m(1/m)^4)^{1/4}=m^{-3/4}$，在 $m=16$ 时是 $1/8$。该例表明一般估计中的衰减幂次是最佳的，即使进一步抽取子列也不能提高衰减阶。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

**67.5** 若范数不趋于零，则存在 $\delta>0$ 和一个子列，其各项均满足 $\|u_n\|_1\ge\delta$。坐标泛函连续，所以这条子列也逐坐标趋零。仿照定理 67.2 的证明抽取子列：先选取向量使此前有限坐标的 $\ell^1$ 范数不超过 $\delta/8$，再截去范数不超过 $\delta/8$ 的尾部。由此得到支撑于两两不交坐标块的截断 $z_j$，满足 $\|z_j-u_{n_j}\|_1\le\delta/4$、$\|z_j\|_1\ge3\delta/4$。

在每个块内令 $b_k$ 为 $z_j$ 的对应坐标的符号，其余位置取 $0$。由各坐标块互不相交，得到一个固定的有界数列 $b$，且 $\|b\|_\infty\le1$。由配对估计，
$$
 \sum_k b_k u_{n_j,k}\ge \sum_k b_k z_{j,k}-\|z_j-u_{n_j}\|_1
   \ge 3\delta/4-\delta/4=\delta/2.
$$
左端为同一个连续线性泛函在弱零序列上的取值，理应趋于零，与上述下界矛盾。于是弱零列的范数必趋于零。

</div>

## 第六十八章

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**68.1** 一个周期的平均值为 $5/3$。从任一起点取 $m$ 个连续项，每组完整的三项在减掉 $5/3$ 后和都是零。若余下一项，它的偏差是 $1/3,-8/3,7/3$ 之一；若余下两项，它们的偏差和等于另一未出现项的偏差的相反数。因此
$$
 \|P_m a-(5/3)\mathbf1\|_\infty\le\frac{8}{3m},
$$
且 $3$ 整除 $m$ 时误差为零。由滑动平均判据，所有 Banach 极限都取值为 $5/3$。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**68.2** 交替序列的任意相邻两项之和为零，因此任意长 $m$ 的块和绝对值至多为 $1$。另一个分量为正且随索引递减，其任意给定长度的块和在第一项处取得最大值，故
$$
 \|P_m a\|_\infty
 \le \frac{1+\sum_{j=1}^{m}(j+1)^{-1}}{m}
 \le \frac{1+\log(m+1)}{m}.
$$
最后一步根据 $1/x$ 的单调性应用积分比较法。该界趋于零，所有 Banach 极限都为零。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**68.3** 若长为 $m$ 的整数块包含 $h\ge1$ 个平方数，设最小的平方数为 $s^2$。最大的至少为 $(s+h-1)^2$，两者差至少是 $(h-1)^2$，而块中最大指标与最小指标之差为 $m-1$。因此 $h\le1+\sqrt{m-1}$；若 $h=0$ 同样满足上界。故
$$
 0\le(P_m a)_k\le\frac{1+\sqrt{m-1}}m
$$
对所有起点 $k$ 成立，滑动平均一致趋零，所以所有 Banach 极限均为零。平方数和非平方数都无限多，原数列不收敛。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**68.4** 令 $b_n^{(N)}=\sum_{j=n}^{N}1/j$，当 $n>N$ 时约定空和为 $0$。对固定 $N$，这是有界数列，且 $(I-S)b^{(N)}$ 是 $a$ 的前 $N$ 项截断，与 $a$ 的范数距离为 $1/(N+1)$。故 $a$ 属于值域闭包。若 $a=(I-S)b$ 且 $b$ 有界，则 $\sum_{j=1}^m1/j=b_1-b_{m+1}$ 必为有界，与调和级数发散矛盾。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**68.5** $a$ 的全 $1$ 块长度为 $4^j$，相邻这类块之间的全 $0$ 块长度为 $2\cdot4^j$。故它与 $b$ 都有任意长的全 $1$ 块，从而有 $p(a)=p(b)=1$。但 $a+b=\mathbf1$，所以 $p(a+b)=1$ 而不是 $2$。若有同一个 Banach 极限在 $a,b$ 上都达到 $1$，则线性性给 $B(\mathbf1)=B(a)+B(b)=2$，与归一化条件矛盾。该例说明各自的上端点虽可取得，但不能保证同一 Banach 极限同时取得两者的上端点。

</div>

## 第六十九章

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

**69.1** 两个行和均为 $5$，两个列和为 $6,4$，故无权 Schur 检验给出上界 $\sqrt{30}$。而
$$
 M^{\mathsf T}M=\begin{pmatrix}20&10\\10&10\end{pmatrix}
$$
的最大特征值为 $15+5\sqrt5$，故 $s=\|M\|=\sqrt{15+5\sqrt5}$。置 $\varphi=(1+\sqrt5)/2$，取 $v=(\varphi,1)^{\mathsf T}$ 及 $u=Mv/s$，则 $M^{\mathsf T}Mv=s^2v$，因而 $Mv=su$、$M^{\mathsf T}u=sv$，且两个权向量均严格正。Schur 检验给出上界 $s$；单位向量 $v/\|v\|_2$ 的像的范数等于 $s$，故此上界是精确范数，且 $s<\sqrt{30}$。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**69.2** 取 $u=a,v=b$。Schur 检验的两个积分分别为 $a(x)\int b^2$、$b(y)\int a^2$，故可取 $A=\|b\|_2^2,B=\|a\|_2^2$。从而算子范数不超过 $\|a\|_2\|b\|_2$。单位输入 $f=b/\|b\|_2$ 的输出为 $a\|b\|_2$，其范数等于上述上界，故范数精确等于乘积。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

**69.3** 核为 $\mathbf1_{\{0<y<x<1\}}$，且 $u,v$ 在区间内部严格为正。直接积分得
$$
 \int_0^x\cos(\pi y/2)\,dy=\frac2\pi\sin(\pi x/2),\qquad
 \int_y^1\sin(\pi x/2)\,dx=\frac2\pi\cos(\pi y/2).
$$
所以 $A=B=2/\pi$ 给出相应上界。又 $\|u\|_2=\|v\|_2$（由 $x\mapsto1-x$ 的对称性），对单位输入 $v/\|v\|_2$ 所得输出的范数为 $2/\pi$，故该上界即为精确范数。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

**69.4** $\rho=1/2$ 时行和与列和的上界为 $3$。在例 69.3 的估计中取 $m=3$，得到
$$
 \langle Tf_3,f_3\rangle
 =1+2\left(\frac23\frac12+\frac13\frac14\right)
 =\frac{11}{6}.
$$
对一般的块长 $m$，精确范数 $3$ 与二次型 $\langle Tf_m,f_m\rangle$ 的差为
$$
 2\sum_{d=m}^\infty 2^{-d}+\frac2m\sum_{d=1}^{m-1} d\,2^{-d}.
$$
第一项是有限块中未出现的较大坐标间距所对应的项，第二项是相距 $d<m$ 的有序坐标对因截断而减少所对应的项。两项均趋于零，因此下界趋于 $3$，等于精确范数。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**69.5** 改用 $u'=cu$、$v'=dv$ 后，两条条件分别可用 $A'=(d/c)A$、$B'=(c/d)B$。选 $d/c=\sqrt{B/A}$，就有 $A'=B'=\sqrt{AB}$。但 $A'B'=AB$ 不变，所以仅把两个权函数分别乘以常数不能降低最终范数界；该重标度仅可使两个估计常数相等。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**70.1** 因 $T_j^*x=\langle x,e_1\rangle e_j$，有
$$
 T_i^*T_jx=\langle x,e_j\rangle e_i,\qquad
 T_iT_j^*x=\mathbf1_{\{i=j\}}\langle x,e_1\rangle e_1 .
$$
所以矩阵 $a$ 各项全为 $1$，矩阵 $b$ 为单位矩阵，故 $A=N,B=1$。又 $\sum_jT_jx=(\sum_j\langle x,e_j\rangle)e_1$，Cauchy–Schwarz 给出范数上界 $\sqrt N$，且该上界由坐标相等的单位向量达到。换成 $\{T_j^*\}$ 后，矩阵 $a,b$ 互换，算子和变为原算子和的伴随，范数仍为 $\sqrt N$。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

**70.2** 因 $T_j=T_j^*$ 且不同坐标的投影乘积为零，两个矩阵均为单位矩阵，行和为 $1$。有限子集和 $S_Fx$ 恰保留在 $F$ 中的坐标；当 $F$ 包含充分多的初始坐标时，$\|x-S_Fx\|^2=\sum_{j\notin F}|x_j|^2$ 可任意小，故强和是 $I$。但对每个有限 $F$ 都有 $j\notin F$，此时 $(I-S_F)e_j=e_j$。再由 $I-S_F$ 是正交投影，得 $\|I-S_F\|=1$。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

对角项因 $\|v_j\|=1$ 都为 $1$。当 $i\ne j$，$\|T_i^*T_j\|=|\langle v_j,v_i\rangle|$，仅在 $|i-j|=1$ 时为 $\eta/(1+\eta^2)$，否则为零。另一方面 $\|T_iT_j^*\|=|\langle e_j,e_i\rangle|=0$。第一个矩阵的行和最大值（在任意 $i\ge2$ 处取得）为 $A=1+2\sqrt{\eta/(1+\eta^2)}$，第二个矩阵的行和均为 $B=1$。由定理 70.2，强和存在且有界；令 $Ue_j=e_{j+1}$，则强和与 $(I+\eta U)/\sqrt{1+\eta^2}$ 在标准单位向量上相同，故由稠密性二者相等。由于 $\|U\|=1$，算子和的范数上界为 $(1+\eta)/\sqrt{1+\eta^2}$。令 $h_m=m^{-1/2}\sum_{j=1}^m e_j$，有 $\|Uh_m-h_m\|=\sqrt{2/m}$，故 $\|(I+\eta U)h_m\|\ge1+\eta-\eta\sqrt{2/m}$。令 $m\to\infty$ 即得精确范数 $(1+\eta)/\sqrt{1+\eta^2}$。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**70.4** 两个矩阵的各元素都不超过 $2\cdot3^{-|i-j|}$。对每个固定 $i$，所有整数 $j$ 上的行和上界为
$$
 2\left(1+2\sum_{d=1}^\infty 3^{-d}\right)=4 .
$$
因此任何有限和的范数至多为 $\sqrt{4\cdot4}=4$。另一方面，由 $\|T_i\|^2=\|T_i^*T_i\|\le4$ 仅得 $\|T_i\|\le2$，对 $N$ 项应用三角不等式得到上界 $2N$，该估计未利用不同项之间的近正交性，所以得不到独立于 $N$ 的界。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

**70.5** 两个矩阵均为对角矩阵，最大行和等于 $M=\max_i\|T_i\|$。定理 70.1 给出上界 $M$。对任意 $x$，不同的输出 $T_ix,T_jx$ 正交，因为 $T_i^*T_j=0$，故
$$
 \left\|\sum_iT_ix\right\|^2=\sum_i\|T_ix\|^2\ge\|T_jx\|^2
$$
对每个 $j$ 都成立。对单位向量取上确界得到下界 $\|\sum_iT_i\|\ge\|T_j\|$，再对 $j$ 取最大值即得 $M$。

</div>

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

由 Riesz 表示，每个连续线性泛函可表示为与某个 $b\in\ell^2$ 作内积；其在 $e_j$ 上的取值趋零。截取初始部分仅使平方和减小，故 $K=1$ 即可。另一方面令前 $n$ 个系数均为 $1$，则最大系数为 $1$，组合范数为 $\sqrt n$，所以不存在独立于 $n$ 的上界常数 $C$。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

任一固定泛函在 $e_j$ 上的取值趋零，相应取值各重复两次后仍趋零，且每项范数为一。但是 $x_{2j-1}-x_{2j}=0$ 给出了一组非零有限系数，因此不满足表示的唯一性。抽取奇下标子列（或偶下标子列），就得到标准正交单位向量列，适用第 1 题的结论。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

各坐标泛函取值的最大模是 $\|x\|_\infty$。由 $\|x\|_2^2\le k\|x\|_\infty^2$，可取的下界因子至少是 $1/\sqrt k$；每个坐标都等于 $1$ 时取等，故不能更大。若要求 $1-\rho>1/\sqrt k$，仅采用坐标泛函便不能满足该精度。利用有限网构造的泛函族可使下界因子任意接近 $1$。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

$\sum_{j\ge1}2\rho_j=1/8$。因而 $\prod_j(1-2\rho_j)\ge7/8$，故 $K\le8/7$。代入式（71.4），得到统一下界
$$
                \left\|\sum_j a_jy_j\right\|
                     \ge\frac{7d}{16}\max_j|a_j|.
$$
上述估计控制的是部分和投影的范数，不依赖于正交投影。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

由 $c_0^*=\ell^1$，任一固定泛函在 $u_j$ 的取值是相邻的两个趋零系数之和，故该序列弱收敛于零。偶下标对应的不交支撑是 $\{2j,2j+1\}$，每块范数为一，因此组合的上确界范数等于系数的最大模。对全列，取 $a_j=(-1)^j b_j$，其中
$$
 b_j=\frac{\min(j,2m-j)}{m}\quad (0\le j\le2m),
$$
其余为零。最大系数模为一，有限组合在第 $j$ 个坐标的值为 $a_j+a_{j-1}=(-1)^j(b_j-b_{j-1})$，端点规定为零。该组合的上确界范数为 $1/m$，令 $m\to\infty$，即知不存在与项数无关的正下界。

</div>

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

对单位尾球，每个 $|a_jx_j|$ 不超过 $\sup_{k>N}|a_k|$。反之在任一单位向量 $e_j$、$j>N$ 上输出范数是 $|a_j|$，所以
$$
 \|S_a Q_N\|=\sup_{j>N}|a_j|,\qquad
 \operatorname{dist}(S_a,\mathcal K(c_0,c_0))=\limsup_j|a_j|.
$$
这正是式（72.1）。因此它紧当且仅当 $a_j\to0$，并非要求仅有限个坐标非零。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

若 $a\in\ell^2$，则 $\sum_j|a_jx_j|^2\le\|x\|_\infty^2\sum_j|a_j|^2$，故有界。若算子有界，对前 $m$ 项全为一、其余为零的单位向量求范数，得 $\sum_{j=1}^m|a_j|^2\le\|S_a\|^2$ 对任意 $m$ 成立，所以 $a\in\ell^2$。将相同的上界用于尾部，再以尾部的有限支撑指标向量逼近下界，得到
$$
                         d_N=\left(\sum_{j>N}|a_j|^2\right)^{1/2}.
$$
因此这族从 $c_0$ 到 $\ell^2$ 的有界对角算子全部紧。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

取 $x_j=e_j/j$。由 Riesz 表示定理，任一 $\ell^2$ 对偶泛函由 $b\in\ell^2$ 给出，且 $\sum_j|\langle x_j,b\rangle|\le(\sum_j j^{-2})^{1/2}\|b\|_2$，所以弱无条件 Cauchy。任一有限尾部子集的向量和范数平方至多为对应整段尾和 $\sum_{j>N}j^{-2}$，该尾和趋于零，所以范数无条件收敛。但各项范数为 $1/j$，其和发散，并不绝对收敛。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

若任一因子含 $c_0$ 副本，令另一坐标为零即可将该副本等距嵌入 $X$，故 $X$ 亦含副本。反之，若两个因子均不含 $c_0$ 副本，则对任意有界算子 $S:c_0\to X$，其坐标算子 $S_Y,S_Z$ 均由推论 72.3 知为紧算子。任取定义域 $c_0$ 中有界序列，先利用 $S_Y$ 的紧性抽取像收敛的子列，再利用 $S_Z$ 的紧性从该输入子列进一步抽取其像收敛的子列。此时两个坐标的像均收敛，在最大范数下 $S$ 的像也收敛。故 $S$ 紧；再次应用推论 72.3 得 $X$ 不含 $c_0$ 副本。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

对任意单位输入，$|(Sx)_j|\le2$。对任意 $N$，选 $j>N$ 并取输入 $e_j+e_{j+1}$，该向量属于尾部坐标子空间的单位球且输出第 $j$ 个坐标为 $2$。故 $\|S\|=\|SQ_N\|=2$，到紧算子的距离也是 $2$。考虑仅在偶坐标取非零值的输入向量：$S e_{2j}=e_{2j-1}+e_{2j}$，这些像的支撑两两不交且范数一。因此该限制在有限线性组合上保持上确界范数，延拓到所有仅偶坐标非零的闭子空间后仍为等距嵌入。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

若数列空间中的序列在每个 $p_j$ 下均为 Cauchy 列，则每个固定坐标都为 Cauchy 实数列，所得各坐标极限确定一个数列。在任意固定前 $j$ 个坐标上，有限多个坐标均收敛，故该序列在半范数 $p_j$ 下收敛，从而度量完备。任一零点邻域包含某个半范数球，该半范数球包含所有 $t e_{j+1}$（$t\in\mathbb R$）。若拓扑由范数给出，其范数单位球应是这样的邻域，而任一范数单位球均不能包含同一非零向量的任意标量倍数，矛盾。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

$|f_n|\le n^{-2}$、$|f_n'|\le n^{-1}$，所以函数列及其一阶导数列均一致趋零。另一方面 $f_n''(x)=-\sin(nx)$，例如在 $x=\pi/(2n)$ 取模一，充分大的 $n$ 时，该点属于 $[-2,2]$ 内，故 $p_2(f_n)\ge1$。若在 Fréchet 拓扑收敛，由函数值的收敛性知极限函数必为零，与 $p_2$ 不趋零矛盾。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

若 $(x_n)$ 有界，取整数 $j$ 使每个 $x_n$ 都在 $[-j,j]$，则 $|T_n f|\le p_j(f)$ 对所有 $n$ 成立。反之，取光滑函数 $f(x)=x$，相应的泛函取值为 $x_n$；若位置序列无界，则该泛函族并非逐点有界。此处逐点有界性针对固定输入下的整个泛函族。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

由点态收敛知泛函族逐点有界，且逐点极限 $Tf=\lim_n T_nf$ 由线性极限性质仍为线性泛函。定理 73.2 保证存在共同的 $j,C$，使 $|T_n f|\le C p_j(f)$ 对每个 $n$ 及所有 $f$ 成立。取极限得 $|Tf|\le C p_j(f)$，故 $T$ 连续。若 $f$ 在区间 $[-j,j]$ 的邻域内恒为零，则各阶导数在该区间均为零，从而 $p_j(f)=0$，故每个 $T_nf$ 与 $Tf$ 均为零。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

$p_j(Df)=\max_{1\le k\le j+1}\sup_{|x|\le j}|f^{(k)}(x)|\le p_{j+1}(f)$，故 $D$ 对 Fréchet 拓扑连续。若固定 $j$，取 $f_n(x)=n^{-j}\sin(nx)$，其零阶至第 $j$ 阶导数的绝对值均不超过 $1$，所以 $p_j(f_n)\le1$；但第 $j+1$ 阶导数的振幅为 $n$，且当 $n$ 充分大时，在 $[-j,j]$ 上可达到这一振幅，故 $p_j(Df_n)=n$。因此同一个有限阶半范数不足以控制求导后的相同阶数。

</div>

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

积拓扑的基本开集形如 $U\times V$，其中 $U,V$ 分别开。若 $V$ 非空，其投影恰为 $U$；若 $V$ 为空，投影也为空。任意开集均为此类基本开集的并，因此投影开。给定 $U\times V$，取固定的 $v\in V$，每个 $u\in U$ 具有原像 $(u,v)$，无需先求近似原像再修正。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

定义 $Af(x)=\int_0^x f(t)\,dt$。它光滑且 $D(Af)=f$，所以 $D$ 满射、$A$ 是线性右逆。对整数 $j\ge1$，函数值满足 $\sup_{|x|\le j}|Af(x)|\le j p_j(f)$，其第 $1$ 至 $j$ 阶导数分别为 $f$ 的第 $0$ 至 $j-1$ 阶导数。因此 $p_j(Af)\le j p_j(f)$，故该右逆连续。$D$ 的核包含且恰为常数函数，故不是单射。开映射定理只保证像集的开性，而不保证原像的唯一性。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

每个紧区间上的函数值上确界范数均由式（73.2）中的某个半范数控制，因此该恒等映射连续且为双射。然而 $f_n(x)=n^{-1}\sin(nx)$ 一致趋零，故在较弱拓扑下趋零，而 $f_n'(0)=1$ 表明其在较强拓扑下不趋零。若原映射开，则逆恒等映射连续，矛盾。较弱拓扑不完备：令 $g_n(x)=\sqrt{x^2+1/n}$，由 $0\le g_n(x)-|x|\le1/\sqrt n$ 知其在各紧区间上一致趋于 $|x|$，是该拓扑中的 Cauchy 列；但唯一可能的逐点极限 $|x|$ 不光滑，因而在此空间内无极限。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

若 $f_n\to f$ 于 $E$ 的最大范数而 $f_n'\to g$ 于 $F$ 的最大范数，取
$$
               f_n(x)-f_n(0)=\int_0^x f_n'(t)\,dt
$$
两端取极限，得 $f(x)-f(0)=\int_0^xg(t)\,dt$，因此 $f'=g$。因此图像闭。但 $f_n(x)=\sin(nx)/n$ 的函数值范数趋零、导数范数恒为一，故 $T$ 不连续。此处定义域在所赋范数下不完备：光滑函数 $\sqrt{x^2+1/n}$ 在最大范数下 Cauchy，其极限 $|x|$ 不是 $C^1$。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

由开映射，$T(\{p_j<1\})$ 包含某个输出半范数球 $\{q_k<\delta\}$。给定 $y$ 与 $\eta>0$，令 $\lambda=q_k(y)/\delta+\eta>0$；即使 $q_k(y)=0$ 也有 $q_k(y/\lambda)<\delta$。所以存在 $u$，$Tu=y/\lambda$、$p_j(u)<1$。取 $x=\lambda u$，则
$$
                          Tx=y,\qquad p_j(x)<\delta^{-1}q_k(y)+\eta.
$$
因此可取 $C=1/\delta$。在 $q_k(y)=0$ 时，缩放后的输出仍属于该半范数球内，令 $\eta$ 为任意小的正数即得相应的原像估计；该结论不保证原像可关于 $y$ 作线性选择。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

由定义，
$$
 (DT_H)(\varphi)=-\int_0^\infty\varphi'(x)\,dx=\varphi(0),
$$
因为测试函数具有紧支撑。因此分布导数为 $\delta_0$。改变 $H$ 在一个点的值不改变 Lebesgue 积分，故不改变这一分布及其导数。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

$|x|$ 在零点连续，故跳跃系数是零；两侧的经典导数分别为 $-1,1$。因此 $DT_f=T_{\operatorname{sgn}}$。再求导时，$\operatorname{sgn}$ 在两侧的经典导数为零，而在零点由 $-1$ 跳至 $1$，故 $D^2T_f=2\delta_0$。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

在第一个分割点 $0$ 的跳跃量为正一，在第二个分割点 $1$ 的跳跃量为负一，故 $DT_f=\delta_0-\delta_1$，$D^2T_f=\delta'_0-\delta'_1$。后一分布在 $\varphi$ 上的取值是 $-\varphi'(0)+\varphi'(1)$。亦可直接计算 $\int_0^1\varphi''(x)\,dx$，所得符号一致。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

由定义，
$$
 (g\delta_a')(\varphi)=-(g\varphi)'(a)
             =-g(a)\varphi'(a)-g'(a)\varphi(a).
$$
第一项来自 $g(a)\delta_a'$，第二项来自 $-g'(a)\delta_a$。所以 $x\delta'_0=-\delta_0$，因为乘积涉及乘子在零点的导数值 $1$，而不只涉及函数值 $0$。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

令 $x=a+\varepsilon t$，差化为 $\int\rho(t)(\varphi(a+\varepsilon t)-\varphi(a))dt$。由微积分基本定理沿实变量的积分估计（对复值测试函数也适用），其绝对值不超过
$$
              \varepsilon\|\varphi'\|_\infty\int |t|\rho(t)\,dt .
$$
若 $\rho$ 偶，$\int t\rho(t)dt=0$，故测试函数 Taylor 展开中的一次项积分为零。由 Taylor 公式的二阶余项估计，所得上界为 $\varepsilon^2\|\varphi''\|_\infty\int t^2\rho(t)dt/2$。

</div>

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

上界 $|\delta_0^{(m)}(\varphi)|\le\|\varphi^{(m)}\|_\infty$ 由定义直接得到。对 $m\ge1$，选紧支撑光滑 $\psi$ 使 $\psi^{(m)}(0)=1$，并取 $\varphi_\varepsilon(x)=\varepsilon^m\psi(x/\varepsilon)$。当 $\varepsilon$ 充分小时，测试函数的支撑包含于给定区间。对 $j<m$，$\|\varphi_\varepsilon^{(j)}\|_\infty=\varepsilon^{m-j}\|\psi^{(j)}\|_\infty\to0$；但 $\varphi_\varepsilon^{(m)}(0)$ 恒等于一。故不可能仅以第 $0$ 到第 $m-1$ 阶范数控制。$m=0$ 时即为最小非负阶。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

取 $\chi_-$ 在 $-1$ 附近等于一且支撑避开 $1$，取 $\chi_+$ 在 $1$ 附近等于一且支撑避开 $-1$，并要求二者的支撑互不相交。则 $\chi_-T$ 的支撑包含于 $-1$，$\chi_+T$ 只可能支撑在 $1$。对任意测试函数，$(1-\chi_--\chi_+)\varphi$ 在两点各自的一个邻域内恒为零，所以
$$
                         T=\chi_-T+\chi_+T .
$$
分别对两个加数应用定理 76.2（必要时先作平移），即得分别支撑于两点的 Dirac 分布及其导数的有限和。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

$\delta_0^{(m)}*\rho_\varepsilon$ 在 $x$ 处的取值等于 $(-1)^m$ 乘以测试函数 $y\mapsto\rho_\varepsilon(x-y)$ 在 $y=0$ 的 $m$ 阶导数。后一个导数是 $(-1)^m\rho_\varepsilon^{(m)}(x)$，其符号因子源于 $x-y$ 对 $y$ 的微分。两个符号因子相消，故结果为 $\rho_\varepsilon^{(m)}(x)$。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

作代换 $t=x-y$，
$$
     (H*\rho_\varepsilon)(x)=\int_0^\infty\rho_\varepsilon(x-y)\,dy
                       =\int_{-\infty}^x\rho_\varepsilon(t)\,dt.
$$
所以导数为 $\rho_\varepsilon(x)\ge0$，函数光滑且非减。由偶性及归一化条件知原点取值为二分之一。因为每个正则化函数连续，若其在包含零点的某个邻域上一致收敛，则极限函数连续；阶跃在零点不连续，无论如何规定其在原点的函数值，都不可能是这样的一致极限。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

对 $k\ge1$，由乘积法则得 $(x\varphi)^{(k)}(0)=k\varphi^{(k-1)}(0)$。故 $x\delta_0^{(k)}=-k\delta_0^{(k-1)}$，而 $x\delta_0=0$。写 $T=\sum_{k=0}^m c_k\delta_0^{(k)}$，则 $xT=-\sum_{k=1}^m k c_k\delta_0^{(k-1)}$。由定理 76.2 的唯一性知这些分布线性无关，所以 $xT=0$ 迫使所有 $k\ge1$ 的 $c_k$ 为零，故 $c_0\delta_0$。

</div>

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

高斯的任意阶导数都是多项式乘高斯，再乘以任意固定多项式仍有界，所以 $\varphi\in\mathcal S$。由 $\varphi'=-x\varphi$，
$$
          i\xi\widehat\varphi=\widehat{\varphi'}
              =-\widehat{x\varphi}=-i(\widehat\varphi)'.
$$
即 $(\widehat\varphi)'=-\xi\widehat\varphi$，故 $\widehat\varphi(\xi)=C e^{-\xi^2/2}$。由高斯积分得 $C=\widehat\varphi(0)=\sqrt{2\pi}$。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

由点质量与微分公式，
$$
                 \widehat{\delta_a^{(k)}}(\xi)=(i\xi)^k e^{-ia\xi}.
$$
若直接按分布配对定义，所得取值为 $(-1)^k(\widehat\varphi)^{(k)}(a)$，而对核求导得到 $(-i\xi)^k$，两个符号因子的乘积为 $(i\xi)^k$。另一方面，
$$
 \widehat{e^{iax}}(\varphi)=\int e^{iax}\widehat\varphi(x)\,dx
                          =2\pi\varphi(a),
$$
最后一个等式由 Fourier 反演公式得到。因此 $\widehat{e^{iax}}=2\pi\delta_a$。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

对 $H_\varepsilon$ 直接积分得 $(\varepsilon+i\xi)^{-1}=(\varepsilon-i\xi)/(\varepsilon^2+\xi^2)$，且 $H_\varepsilon\to H$ 按 Schwartz 测试成立，这是由 $|H_\varepsilon|\le1$ 与测试可积跟出的支配收敛。实部为 $\pi$ 倍的单位质量 Poisson 核：换元 $\xi=\varepsilon t$ 后的测试积分是 $\int_{\mathbb R}\varphi(\varepsilon t)/(1+t^2)\,dt$，由支配收敛极限为 $\pi\varphi(0)$。因此它趋于 $\pi\delta_0$。对于 $\xi/(\xi^2+\varepsilon^2)$ 的配对，在对称小区间减去测试值 $\varphi(0)$，所减部分因核为奇函数而积为零。剩余测试值在零附近为 $O(|\xi|)$，所得核乘积有可积的统一界；远离零可直接取极限。故这一项趋于 $\operatorname{pv}(1/\xi)$，乘上原来的 $-i$ 得结论。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

由 $\widehat{1}=2\pi\delta_0$，每作一次 $x$ 的乘法即在变换后施加算子 $iD_\xi$。因此
$$
                    \widehat{x^m}=2\pi i^m\delta_0^{(m)}.
$$
求频率导数得到 $2\pi i^m\delta_0^{(m+1)}$，再乘以 $i$ 得 $2\pi i^{m+1}\delta_0^{(m+1)}$，与 $\widehat{x^{m+1}}$ 的公式一致。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

对任何固定 $j,k$，$\varphi_n(x)=e^{-bn}\psi(x-n)$ 的支撑为原函数支撑向 $n$ 平移所得，而 $p_{j,k}(\varphi_n)$ 由 $e^{-bn}(1+n)^j$ 的常数倍控制，故趋零。可是
$$
                  \int e^{bx}\varphi_n(x)\,dx
                      =\int e^{bt}\psi(t)\,dt>0
$$
与 $n$ 无关。若存在缓增延拓，由于各 $\varphi_n$ 均具有紧支撑，该延拓在这些函数上的取值必须等于上述非零常数，这与 Schwartz 拓扑下的连续性矛盾。

</div>

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

$K_2=H e^{-2x}$ 在零点的跳跃为一，分段导数为 $-2K_2$，故 $(D+2)K_2=\delta_0$。由积分计算得 $\|K_2\|_1=\int_0^\infty e^{-2x}dx=1/2$，以及
$$
              \widehat K_2(\xi)=\int_0^\infty e^{-(2+i\xi)x}\,dx
                              =\frac1{2+i\xi}.
$$
这与分布等式变换后的 $(2+i\xi)\widehat K_2=1$ 一致。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

平移基本解得 $u(x)=G_m(x-a)$，因常系数算子与平移交换，$(m^2-D^2)u=\delta_a$。变换时用 $y=x-a$，指数核产生因子 $e^{-ia\xi}$，所以
$$
                \widehat u(\xi)=\frac{e^{-ia\xi}}{m^2+\xi^2}.
$$
由乘子的非消失性及其倒数的乘子性质，齐次缓增解为零，故此解唯一。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

固定 $A>0$ 并取 $R>A$。若 $|x|\le R-A$ 且 $|t|\le A$，则 $|x-t|\le R$，因而 $f_R(x-t)=1$。由 $G_m\ge0$ 及 $f_R\ge0$ 得
$$
              (G_m*f_R)(x)\ge\int_{-A}^A G_m(t)\,dt.
$$
对 $p<\infty$，据此以输出范数的下界除以输入范数的上界 $(2R+2)^{1/p}$，所得范数比值不小于
$$
       \left(\frac{2(R-A)}{2R+2}\right)^{1/p}
                     \int_{-A}^A G_m(t)\,dt.
$$
先令 $R\to\infty$，上述下界趋于 $\int_{-A}^A G_m(t)\,dt$。再令 $A\to\infty$，该积分趋于 $m^{-2}$，故任何统一估计常数均不得小于 $m^{-2}$。当 $p=\infty$ 时，$\|f_R\|_\infty=1$，而在正长度区间 $[-R+A,R-A]$ 上同样成立逐点下界，故本质上确界满足同一极限下界。结合式（78.5），对每个 $1\le p\le\infty$，常数 $m^{-2}$ 即为最佳常数。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

$DH=\delta_0$，故第一式的全体解是 $u=H+c$，这是由于齐次分布解恰为常数分布。在负半轴取零要求 $c=0$。第二式的一个特解为 $u=-|x|/2$，全体解为
$$
                   u=-|x|/2+a x+b .
$$
在 $x<0$，这个函数为 $(1/2+a)x+b$，故负半轴取零要求 $a=-1/2$、$b=0$；此时 $u=-\max(x,0)$。附加的负半轴消失条件唯一确定了相应的齐次项。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

常系数微分与 $D$ 交换，故 $u=DG_m$ 为具有相应源项导数的解。$G_m$ 连续，所以它的一阶分布导数仅由分段函数
$$
                    u(x)=-\tfrac12\operatorname{sgn}(x)e^{-m|x|}
$$
给出；其 Fourier 变换为 $i\xi/(m^2+\xi^2)$。左、右极限是 $1/2,-1/2$，因此 $u$ 具有跳跃量 $-1$ 的跳跃，而基本解 $G_m$ 在原点连续。唯一性仍由相应 Fourier 乘子的可除性得到。

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

由残差递推得 $\|y_k\|\le3^{-k}\|y\|$，并且 $y-A S_m(y)=y_m$。所以输出残差范数不超过 $3^{-m}\|y\|$。右逆级数的尾项满足

$$
\|S(y)-S_m(y)\|
\le 2\|y\|\sum_{k=m}^\infty3^{-k}
=3^{1-m}\|y\|.
$$

注意级数尾和属于定义域，而剩余残差属于目标空间，故两种估计分别在不同空间中成立。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

实空间中取 $\widetilde S(y)=(S(y)-S(-y))/2$。施加线性算子 $A$ 后得到 $y$，由正齐次性及奇对称性知其具有所有实标量的齐次性。复空间中可取

$$
\widetilde S(y)=\frac1{2\pi}\int_0^{2\pi}e^{-it}S(e^{it}y)\,dt .
$$

因被积映射关于 $t$ 连续且 $X$ 完备，其 Banach 空间值 Riemann 积分存在。有界线性算子 $A$ 可与积分交换，而 $A(e^{-it}S(e^{it}y))=y$，故新映射仍为右逆。由变量代换及 $2\pi$ 周期性得 $\widetilde S(e^{i\varphi}y)=e^{i\varphi}\widetilde S(y)$；结合正齐次性知其关于复标量齐次（零标量直接成立）。若原映射范数上界为 $M\|y\|$，则两个平均构造所得新映射范数亦至多为 $M\|y\|$。为证复情形连续，若 $y_j\to y$，则 $K=\{y\}\cup\{y_j:j\ge1\}$ 紧，单位圆与 $K$ 的乘积的连续像 $\{e^{it}z:z\in K,\ 0\le t\le 2\pi\}$ 亦紧；$S$ 在该集上一致连续，且 $\|e^{it}y_j-e^{it}y\|=\|y_j-y\|\to0$ 对所有 $t$ 一致，故积分所得映射连续。实情形的连续性由两个连续映射作线性组合得到。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

取球面上的有限 $\delta/2$ 网，并令权函数为 $(\delta-\|u-u_j\|)_+$。至少一个权重不小于 $\delta/2$，故分母统一有正下界。各权函数为 Lipschitz 函数，分子是有限个权函数乘固定向量的和，故分子、分母均 Lipschitz，且分子有界；由商的差值估计知 $V$ 在球面上 Lipschitz。记其 Lipschitz 常数为 $L$、原范数界为 $C$，并注意相应近似误差仍至多 $\delta$。任取非零 $y=ru,z=sv$，不妨假设 $r\le s$，则

$$
\|rV(u)-sV(v)\|\le rL\|u-v\|+C(s-r)
\le (2L+C)\|y-z\|.
$$

其中利用 $s-r\le\|y-z\|$ 与 $r\|u-v\|\le\|y-z\|+(s-r)$。当任一点为零时，直接由原范数估计得相应结论。这得到的是近似提举的 Lipschitz 性，并不表明残差映射对于任意两点的距离均具有压缩性。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

由 $A S=I_Y$ 与 $A$ 的有界线性性，对复合求导得 $A DS(y)=I_Y$，故 $DS(y)$ 是所需的有界线性右逆。若 $S$ 正齐次且在零点可微，则 $S(0)=0$，对固定 $v$ 与 $t\downarrow0$，

$$
S(v)=S(tv)/t=DS(0)v+o(1).
$$

取极限便得到 $S(v)=DS(0)v$。此时在零点可微不只是为方程找到了一个线性化，而是迫使原右逆本身就是那个线性映射。若复空间只按实空间讨论可微性，则上述等式仅迫使 $S$ 实线性；但一个实线性右逆 $L$ 也能给出复线性右逆 $y\mapsto(Ly-iL(iy))/2$。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

取 $y\ne0$ 的任意原像 $x_0$。在 $\ker A$ 中选 $z$ 使 $\|x_0-z\|\le\operatorname{dist}(x_0,\ker A)+\epsilon\|y\|$，其存在性由下确界的定义保证。则 $x=x_0-z$ 仍为原像且 $\|x\|\le(c+\epsilon)\|y\|$。反之，若对每个 $y$ 可选取原像 $S(y)$ 并满足 $\|S(y)\|\le c\|y\|$，则 $x-S(Ax)\in\ker A$，所以 $\operatorname{dist}(x,\ker A)\le\|x-(x-S(Ax))\|=\|S(Ax)\|\le c\|Ax\|$。上述推导无需 $S$ 连续或线性。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

核 $K$ 是闭子空间，正交分解 $X=K\oplus K^\perp$。在纤维 $x_0+K$ 中，正交补分量 $x_\perp$ 不变，且 $\|x_\perp+z\|^2=\|x_\perp\|^2+\|z\|^2$，所以唯一最小值在 $z=0$。因此原像的最小范数选择映射为 $A|_{K^\perp}$ 的逆；这个限制在两个 Banach 空间之间是有界线性双射，由有界逆定理知其逆亦连续线性。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

在非零的有限维 $Y$ 中取基 $v_1,\ldots,v_d$，分别取 $x_i$ 使 $Ax_i=v_i$，令 $S(\sum c_i v_i)=\sum c_i x_i$。这是线性右逆；由有限维坐标泛函的连续性得 $\sum |c_i|\le C\|\sum c_i v_i\|$，故它有界。$Y=\{0\}$ 时取零映射即可。对无限 Schauder 基，各坐标泛函连续，但不意味着系数绝对可和；任意选原像后，对应的原像线性组合序列未必收敛，也未必得到统一算子范数界。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

因 $\|A\|=1$，任何提举都有 $\|a\|_1\ge\|y\|_2$。另一方面，在递归逼近过程中可将 $1/2$ 替换为任何 $\delta\in(0,1)$，得到 $\|a\|_1\le\|y\|_2/(1-\delta)$；令 $\delta\downarrow0$ 即得下确界的精确值。若非零 $y$ 的单位方向 $v$ 不等于任一 $\pm u_j$，则对每个非零 $a_j$ 都有 $a_j\langle u_j,v\rangle<|a_j|$。对各项求和（绝对收敛，且至少一个项严格）得到 $\|Aa\|_2=\langle y,v\rangle<\|a\|_1$。所以该纤维的范数下确界不能达到。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

对 $z\in K$，$A(x+z)=Ax$，故 $R(x+z)=x+z-S(Ax)=R(x)+z$。若 $S$ 线性，$R=I-SA$ 为线性映射。反之，若 $R$ 线性，则 $S(Ax)=(I-R)x$ 线性依赖于 $x$；对任意两个 $y$ 选原像，由 $A$ 的满射性可验证加法和标量乘法，故知 $S$ 线性。$S$ 的连续性此时使它是有界线性右逆。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

若 $S$ 在某点 $y$ Fréchet 可微，对 $AS=I$ 求导便有 $A DS(y)=I$。从而得到一个有界线性右逆，这与 Schur 性质给出的反例矛盾。故任一连续右逆均处处不可 Fréchet 微分。上一章的构造只依赖连续近似提举和残差的几何衰减，不使用导数，故此不可微结论不与连续右逆的存在性相矛盾。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

$M$ 是前两个坐标的平面，$R$ 是 $\mathbb R^4$ 中前两个坐标的平面。在 $M$ 上，两个标准正交坐标方向的伸缩因子分别为二和一，故 $\gamma(T)=1$。最小范数原像映射为

$$
T^\dagger(y_1,y_2,y_3,y_4)=(y_1/2,y_2,0).
$$

于是 $TT^\dagger(y)=(y_1,y_2,0,0)$，$T^\dagger T(x)=(x_1,x_2,0)$，分别为相应的正交投影。最小残差为 $\sqrt{y_3^2+y_4^2}$。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

$N$ 是由 $(1,-1)$ 张成的直线，$M$ 是由 $(1,1)$ 张成的直线。$M$ 的单位向量可取 $(1,1)/\sqrt2$，其像范数为 $\sqrt2$，故 $\gamma(T)=\sqrt2$。将 $y$ 先投影为 $(y_1,0)$；在满足 $x_1+x_2=y_1$ 的原像中，唯一与核垂直的解为 $(y_1/2,y_1/2)$。通过直接最小化可得同一结果，因为 $x_1^2+x_2^2=\frac12[(x_1+x_2)^2+(x_1-x_2)^2]$，后一平方项在两坐标相等时为零。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

计算内积得 $(T^*y)_j=y_{j+1}$，所以伴随是左移。右移是等距映射，$\gamma(T)=1$；左移限制在由 $e_1$ 张成的核的正交补上亦为等距映射，$\gamma(T^*)=1$。右移的值域是首坐标为零的闭超平面，并不满射。先将目标向量的首坐标置零，再施加左移，所得算子为 $T^\dagger$；由于左移算子不依赖首坐标，这里 $T^\dagger=T^*$。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

若存在精确解，坐标只能是 $x_n=n^{\alpha-p}$。它属于 $\ell^2$ 当且仅当 $2(p-\alpha)>1$，即 $p>\alpha+1/2$。有限支撑向量均属于值域，所以值域稠密；对给定 $y$，$y$ 的截断均存在有限支撑原像，故残差下确界恒为零。当 $p\le\alpha+1/2$，精确解并不存在，零残差不能达到；临界等号情形对应于发散的调和级数。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

在单射情形，$M=H$，于是对任意 $x$，

$$
\|(T+E)x\|\ge(\gamma(T)-\|E\|)\|x\|.
$$

右端系数严格为正，故算子单射且值域闭。作为反例，取投影 $T(x_1,x_2,\ldots)=(x_1,0,\ldots)$；它的值域是一维闭空间。给定 $\epsilon>0$，令 $E e_1=0$、$E e_n=(\epsilon/n)e_n$（$n\ge2$），则 $\|E\|=\epsilon/2$。$T+E$ 单射，但 $\|(T+E)e_n\|=\epsilon/n\to0$，故不具有严格正的约化最小模，值域不闭。该例表明核方向上的任意小扰动仍可能破坏闭值域性质。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

右移是等距的，满足第一条且最佳 $\beta=1$。但 $e_1$ 与所有右移的像正交，伴随算子的核非零，因而不满射。左移的伴随是右移且单射，所以第二条成立；左移本身将 $e_1$ 映为零，第一条失败，故不具有单射性。然而左移为满射，说明值域稠密性不能单独保证输入端具有严格正的统一范数下界。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

展开平方得 $\|Lx\|^2=(1+q^2)\|x\|^2$，所以第一条的最佳常数是 $\sqrt{1+q^2}$。矩阵的行列式为 $1+q^2>0$，因此 $L$ 可逆，也没有非零测试向量与全部像正交。当 $q\ne0$ 时矩阵非对称，但两个适定性条件均成立；解的范数等于 $\|f\|/\sqrt{1+q^2}$。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

由约束方程得 $x_1=g$。因为 $B^*\lambda=(\lambda,0)$，由第一式得 $\lambda=f_1$、$a x_2=f_2$，所以

$$
x=(g,f_2/a),\qquad \lambda=f_1 .
$$

核 $Z$ 为第二坐标轴，相应强制性常数可取 $\alpha=a$；由 $\|B^*y\|=|y|$ 得 $\beta=1$。第一坐标方向不属于核，$A$ 在此方向上为零，但不影响混合方程的存在唯一性。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

$B^*=B$，各个对角元非零故其核为零子空间；但 $\|B^*e_n\|=1/n\to0$，不存在 $\beta>0$。取 $g=(1/n)_{n\ge1}\in\ell^2$，若 $Bx=g$ 则必有所有 $x_n=1$，故不属于 $\ell^2$。所以无论 $f$ 是什么，混合方程无解。该例的无解源于约束方程不可解，与 $A$ 的强制性无关。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

应用[第六章定理 6.7](06_riesz_representation_for_hilbert_spaces.md)于型 $\langle Au,v\rangle$，全空间强制性保证存在有界逆算子 $A^{-1}$。因 $X\ne\{0\}$ 且 $\alpha>0$，有 $\|A\|>0$。将 $x=A^{-1}(f-B^*\lambda)$ 代入约束，得到

$$
BA^{-1}B^*\lambda=BA^{-1}f-g .
$$

对任意 $y$ 令 $v=A^{-1}B^*y$，则 $\|A\|\|v\|\ge\|B^*y\|\ge\beta\|y\|$。因此

$$
\operatorname{Re}\langle BA^{-1}B^*y,y\rangle
=\operatorname{Re}\langle v,B^*y\rangle
=\operatorname{Re}\langle Av,v\rangle
\ge\frac{\alpha\beta^2}{\|A\|^2}\|y\|^2 .
$$

只在 $Z$ 上强制时不能保证 $A^{-1}$ 存在，因而需要正文中通过约束的右逆构造特解并将第一式压缩至 $Z$ 的方法。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

当 $\delta\le1$ 时，若 $x_*<1$，取 $y=1$ 就有 $F(y)-F(x_*)=d(y,x_*)\ge\delta d(y,x_*)$，违反严格不等式。$x_*=1$ 则对每个 $y<1$ 有 $F(y)-F(1)<0$，故满足。若 $\delta>1$，任意 $x_*,y$ 且 $y\ne x_*$ 都有 $F(y)-F(x_*)\le|y-x_*|<\delta|y-x_*|$，故全区间均为满足条件的点。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

对任何 $x_*\in[0,1)$，取 $y=(1+x_*)/2$，则 $y>x_*$ 且 $F(y)-F(x_*)=d(y,x_*)$，因此不可能小于 $\delta d(y,x_*)$。此处不是上半连续性失败，$F$ 是连续的；失败是闭集套中的近似最大序列可能收敛到度量空间外。例如从 $x_0=0$ 开始取 $x_{n+1}=1-2^{-(n+2)}$，其每一步满足资格条件，又足够接近上确界，但极限 $1$ 不在 $M$。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

条件为 $at\le\delta t$ 对所有 $t\ge0$，等价于 $a\le\delta$。取 $h(u,v)=\max(a,0)u$，则 $h\ge f$ 在 $D$ 上成立，且 $\|h\|=\max(a,0)\le\delta$。若 $a\le0$ 则零范数已是最小；若 $a>0$，任何合格的 $h$ 在 $(1,0)$ 的值至少是 $a$，范数因而至少是 $a$。系数 $b$ 不受限制，因为该凸锥包含于横坐标轴。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

令 $g_n(x)=f(x)+2^{-n}x_n$。不等式 $|x_n|\le\|x\|_1$ 与在 $e_n$ 取等给出所求距离；各系数都在 $(0,1]$，所以 $\|g_n\|\le1$ 且 $g_n(e_n)=1$。若 $\|x\|_1\le1$ 且 $g_n(x)=1$，先由 $1=g_n(x)\le\|x\|_1\le1$ 知 $\|x\|_1=1$，再有

$$
g_n(x)\le\sum_j c_j|x_j|\le\sum_j |x_j|,\qquad
c_n=1,\ c_j=1-2^{-j}\ (j\ne n)
$$

两个不等式均须取等。第二个等号成立意味着所有 $j\ne n$ 都有 $x_j=0$；第一个等号成立要求 $x_n\ge0$，故 $x=e_n$。若考察泛函取值的绝对值达到范数的点，$-e_n$ 也是取等点。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

指数函数 $e^{-u}$ 连续且凸，其上图集 $C$ 闭且凸。因为 $v\ge e^{-u}>0$，$f<0$；沿边界 $(u,e^{-u})$，当 $u\to+\infty$，泛函值趋于 $0$，故上确界为零且不达到。固定 $u$ 时，$g$ 在 $v=e^{-u}$ 最大，所得一元函数的导数为 $e^{-u}-\lambda$，在 $u=-\log\lambda$ 左侧为正、右侧为负。唯一最大点是 $(-\log\lambda,\lambda)$，最大值为 $\lambda\log\lambda-\lambda$。泛函之差为 $-\lambda u$，其欧氏范数为 $\lambda$。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

令 $\delta=r/2$。它在 $(0,1)$。直接对 $C=B_X$ 应用第83章的定量支撑泛函结论（本题允许 $s=2$，无需 84.1 的严格小缺口假设），得 $y\in B_X$ 与 $\tilde g$，使 $\tilde g(y)=\|\tilde g\|$、$\|\tilde g-f\|\le\delta$、$\|y-x\|\le s/\delta$。因为 $\delta<1$，$\tilde g\ne0$，归一化为 $g=\tilde g/\|\tilde g\|$ 得 $g(y)=\|y\|=\|g\|=1$。与84.1相同的归一化估计给出 $\|g-f\|\le2\delta=r$ 和 $\|y-x\|\le s/\delta=2s/r$。一般的加权上界为 $As/\delta$ 和 $2B\delta$。若 $s>0$ 且 $\delta=\sqrt{As/(2B)}<1$，等化两数得到共同上界 $\sqrt{2ABs}$。若平衡参数不小于一，这一步不能保证扰动泛函非零，仍可用任意 $0<\delta<1$ 的不对称估计。若 $s=0$，原来的 $x,f$ 已经取等，不必平衡。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

对单位 $y$，两距离平方的最大值是 $2-2\min(\langle y,x\rangle,\langle y,v\rangle)$。两个实数的最小值不超过平均，且

$$
\min(\langle y,x\rangle,\langle y,v\rangle)
\le\langle y,(x+v)/2\rangle\le\|(x+v)/2\|.
$$

对 $y=u=(x+v)/\|x+v\|$，Cauchy–Schwarz 等号成立，而 $\langle x+v,x\rangle=\langle x+v,v\rangle$ 保证第一处等号成立，因此该点达到最大化的下界。最小的最大距离为 $\sqrt{2-2\sqrt{(1+\langle x,v\rangle)/2}}$。此题条件排除了 $x=-v$；在该反向情形若空间至少二维可取与 $x$ 正交的单位向量得到最小值 $\sqrt2$（平均内积上界为零，故不能更小），而一维实空间仅有两个单位向量，最小值为 $2$。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

$g_1>0$ 时，等号成立要求 $y_1=1$。$g_1<0$ 则要求 $y_1=-1$，从而 $\|y-x\|_\infty\ge 2-2a>2a$，矛盾。因此只可能有 $g_1=0$，此时 $g_2=\pm1$。若 $g_2=-1$，对偶距离为 $a+(2-a)=2>2a$，亦矛盾。因此 $g=(0,1)$，取等要求 $y_2=1$。

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

由于 $f(iz)=if(z)$，有 $H(iz)=-\operatorname{Im}f(z)$。代入给出 $H_{\mathbb C}(z)=\operatorname{Re}f(z)+i\operatorname{Im}f(z)=f(z)$。例如在 $X=\mathbb C$ 中令 $f(z)=z$ 与 $x=i$，则 $|f(x)|=1$，却有 $f(x)=i$。若要求两种距离均为零，必有 $g=f$、$y=x$，此时 $g(y)$ 并不等于 $1$。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

上界 $\|f\|\le1$ 由积分的绝对值估计得到；对 $w_n$ 有 $\|w_n\|_1=1$ 且

$$
f(w_n)=n\int_0^{1/n}(1-t)\,dt=1-\frac1{2n},
$$

故 $\|f\|=1$，缺口为 $1/(2n)$。另一方面，非零 $w$ 满足 $\int_0^1 t|w(t)|\,dt>0$，因为 $t>0$ 几乎处处，故 $|f(w)|<\|w\|_1$。将乘子 $1-t$ 在 $[0,1/n]$ 上改为 $1$，其余处保持不变，即得 $g_n$，显然 $\|g_n\|=g_n(w_n)=1$。差乘子为 $t\mathbf1_{[0,1/n]}$，给出 $\|g_n-f\|\le1/n$；取端点 $1/n$ 左侧长度任意小的区间上的归一化指示函数作为测试向量，得到反向不等式。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

两个权为 $b_0(y)=(2/3-y)_+$、$b_1(y)=(2/3-(1-y))_+$，故 $P_\varepsilon(y)=b_1(y)/(b_0(y)+b_1(y))$。在 $y=1/2$ 时两个权重相等，映射值为 $1/2$；在 $y=1/6$ 时 $b_1=0$、$b_0=1/2$，映射值为 $0$。故所得映射并非恒等映射，但其与恒等映射的距离在所有点均小于 $\varepsilon$。

</div>

<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

当 $\|f\|_\infty\le2$ 时，$|\int_0^1f|\le2$，因此 $\|Tf\|_\infty\le2$。该闭球非空、闭且凸，$T$ 连续且像包含于由函数 $t\mapsto t$ 张成的一维子空间中的有界集，所以相对紧。若 $Tf=f$，必有 $f(t)=a t$，其中 $a=1+\frac12\int_0^1a s\,ds=1+a/4$。解得 $a=4/3$，相应函数属于所给闭球，直接代入可知它为唯一不动点。

</div>

<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

坐标右移是等距线性算子，新增的首坐标 $\sqrt{1-\|x\|_2^2}$ 在闭球上连续，故 $T$ 连续。任一像向量的范数平方为 $1-\|x\|_2^2+\|x\|_2^2=1$。若为不动点，则 $x_{j+1}=x_j$ 对每个 $j$，由平方可和性知该常数只能为零，与范数一矛盾。$Te_n=e_{n+1}$，因此 $n\ne m$ 时 $\|Te_n-Te_m\|_2=\sqrt2$；所得像向量列无 Cauchy 子列，故像不相对紧。

</div>

<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

任给 $\varepsilon>0$，取 $K$ 的有限 $\varepsilon$ 网 $y_1,\ldots,y_m$。若 $x=\sum_i a_ix_i$ 是任意有限凸组合（$x_i\in K$，$a_i\ge0$、$\sum_i a_i=1$），将各向量分别替换为距 $x_i$ 小于 $\varepsilon$ 的网点 $\tilde x_i$。则

$$
\left\|x-\sum_i a_i\tilde x_i\right\|
\le\sum_i a_i\|x_i-\tilde x_i\|<\varepsilon.
$$

有限维紧凸包 $\operatorname{conv}\{y_j\}$ 可用有限个半径 $\varepsilon$ 的球覆盖。任取原凸包中的点，先由以上不等式在该有限凸包中找到距离小于 $\varepsilon$ 的点，再找到相应网点，故原凸包具有有限 $2\varepsilon$ 网。其闭包具有同一组中心的有限 $3\varepsilon$ 网（由任一点可在原凸包中取距离小于 $\varepsilon$ 的点）；因 $\varepsilon>0$ 任意，闭包全有界。又该闭包为 Banach 空间的闭子集，因而完备，由全有界且完备空间紧的定理得结论。若 $K=\varnothing$，闭凸包为空集，亦紧。

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

单位圆非空且闭，且为紧集，映射线性连续，并将单位圆映为自身，所以像也紧。不满足的假设为凸性；两个互为相反向量的单位向量中点为原点，不在圆上。不动点等式为 $x_1=-x_2$ 与 $x_2=x_1$，只可能有原点，但原点不属于单位圆。

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

若 $x=\lambda Tx$ 且 $0\le\lambda\le1$，就有 $\|x\|=\lambda\|Tx\|\le M$，所以中间解集有界。本例亦可直接应用 Schauder 定理：$T$ 把闭球 $B_M$ 映入 $B_M$，而像相对紧，故 Schauder 定理给出不动点。若 $M=0$，$T$ 恒为零，结论同样成立。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

方程 $x=\lambda(2x)$ 等价于 $(1-2\lambda)x=0$。当 $\lambda=1/2$ 时所有实数都满足，所以 $\mathcal S=\mathbb R$。原方程 $x=Tx$ 则只有 $x=0$。这说明 Schaefer 的有界条件是存在不动点的充分而非必要条件；该条件不成立并不蕴涵无解。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

$-u''=H$、结合零边界条件得 $u(t)=H t(1-t)/2$。最大值在 $t=1/2$，等于 $H/8$，因此在包含 $g=0$ 与正恒定源项的这一问题族中，统一估计中的系数 $1/8$ 已不能缩小。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

对 $t,s\in[a,b]$，

$$
G_{a,b}(t,s)=\frac{(\min(t,s)-a)(b-\max(t,s))}{b-a}.
$$

该式由 $[0,1]$ 上的 Green 核经变量伸缩得到；也可直接验证它关于 $t$ 连续、在 $t=s$ 的两侧一阶导数之差为 $-1$ 且在两端为零。核的 $s$ 积分是 $(t-a)(b-t)/2$，且 $G_{a,b}\ge0$，故 $\|Bq\|_\infty\le L^2\|q\|_\infty/8$，对 $q\equiv1$ 等号成立，所以 $\|B\|=L^2/8$。对满足中间方程 $u=\lambda Tu$ 的解，仍有 $-u''+\lambda g(u)=\lambda h$ 及两端为零，记 $H=\|h\|_\infty$。将屏障函数改为 $w_\varepsilon=(H+\varepsilon)(t-a)(b-t)/2$，其二阶导数为 $-(H+\varepsilon)$，故逐字使用原比较论证及其对 $-u$ 的版本即得 $|u(t)|\le H(t-a)(b-t)/2$ 与先验范数界 $HL^2/8$。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

$g$ 连续，$u g(u)=u^2+u^4\ge0$，故由86.2–86.3知存在经典解。又 $g'(u)=1+3u^2>0$，故由86.4知该解唯一。若 $u$ 有负值，则因端点为零而在内点 $t_*$ 达到负的最小值，且 $u''(t_*)\ge0$。但 $g(u(t_*))<0$，所以 $h(t_*)=-u''(t_*)+g(u(t_*))<0$，与 $h\ge0$ 矛盾。上述结论为解的存在性、唯一性及非负性，但并未建立 $T$ 的收缩性或迭代收敛性。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

矩阵分别为

$$
P=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
Q=\begin{pmatrix}9/25&12/25\\12/25&16/25\end{pmatrix},\qquad
PQ=\begin{pmatrix}9/25&12/25\\0&0\end{pmatrix}.
$$

交集为零子空间，$c=3/5$。直接计算得 $(PQ)^n=(9/25)^{n-1}PQ$，故其范数为 $(9/25)^{n-1}\sqrt{(9/25)^2+(12/25)^2}=(3/5)^{2n-1}$。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

若 $M\subset N$，则 $K=M$、$R=P$，且 $QP=P$，取伴随得 $PQ=P$。因为 $M_0=0$，按约定 $c=0$，一次完整循环即等于交集投影。若 $M\ne0$，在原子空间中选取同一个共同单位向量，使原始内积模为一；该上确界来自保持不变的交集方向，因而不能刻画交替投影的收敛速度。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

若 $PQx=x$，则 $\|x\|=\|PQx\|\le\|Qx\|\le\|x\|$。正交投影取等意味着被投影的向量已在其像内，所以由第二个等号成立得 $Qx=x$，再用 $PQx=x$ 得 $Px=x$。故 $x\in M\cap N$；反之，交集中的每个向量均被两个正交投影保持，故为固定点。整个证明只用正交投影的 Pythagoras 恒等式。

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

因为 $P,Q,R$ 自伴，有 $(QP)^n-R=((PQ)^n-R)^*$，算子与伴随的范数相同，故误差的算子范数仍为 $c^{2n-1}$。为证明强收敛，可交换 $M,N$ 的角色并重复87.2的论证：正自伴算子 $QPQ$ 的固定点仍是交集，其幂强收敛到 $R$，且 $(QP)^n=(QPQ)^{n-1}QP$，故 $(QP)^n x\to Rx$。此处使用的是关于两个子空间的对称论证，而非一般地由强收敛推出伴随算子的强收敛。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

初值若为 $x=a e_1$，则 $\langle x,v\rangle=a\cos\theta$，而 87.4 给 $(PQ)^n x=a\cos^{2n}\theta\,e_1$。范数缩小因子就是 $\cos^{2n}\theta$；一般最坏初值是 $v\in N$，它与 $M$ 不一定重合。限制初值属于 $M$ 是更小的搜索范围，所以最坏因子不超过全空间的最坏因子（当 $0<\theta<\pi/2$ 时严格更小，正交时两者都为零），与全空间算子范数不矛盾。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

88.1 给 $\|u\|^2=\|m+n\|^2\ge(1-c)(\|m\|^2+\|n\|^2)$，从而

$$
\|m\|^2+\|n\|^2\le\frac{\|u\|^2}{1-c}.
$$

由两个约化子空间的交集为零知分解唯一；对两组分解的差应用同一不等式，于是它们的分量直和范数距离不超过 $(1-c)^{-1/2}$ 倍和向量距离。故相应分解映射为一致 Lipschitz 连续的映射。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

第 $j$ 块的竖直向量 $(0,1/j)$ 可以写为 $a_j e_1+b_j v_j$，其中 $b_j=1/(j\sin(1/j))$、$a_j=-b_j\cos(1/j)$。有限个块的这些系数可组成有限支撑序列，故每个截断属于 $M+N$。若原向量亦属于代数和，则按逐块分解的唯一性，系数族 $b_j$ 必须平方可和；但 $\sin(1/j)\le1/j$ 使 $b_j\ge1$ 对所有 $j$，矛盾。截断误差的范数平方为 $\sum_{j>J}1/j^2\to0$，从而证明该代数和不闭。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

因 $RP=R$，有

$$
\|(I-Q)Px\|\le \|(I-Q)x\|+\|(I-Q)(Px-x)\|\le d_N+d_M.
$$

对属于 $M$ 的 $Px$，应用 88.2 得 $\|Px-Rx\|\le(d_N+d_M)/\sqrt{1-c^2}$。又因 $x-Px\perp M$，而 $Px-Rx\in M$，故

$$
\|x-Rx\|^2=\|x-Px\|^2+\|Px-Rx\|^2
\le d_M^2+\frac{(d_M+d_N)^2}{1-c^2}.
$$

左边就是给定点 $x$ 到交集的距离平方，即所求。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

设 $u_j$ 只在第 $j$ 块为单位水平向量，故 $\|u_j\|=1$，并且 $K=0$，得到 $d(u_j,K)=1$。到斜线的正交投影的范数为 $\cos(1/j)$，所以 $d(u_j,N)=\sqrt{1-\cos^2(1/j)}=\sin(1/j)\to0$。若存在有限常数 $C$ 使 $d(x,K)\le C d(x,N)$ 对 $x\in M$ 成立，代入上述向量得 $1\le C\sin(1/j)$ 对任意 $j$ 成立，取极限矛盾。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

若 $0<\theta\le\pi/2$，两线交集为零，$c=\cos\theta$。对水平单位向量，$d(e_1,K)=1$，$d(e_1,N)=\sin\theta$，故 $d(e_1,N)/\sqrt{1-c^2}=\sin\theta/\sin\theta=1$，等号成立。夹角可以趋零时，所取向量到交集的距离始终为一，而到另一子空间的距离可任意小，因此仅凭一个固定的残差阈值，不能得到对所有这类问题统一有效的距离阈值。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

**解答。** 若 $x\ne0$，令 $u=x/\|x\|$，便有

$$
x=\frac{1+\|x\|}{2}u+\frac{1-\|x\|}{2}(-u).
$$

若 $x=0$，可用任意单位向量及其相反向量以相等权重作凸组合。因光滑模量中被取上确界的函数对 $x$ 和 $y$ 分别凸，先应用此分解于 $x$、再应用于 $y$，所得上确界不超过仅取单位向量时的上确界。反向由单位球面包含于单位球得出。取单位向量 $x$ 与 $y=0$ 给目标值零，故 $\rho_X(t)\ge0$；对任意球内的 $x,y$，$\|x\pm ty\|\le1+t$，得 $\rho_X(t)\le t$。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

**解答。** 由 Hahn–Banach 范数表示得

$$
1+\rho_X(t)=\sup_{\substack{x,y\in B_X\\ f,g\in B_{X^*}}}
\operatorname{Re}\left(\frac{f+g}{2}(x)+t\frac{f-g}{2}(y)\right).
$$

交换各独立上确界的次序，先对 $x,y$ 取上确界，得到 $\sup_{f,g\in B_{X^*}}(\|(f+g)/2\|+t\|(f-g)/2\|)$。这里仅使用对偶范数由在原空间单位球上取上确界来定义的事实，而不要求原空间到双对偶空间的典范嵌入为满射。因此对任意给定泛函对令 $\varepsilon=\|f-g\|$ 即得上界 $1+\sup_\varepsilon(t\varepsilon/2-\delta_{X^*}(\varepsilon))$；反之对每个固定 $\varepsilon$ 取距离至少 $\varepsilon$ 的逼近凸模量下确界的泛函对即可。两边减一即得所求公式。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

**解答。** 平行四边形恒等式表明若 $x,y$ 属于单位闭球且距离至少 $\varepsilon$，则 $\|(x+y)/2\|^2+\|(x-y)/2\|^2\le1$，故中点范数至多 $\sqrt{1-\varepsilon^2/4}$。取两个单位向量 $u,v$ 满足实内积正交，令

$$
x=\sqrt{1-\varepsilon^2/4}\,u+(\varepsilon/2)v,\qquad
y=\sqrt{1-\varepsilon^2/4}\,u-(\varepsilon/2)v.
$$

两向量的范数均为一，距离恰为 $\varepsilon$，中点范数达到上述界，即得凸模量的精确表达式。对于光滑模量，再由 Cauchy–Schwarz 和平行四边形恒等式，

$$
\frac{\|x+ty\|+\|x-ty\|}{2}
\le\sqrt{\frac{\|x+ty\|^2+\|x-ty\|^2}{2}}
\le\sqrt{1+t^2}.
$$

取实内积正交的单位向量 $x=u,y=v$，两个范数均等于 $\sqrt{1+t^2}$，故该上界达到，光滑模量等于该值减一。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

**解答。** 设二次凸模量下界的常数 $c>0$。由对偶公式及扩大取值范围，

$$
\rho_{X^*}(t)\le\sup_{\varepsilon\ge0}(t\varepsilon/2-c\varepsilon^2)=\frac{t^2}{16c}.
$$

当 $t\ge0$ 时，二次函数在 $\varepsilon=t/(4c)$ 取得最大值，扩大取值范围所得上界对所有 $t\ge0$ 有效。反向若 $\rho_X(t)\le Ct^2$ 对所有 $t\ge0$ 成立，其中 $C>0$，则根据另一个对偶公式，$\delta_{X^*}(\varepsilon)\ge t\varepsilon/2-Ct^2$ 对每个 $t\ge0$ 成立。取 $t=\varepsilon/(4C)$ 得 $\delta_{X^*}(\varepsilon)\ge\varepsilon^2/(16C)$（$0\le\varepsilon\le2$）。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

**解答。** 在 $\ell^1_2$ 取 $x=(1,0),y=(0,1)$，两点的距离为二，中点的范数为一；在 $\ell^\infty_2$ 取 $x=(1,1),y=(1,-1)$，对应的距离亦为二，中点范数亦为一。因此两者的凸模量在 $0\le\varepsilon\le2$ 恒为零。这两个实空间互为等距对偶空间，故对任意 $t\ge0$，两个光滑模量都等于 $\sup_{0\le\varepsilon\le2}t\varepsilon/2=t$。它们既不一致凸也不一致光滑。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

**解答。** 若 $\|x\|=1$，$\|j_x\|=j_x(x)=1$，则 $\|x+h\|\ge1+\operatorname{Re}j_x(h)$，$\|x-h\|\ge1-\operatorname{Re}j_x(h)$。由定义知对称范数和不超过 $2+2\rho_X(\|h\|)$，减去后一不等式的右端即得

$$
0\le\|x+h\|-1-\operatorname{Re}j_x(h)\le2\rho_X(\|h\|).
$$

若 $z=rx,\ r=\|z\|>0$，将 $h/r$ 代入单位向量处的余项不等式，再乘 $r$，得到

$$
0\le \|z+h\|-\|z\|-\operatorname{Re}j_x(h)
\le2r\rho_X(\|h\|/r).
$$

一致光滑时该上界除以 $\|h\|$ 后趋于零，即为所需的 Fréchet 余项估计。

</div>

<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

**解答。** 若 $\operatorname{Re}j_1(h)=\operatorname{Re}j_2(h)$ 对所有 $h$ 成立，该等式对方向 $ih$ 亦成立。因复线性，$\operatorname{Re}j_k(ih)=-\operatorname{Im}j_k(h)$，故相应虚部亦相等，得到 $j_1=j_2$。单位向量处 90.1 的余项界表明每个支持泛函的实部均给出同一实 Fréchet 导数，因而满足此条件。若范数在原点存在实线性导数 $D$，对任一非零 $v$，由 $t\downarrow0$ 的单向差商得 $D(v)=\|v\|$ 及 $D(-v)=\|v\|$。线性性要求 $D(-v)=-D(v)$，矛盾。故范数在原点不可 Fréchet 微分。

</div>

<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

**解答。** 对单位向量 $v$，由90.1得

$$
\frac{\|x+tv\|-1-2\rho_X(t)}{t}\le\operatorname{Re}j_x(v)
\le\frac{\|x+tv\|-1}{t}.
$$

对 $y$ 也有同样的差商估计。以 $x$ 处线性泛函的上界减去 $y$ 处线性泛函的下界，并用反三角不等式控制两个范数的差，即有 $\operatorname{Re}(j_x-j_y)(v)\le(d+2\rho_X(t))/t$。对所有单位 $v$ 取上确界等于泛函范数。若 $d>0$ 并取 $t=d^{1/q}$，则

$$
\|j_x-j_y\|\le(1+2C)d^{1-1/q}.
$$

$d=0$ 时两个支持泛函相同。该式给出显式的一致连续性估计；利用对偶凸模量还可改善幂次。

</div>

<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

**解答。** 设二次光滑模量界中的常数 $C>0$，且该界对 $t\ge0$ 成立。由上一章的对偶估计得 $\delta_{X^*}(e)\ge e^2/(16C)$，其中 $e\in[0,2]$。结合题设配对估计，得到

$$
\frac{e^2}{4C}\le ed,\qquad e=\|j_x-j_y\|,\quad d=\|x-y\|.
$$

若 $e>0$，得 $e\le4Cd$，$e=0$ 的情形亦成立。Hilbert 空间中 $\rho_H(t)=\sqrt{1+t^2}-1\le t^2/2$（实维数至少二时等式公式成立；任意 Hilbert 空间也有此上界），取 $C=1/2$ 得到一般估计 $e\le2d$。而 Hilbert 空间的 Riesz 等距同构直接给出精确关系 $e=d$，说明前述统一估计在 Hilbert 空间中并非最优。

</div>

<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

**解答。** 对 $t>0$，$x+tv=(1+t,1-t)$，因此范数为 $1+t$；$x-tv$ 由交换两坐标得到，范数相同。故所求对称范数增量为 $t$。因 $x,v$ 均是单位向量，$\rho_X(t)\ge t$，结合一般上界，得光滑模量等于 $t$。该值除以 $t$ 恒为一，故空间不一致光滑。而对实参数 $s$，$\|x+sv\|=1+|s|$，在零点无一维双侧导数，故不存在范数在该点的 $X$ 上的 Fréchet 导数。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

**解答。** 对任意 $x$，$\|T(x)\|=|\varphi(x)|\|y\|\le\|\varphi\|\|y\|\|x\|$，因此 $\|T\|\le\|\varphi\|\|y\|$。反向由泛函范数的上确界定义，对任意 $\epsilon>0$ 存在 $\|x_\epsilon\|\le1$ 使 $|\varphi(x_\epsilon)|>\|\varphi\|-\epsilon$（若 $\varphi=0$ 结论显然）。因此 $\|T\|\ge(\|\varphi\|-\epsilon)\|y\|$，令 $\epsilon\downarrow0$ 得精确等式。该证明不要求泛函达到范数。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

**解答。** 对每个非零的 $\varphi(d_j)$，选择模为一的标量 $\lambda_j$ 使 $\lambda_j\varphi(d_j)=|\varphi(d_j)|$；若该值为零，可取 $\lambda_j=1$。支撑两两不交，所以任意一点至多一个 $d_j$ 非零，从而

$$
\left\|\sum_j\lambda_j d_j\right\|_\infty\le\max_j\|d_j\|_\infty\le2.
$$

因此 $\sum_j|\varphi(d_j)|=|\varphi(\sum_j\lambda_j d_j)|\le2\|\varphi\|$。该上界与扰动个数无关，可据此选取泛函值的模较小的扰动。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

**解答。** 依题设取 $0<\epsilon<\min(\|\varphi\|,\|y\|)$，记 $x_j=x+d_j$。由上一题的求和界，存在 $j$ 使 $|\varphi(d_j)|\le2\|\varphi\|/N$。因 $x_j(t_j)=y(t_j)/|y(t_j)|$，且 $\|x_j\|_\infty\le1$，有

$$
\begin{aligned}
\|x_j+T x_j\|_\infty
&\ge\left|1+\varphi(x_j)|y(t_j)|\right|\\
&\ge1+\varphi(x)|y(t_j)|-|\varphi(d_j)|\,|y(t_j)|\\
&\ge 1+(\|\varphi\|-\epsilon)(\|y\|-\epsilon)
-\frac{2\|\varphi\|\|y\|}{N}.
\end{aligned}
$$

其中 $\varphi(x)$ 为正实数。故所得下界相较 $1+\|\varphi\|\|y\|$ 的误差至多 $\epsilon(\|\varphi\|+\|y\|)-\epsilon^2+2\|\varphi\|\|y\|/N$。先令 $N\to\infty$，再令 $\epsilon\downarrow0$，得到 $\|I+T\|\ge1+\|\varphi\|\|y\|$，与三角不等式给出的上界合并即得等式。

</div>

<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

**解答。** 对正测度集 $A$，无原子性意味着存在可测子集 $B$，使 $0<\mu(B)<\mu(A)$。于是 $B$ 与 $A\setminus B$ 都有正测度，取测度较小的集合，其测度不超过 $\mu(A)/2$。递归地在所选集合中进行该构造，经 $n$ 轮得到正测度集 $E_n$，其测度至多 $2^{-n}\mu(A)$。有限测度保证这些值趋零。$L^1$ 函数的积分对测度绝对连续，对任意 $\epsilon>0$ 存在 $\delta>0$ 使 $\mu(E)<\delta$ 蕴含 $\int_E|y|<\epsilon$。在 91.3 中对正测度高值集 $U$ 作上述选择，即得到同时满足两项要求的 $E$。

</div>

<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

**解答。** $C(\{1,2\})$ 按坐标识别为 $\ell^\infty_2$，选择第一个点作孤立点，得到

$$
T=\begin{pmatrix}-1&0\\0&0\end{pmatrix},\qquad
I+T=\begin{pmatrix}0&0\\0&1\end{pmatrix}.
$$

在最大范数下，它们的算子范数都为一，所以 $\|I+T\|=1\ne2=1+\|T\|$。若 $A$ 是有限测度空间的正测度原子，$L^1$ 函数在其上几乎处处为某个常数，因而 $f\mapsto-1_Af$ 的值域恰为 $\operatorname{span}\{1_A\}$，故为秩一算子。作用于归一化的 $1_A$ 上得范数至少一，由积分估计知范数至多一；$I+T$ 为在补集上的截断算子，范数至多一。故该算子亦不满足 Daugavet 等式。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

**解答。** 给定单位 $x$、单位泛函 $\varphi$ 及切片厚度 $\delta>0$，取 $T(y)=\varphi(y)x$，它范数为一。对 $0<\eta<\min(1,\delta,\epsilon/2)$，等式 $\|I+T\|=2$ 使我们可选 $y\in B_X$ 满足 $\|y+\varphi(y)x\|>2-\eta$，从而 $|\varphi(y)|>1-\eta>0$。若在复空间中，令 $\lambda=\overline{\varphi(y)}/|\varphi(y)|$，以 $\lambda y$ 替换 $y$。线性性使 $\lambda(y+\varphi(y)x)$ 的范数不变，而新的 $\varphi(y)=|\varphi(y)|$ 为正实数。因此 $y$ 在指定切片里，并且 $\|y+x\|\ge\|y+\varphi(y)x\|-(1-\varphi(y))>2-2\eta>2-\epsilon$。实空间可用符号承担同一作用。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

**解答。** 因 $|\varphi(y)|\le1$ 且 $\operatorname{Re}\varphi(y)>1-\delta$，

$$
|\varphi(y)-1|^2=|\varphi(y)|^2+1-2\operatorname{Re}\varphi(y)<2\delta.
$$

由 Hahn–Banach 选择 $\|\psi\|=1$ 且 $\operatorname{Re}\psi(x+y)=\|x+y\|>2-\eta$。由于两项均不超过一，故各项均大于 $1-\eta$。对 $\tau\ge0$ 得 $\|y+\tau x\|\ge\operatorname{Re}\psi(y+\tau x)>(1+\tau)(1-\eta)$，再由三角不等式

$$
\|y+\tau\varphi(y)x\|\ge\|y+\tau x\|-\tau|\varphi(y)-1|
>(1+\tau)(1-\eta)-\tau\sqrt{2\delta}.
$$

令两个参数趋零，即得秩一算子的范数等式。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

**解答。** 对 $\|u\|=1$ 与 $y\in B_H$，若 $\operatorname{Re}\langle y,u\rangle>1-\delta$，则

$$
\|y-u\|^2=\|y\|^2+1-2\operatorname{Re}\langle y,u\rangle<2\delta.
$$

同一切片中的任意 $y,z$ 均距 $u$ 不超过 $\sqrt{2\delta}$，故 $\|y-z\|\le2\sqrt{2\delta}$。取上确界得所需直径界。它随 $\delta\downarrow0$ 趋零，与 Daugavet 空间切片直径恒为二的性质不同。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

**解答。** 设支撑两两不交且 $\|d_j\|_\infty\le M$。与 91.5 第二题相同，对任意连续泛函 $\varphi$，所有有限部分和 $\sum_{j=1}^N|\varphi(d_j)|\le M\|\varphi\|$，所以 $\varphi(d_j)\to0$。故 $d_j$ 弱收敛到零。若 $T$ 紧但 $\|Td_j\|$ 不趋零，则存在范数至少某个固定正数的子列。因 $d_j$ 有界，可由紧性选取其范数收敛子列，极限记为 $v$。对任意泛函 $\psi$，$\psi(Td_j)=(T^*\psi)(d_j)\to0$，故子列范数极限满足 $\psi(v)=0$ 对所有 $\psi$ 成立，由 Hahn–Banach 得 $v=0$，与子列范数有正下界矛盾。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

**解答。** 对给定 $\eta>0$，因 $T$ 紧，$T(B_X)$ 存在有限的开球半径 $\eta/2$ 网 $g_1,\ldots,g_k\in L^1$。由各 $g_j$ 的积分绝对连续性，选 $\delta_j>0$ 使 $\mu(E)<\delta_j$ 时 $\int_E|g_j|<\eta/2$，令 $\delta_0=\min_j\delta_j>0$。则对 $\mu(E)<\delta_0$，有 $M(E)=\max_j\int_E|g_j|<\eta/2$。任取 $f\in B_X$，选择近似网点得 $\int_E|Tf|\le\|Tf-g_j\|_1+M(E)<\eta/2+M(E)$，从而取上确界仍有 $\sup_{f\in B_X}\int_E|Tf|\le\eta/2+M(E)<\eta$。若 $T=0$ 即得范数等式；若 $T\ne0$，再依92.4利用 $L^1$ 对偶表示及无原子性在此类高值小集 $E$ 上构造单位函数 $f$，使 $\|Tf\|_1$ 任意接近 $\|T\|$，分别在 $E$ 与其补集上估计得

$$
\|f+Tf\|_1\ge1+\|Tf\|_1-2\int_E|Tf|
>1+\|Tf\|_1-2\eta.
$$

此不等式中的损失由 $\eta$ 统一控制；若 $\|Tf\|_1>\|T\|-\epsilon$，则有 $\|I+T\|>1+\|T\|-\epsilon-2\eta$。令两参数趋零并结合三角不等式，即得等式。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

**解答。** 在该构造中 $\theta=\varphi+\psi$ 满足 $2-\gamma/2<\|\theta\|\le2$，其中 $0<\gamma<1/2$。故

$$
0<1-\frac{2-\gamma}{\|\theta\|}<1.
$$

并且 $\operatorname{Re}(\theta/\|\theta\|)(y)> (2-\gamma)/\|\theta\|$ 等价于 $\operatorname{Re}\theta(y)>2-\gamma$。因此满足标准切片的定义。$u$ 的实部值超过 $2-\gamma/2$，故新切片非空。对其中 $y$，$\operatorname{Re}\varphi(y)$ 与 $\operatorname{Re}\psi(y)$ 各至多一，所以各自均大于 $1-\gamma$；前一个不等式说明该点属于原切片，后一个与 $\operatorname{Re}\psi(x)>1-\gamma/4$ 相加，给出 $\|x+y\|>2-5\gamma/4>2-\varepsilon$。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

**解答。** 最终切片可写成 $S(\omega,\delta')$，其中 $\|\omega\|=1$、$0<\delta'<1$。任取其中 $v$，则 $\operatorname{Re}\omega(v)>1-\delta'>0$，从而 $v\ne0$。又 $\|v\|\le1$，故

$$
\operatorname{Re}\omega(v/\|v\|)=\frac{\operatorname{Re}\omega(v)}{\|v\|}\ge\operatorname{Re}\omega(v)>1-\delta'.
$$

归一化后仍在最终切片中，此前关于各子切片全体点的估计仍成立。若分别选取向量，则只能证明对每个 $j$ 存在一个 $v_j$ 满足第 $j$ 条性质，不能推出存在同一个 $v$ 对全部 $j$ 成立。逐次取非空子切片并使其全体点满足性质，可保证同一向量满足全部估计。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

**解答。** 对固定 $u\in S_E$，选单位支持泛函 $\xi$ 使 $\operatorname{Re}\xi(u+y)=\|u+y\|>2-\varepsilon$，则两项各超过 $1-\varepsilon$。因此对 $t\ge0$，

$$
\|tu+y\|\ge t\operatorname{Re}\xi(u)+\operatorname{Re}\xi(y)
>(1-\varepsilon)(t+1).
$$

对 $x\ne0$、$\lambda\ne0$，令 $t=\|x\|/|\lambda|$ 与 $u=x/(\lambda t)$，则 $u\in S_E$，在实或复标量域下均有 $x+\lambda y=\lambda(tu+y)$。于是 $\|x+\lambda y\|\ge(1-\varepsilon)(\|x\|+|\lambda|)$。若 $x=0$ 或 $\lambda=0$，利用 $\|y\|=1$ 即得同一结论。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

**解答。** 令 $q=1-\eta\in(0,1)$。第一步取单位 $v_1$，第二步以 $\operatorname{span}\{v_1\}$ 为有限维子空间，得 $\|c_1v_1+c_2v_2\|\ge q(|c_1|+|c_2|)$。第三步以 $\operatorname{span}\{v_1,v_2\}$ 为有限维子空间，得到

$$
\left\|\sum_{j=1}^3c_jv_j\right\|\ge q(q(|c_1|+|c_2|)+|c_3|)
\ge q^2\sum_{j=1}^3|c_j|.
$$

设前 $N-1$ 个向量的下界为 $q^{N-2}\sum_{j=1}^{N-1}|c_j|$，则归纳步骤给出 $q^{N-1}\sum_{j=1}^{N-1}|c_j|+q|c_N|$，因 $q\ge q^{N-1}$（$N\ge2$），所需一般下界成立。由三角不等式知相应上界为 $\sum_j|c_j|$，故当 $\eta$ 充分小时，有限向量组满足近似的 $\ell^1$ 型估计。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

**解答。** 依次从原三切片再重复一次，共取六个向量。设两个组合点为 $x^+=\sum_{i=1}^3\beta_i v_i$ 与 $x^-=\sum_{i=1}^3\beta_i v_{3+i}$，其中 $\beta_i$ 即题给权重。以三个权重和其相反数作为系数，系数绝对值的和为二，因此构造的组合点之差满足

$$
\|x^+-x^-\|\ge2(99/100)^5
=\frac{2\cdot99^5}{100^5}=1.9019800998.
$$

对任意充分小的正 $\eta$ 重复构造。距离下界 $2(1-\eta)^5$ 趋于二，而凸组合包含在单位球中，其直径至多二，故上确界为二。无需同一对点适用于所有 $\eta$。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

**解答。** 对切片 $S^*(x_1,\delta_1)$、$S^*(x_2,\delta_2)$，取 $0<\eta<\min\{\delta_1,\delta_2\}$，在 $E=\operatorname{span}\{x_1,x_2\}$ 上应用八面体条件以误差 $\eta/2$ 选单位 $y$。于是 $\|x_i\pm y\|\ge2-\eta$。取单位泛函 $\varphi_i$、$\psi_i$ 分别支持 $x_i+y$、$x_i-y$，得到 $\operatorname{Re}\varphi_i(x_i),\operatorname{Re}\psi_i(x_i)\ge1-\eta$，且 $\operatorname{Re}\varphi_i(y)\ge1-\eta$、$\operatorname{Re}\psi_i(y)\le-1+\eta$。所以

$$
\varphi=s\varphi_1+(1-s)\varphi_2,\qquad
\psi=s\psi_1+(1-s)\psi_2
$$

均在给定凸组合中，并且 $\|\varphi-\psi\|\ge\operatorname{Re}(\varphi-\psi)(y)\ge s(2-2\eta)+(1-s)(2-2\eta)=2-2\eta$。令 $\eta\downarrow0$，由凸组合包含于对偶单位球，直径即为二。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

**解答。** 写 $\varphi=\sum_i\beta_i\varphi_i$、$\psi=\sum_i\beta_i\psi_i$，各分量位于相应切片。由题设与 $\sum_i\beta_i=1$，

$$
\sum_i\beta_i\bigl(2-\operatorname{Re}(\varphi_i-\psi_i)(y)\bigr)<\tau.
$$

因 $y$ 单位且分量泛函均在单位球内，每个括号都非负。因此对各分量均有 $2-\operatorname{Re}(\varphi_i-\psi_i)(y)<\tau/\beta_i$，得所求。要使全部方向的损失不超过给定正数，可取总体误差 $\tau$ 正比于最小权重。若某权重为零，则这一项无法从总体差值控制，因此需假设所有权重为正。

</div>

<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

**解答。** 对非零有限维 $E$，给定 $\varepsilon\in(0,1)$，取 $S_E$ 中有限 $\varepsilon/4$ 网 $u_1,\ldots,u_m$。对每个 $u_k\in\ell^1$，坐标趋于零，故可取共同的 $J$，使 $j\ge J$ 时所有 $|(u_k)_j|<\varepsilon/4$。对任意 $x\in S_E$，选满足 $\|x-u_k\|_1\le\varepsilon/4$ 的网点，得

$$
|x_j|\le|x_j-(u_k)_j|+|(u_k)_j|
\le\|x-u_k\|_1+|(u_k)_j|\le\varepsilon/2.
$$

由齐次性，对一般 $x\in E$，$|x_j|\le(\varepsilon/2)\|x\|_1$。取 $y=e_j$，则

$$
\|x+\lambda y\|_1=\|x\|_1-|x_j|+|x_j+\lambda|
\ge(1-\varepsilon)\|x\|_1+|\lambda|
\ge(1-\varepsilon)(\|x\|_1+|\lambda|).
$$

对零子空间可任取单位坐标向量。因此八面体条件成立。

</div>

<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

**解答。** 在 $c_0^*=\ell^1$ 中，切片由 $\operatorname{Re}\varphi_1>31/32$ 定义。因 $\|\varphi\|_1\le1$，有 $|\varphi_1|\le1$ 和

$$
|\varphi_1-1|^2\le2-2\operatorname{Re}\varphi_1<1/16,\qquad
\sum_{j\ne1}|\varphi_j|\le1-|\varphi_1|<1/32.
$$

于是到 $e_1$ 的 $\ell^1$ 距离小于 $1/4+1/32=9/32$。任意两切片点的距离小于 $9/16$，直径上确界至多 $9/16<2$。弱星强直径二性质要求单个切片的直径亦为二，故该性质不成立。由 94.1 的对偶定理，原空间 $c_0$ 不具有八面体范数。

</div>

<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

**解答。** 设 $u$ 为 Hilbert 空间中的一个单位向量，取 $E=\operatorname{span}\{u\}$。对任一个单位向量 $y$，平行四边形恒等式给

$$
\|u+y\|^2+\|u-y\|^2=2\|u\|^2+2\|y\|^2=4.
$$

所以两项范数中至少一个不超过 $\sqrt2$。若八面体性质成立，选 $0<\varepsilon<1-\sqrt2/2$，则存在 $y$ 使两者均不小于 $2(1-\varepsilon)>\sqrt2$，矛盾。因此范数不是八面体的；由对偶定理，对偶球也不具有弱星强直径二性质。此结论对任意非零 Hilbert 空间均成立。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

**解答。** 设 $J(x)=\{\varphi\}$，对固定 $h$、充分小 $t>0$，选 $x+th$ 的单位支持泛函 $\varphi_t$。用 $\|x+th\|\ge1-t\|h\|$ 得 $\operatorname{Re}\varphi_t(x)\ge1-2t\|h\|$，并有

$$
\operatorname{Re}\varphi(h)\le\frac{\|x+th\|-1}{t}\le\operatorname{Re}\varphi_t(h).
$$

若右侧不趋于 $\operatorname{Re}\varphi(h)$，可选 $t_j\downarrow0$ 使该差的绝对值有统一正下界。在 $\operatorname{span}_{\mathbb K}\{x,h\}$ 的对偶单位球内取限制泛函的收敛子列，极限在 $x$ 处的取值的实部为一且范数至多一，用 Hahn–Banach 延拓成 $J(x)$ 的元素。由于唯一性，这个延拓就是 $\varphi$，导致限制在 $h$ 处的取值的实部趋于 $\operatorname{Re}\varphi(h)$，矛盾。因而正向差商极限成立，再用方向 $-h$ 得负向极限。复情形的 Banach 范数是实值函数，所以 $D(h)=\operatorname{Re}\varphi(h)$ 是底层实空间上的连续实线性泛函，符合实 Gâteaux 导数的定义；此导数不被要求为复线性。

</div>

<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

**解答。** 若 Fréchet 可微，按 95.1 其导数为唯一支持泛函 $\varphi$ 的实部。给定 $\eta>0$，先选固定的充分小步长 $t>0$，由余项的一致估计得到 $\|x+tv\|\le1+t\operatorname{Re}\varphi(v)+\eta t$ 对任意单位 $v$ 成立。任取 $\psi\in U_\delta(x)$，利用

$$
1-\delta+t\operatorname{Re}\psi(v)<\operatorname{Re}\psi(x+tv)\le\|x+tv\|,
$$

可得 $\|\psi-\varphi\|\le\eta+\delta/t$（通过改变单位测试向量的相位使其差泛函取值实且非负）。故切片直径不超过 $2(\eta+\delta/t)$。对已选的 $t$ 再取 $0<\delta<\eta t$，便得直径小于 $4\eta$。$\eta$ 任意，故结论成立。此处先选取关于球面方向一致的步长 $t$，再选取切片厚度。

</div>

<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

**解答。** 若切片直径趋零，则对任意满足近似达到泛函范数的两序列及任意固定厚度的切片，两序列的尾部同时落入该切片，范数差便由该切片直径控制。反之，若直径不能趋零，则存在 $\delta_n\downarrow0$、$\epsilon>0$ 及 $\varphi_n,\psi_n\in U_{\delta_n}(x)$ 满足 $\|\varphi_n-\psi_n\|>\epsilon$，而两列均近似达到范数，与序列判据矛盾。

由于所有支持泛函均属于任意近似支持切片，直径趋零意味着唯一的 $\varphi$。对小的非零 $h$，取 $\psi_h$ 支持 $x+h$，有 $\operatorname{Re}\psi_h(x)\ge1-2\|h\|$，因此 $\psi_h,\varphi\in U_{3\|h\|}(x)$。支持泛函的下界及 $\|\psi_h\|=1$ 给

$$
0\le\|x+h\|-1-\operatorname{Re}\varphi(h)
=\operatorname{Re}\psi_h(x)-1+\operatorname{Re}(\psi_h-\varphi)(h)
\le\|h\|\operatorname{diam}U_{3\|h\|}(x).
$$

右侧是 $o(\|h\|)$，故范数 Fréchet 可微。

</div>

<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

**解答。** 取 $x=e_1$。若 $\|h\|_\infty<1/2$，其余坐标的模不超过 $\|h\|_\infty$，而 $|1+h_1|\ge1-\|h\|_\infty>\|h\|_\infty$，所以 $\|e_1+h\|_\infty=|1+h_1|$。它在实情形局部为 $1+h_1$，在复情形为 $1+\operatorname{Re}h_1+O(|h_1|^2)$，因此导数均可写作 $D(h)=\operatorname{Re}h_1$。反例取 $x=e_1+e_2$，其无穷范数为一。两个坐标泛函 $h\mapsto h_1$、$h\mapsto h_2$ 都以单位范数在 $x$ 取值一，且彼此不同。由唯一性判据，它不 Gâteaux 可微。

</div>

<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

**解答。** 所给实向量在 $\ell^1$ 中，范数一，且各坐标严格正。若 $\varphi\in B_{\ell^\infty}$ 取等，则

$$
1=\sum_{j\ge1}2^{-j}\varphi_j\le\sum_{j\ge1}2^{-j}=1.
$$

每项的差 $2^{-j}(1-\varphi_j)$ 非负，所以每个 $\varphi_j=1$，支持泛函唯一。由 Gâteaux 判据，导数为 $D(h)=\sum_{j\ge1}h_j$。然而取 $h^{(j)}=-2^{1-j}e_j$，则 $\|h^{(j)}\|_1=2^{1-j}\to0$，$\|x+h^{(j)}\|_1=1$（仅改变该正坐标的符号），且 $D(h^{(j)})=-2^{1-j}$。故

$$
\frac{\|x+h^{(j)}\|_1-\|x\|_1-D(h^{(j)})}{\|h^{(j)}\|_1}=1
$$

对所有 $j$ 成立。该余项不满足 Fréchet 可微性的条件，故沿每个固定方向的差商收敛并不保证关于扰动方向的一致收敛。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

**解答。** 对每个 $n\ge2$，取 $y_n\in S(\varphi,1/n)$，因为 $\|\varphi\|=1$，切片非空。任给 $\varepsilon>0$，取 $m$ 使 $\operatorname{diam}S(\varphi,1/m)<\varepsilon$。当 $n,k\ge m$，两个点都在该切片内，故 $\|y_n-y_k\|<\varepsilon$，故该序列为 Cauchy 序列。由完备性和闭单位球可得极限 $x\in B_X$，由泛函的连续性得 $\operatorname{Re}\varphi(x)=1$。任意另一近似达到范数的序列 $z_n$ 最终也在上述切片内，而 $x$ 在所有切片内，故 $z_n\to x$，即强暴露。若 $x=(v+w)/2$、$v,w\in B_X$，两者的泛函实部均不超过一且平均为一，故均取值一；对常值序列应用强暴露性质可得 $v=w=x$。因此 $x$ 是极点。

</div>

<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

**解答。** 在 $X^*$ 上应用 Šmulian 引理，对偶球 $B_{X^{**}}$ 的切片 $V_\delta(\varphi)$ 的直径趋零。标准嵌入 $J$ 是等距的，且 $\operatorname{Re}J(y)(\varphi)=\operatorname{Re}\varphi(y)$，故

$$
\operatorname{diam}_{X}S(\varphi,\delta)
=\operatorname{diam}_{X^{**}}J(S(\varphi,\delta))
\le\operatorname{diam}_{X^{**}}V_\delta(\varphi)\to0.
$$

如前题，在厚度趋于零的原球切片中选点，由 $X$ 的完备性得到单位向量 $x$ 并证其为强暴露点。该证明不要求原空间 $X$ 自反；等距嵌入导出的直径估计与原空间的完备性已足够。$J(x)$ 是 $\varphi$ 的唯一支持泛函，故对偶范数导数为 $h\mapsto\operatorname{Re}h(x)$。

</div>

<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

**解答。** 设 $\varphi$ 强暴露 $x$。对任意小 $h\ne0$，选择 $y_h\in B_X$ 使 $\operatorname{Re}(\varphi+h)(y_h)>\|\varphi+h\|-\|h\|^2$；其存在性由对偶范数的上确界定义保证，而不要求范数达到。于是

$$
\operatorname{Re}\varphi(y_h)>\|\varphi+h\|-\|h\|^2-\|h\|
\ge1-2\|h\|-\|h\|^2.
$$

由强暴露，$\|y_h-x\|\to0$；若收敛关于扰动方向不一致，可取一列 $h_n\to0$ 使距离不趋零，与近似取等序列条件矛盾。又下界 $\|\varphi+h\|\ge1+\operatorname{Re}h(x)$ 由在 $x$ 处的取值得到。上界由近似极大化条件及 $\operatorname{Re}\varphi(y_h)\le1$ 得

$$
0\le\|\varphi+h\|-1-\operatorname{Re}h(x)
\le\operatorname{Re}h(y_h-x)+\|h\|^2
\le\|h\|\|y_h-x\|+\|h\|^2.
$$

最后除以 $\|h\|$，得 Fréchet 可微。

</div>

<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

**解答。** 在 Hilbert 空间，若 $\|x\|=\|y_n\|=1$ 且 $\|x+y_n\|\to2$，平行四边形恒等式给

$$
\|x-y_n\|^2=4-\|x+y_n\|^2\to0,
$$

故具有 LUR。在 $\ell^1$，$e_1$ 被坐标泛函 $\varphi(y)=y_1$ 强暴露：当 $\operatorname{Re}y_1>1-\delta$，有 $|y_1-1|\le\sqrt{2\delta}$、$\sum_{j>1}|y_j|<\delta$，因而 $\|y-e_1\|_1\to0$。但是取固定序列 $y_n=e_2$，有 $\|e_1+y_n\|_1=2$，而 $\|e_1-y_n\|_1=2$ 不趋零，故范数在 $e_1$ 处没有 LUR。强暴露要求关于一个给定泛函的极大化序列范数收敛；局部一致凸性则要求所有与该点之和范数趋于二的单位向量序列范数收敛至该点。

</div>

<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

**解答。** 泛函 $\varphi$ 的 $\ell^1$ 范数为一。对给定 $\delta>0$，选 $N$ 使 $2^{-N}+2^{-(N+1)}<\delta$。令 $y^+,y^-$ 的前 $N$ 个坐标均为一，第 $N+1$ 个坐标分别取一和负一，其余为零。两者都在 $c_0$ 单位球中，

$$
\varphi(y^+)=1-2^{-N}+2^{-(N+1)},\qquad
\varphi(y^-)=1-2^{-N}-2^{-(N+1)}>1-\delta.
$$

而 $\|y^+-y^-\|_\infty=2$，故每个此类切片直径为二，不能强暴露一点。由 96.2，对偶空间 $\ell^1$ 的范数在 $\varphi$ 处不是 Fréchet 可微。但把 $\varphi$ 看成 $\ell^1$ 元素 $(2^{-j})_{j\ge1}$，所有坐标非零，上一章判据证明其 Gâteaux 可微，导数是 $h\mapsto\operatorname{Re}\sum_{j\ge1}h_j$ 对 $h\in\ell^1$。因此该点具有 Gâteaux 可微性而不具有 Fréchet 可微性。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

**解答。** 由格三角不等式，$|x|\le|x-y|+|y|$，交换 $x,y$ 后同样有 $|y|\le|x-y|+|x|$。所以 $-|x-y|\le|x|-|y|\le|x-y|$，取格模即得 $\big||x|-|y|\big|\le|x-y|$。由范数的序相容性得 $\||x|-|y|\|\le\|x-y\|$，即格模运算具有 Lipschitz 常数一。若 $x_n\ge0$ 且 $x_n\to x$，则 $|x|=\lim_n|x_n|=\lim_nx_n=x$，故 $x\ge0$，证明正锥闭。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

**解答。** 所给 $|y|\le u+v$ 等价于 $-u-v\le y\le u+v$。因为 $-u\le u$，故 $y_1=(y\wedge u)\vee(-u)$ 满足 $-u\le y_1\le u$。另一方面，$y-v\le u$ 且 $y-v\le y$，所以 $y-v\le y\wedge u\le y_1$；$y+v\ge-u$ 且 $y+v\ge y\wedge u$，故 $y+v\ge y_1$。令 $y_2=y-y_1$，得到 $-v\le y_2\le v$。反过来任意 $-u\le y_1\le u$、$-v\le y_2\le v$ 都满足 $-u-v\le y_1+y_2\le u+v$。结合两个包含关系即得所求区间恒等式。若再有 $y\ge0$，则 $y\wedge u\ge0$，上述截断可简化为 $y_1=y\wedge u$，从而 $0\le y_2\le v$。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

**解答。** 正性意味着保持序，故 $-|x|\le x\le|x|$ 推出 $-T|x|\le Tx\le T|x|$，即 $|Tx|\le T|x|$，从而 $\|Tx\|\le\|T|x|\|$。由于 $\||x|\|=\|x\|$，全闭单位球与其正部分上的像范数的上确界相同，且此时允许上确界为无穷。若该值为无穷，对每个 $n\ge1$ 可取 $z_n\ge0$、$\|z_n\|\le1$、$\|Tz_n\|\ge n2^n$，令 $x_n=2^{-n}z_n$，则 $\|x_n\|\le2^{-n}$ 而 $\|Tx_n\|\ge n$。由 $X$ 完备，$x=\sum_n x_n$ 存在，且 $x-x_n$ 为有限正和的范数极限，故由正锥闭性知 $x\ge x_n$。正性给 $Tx\ge Tx_n\ge0$，从而 $\|Tx\|\ge n$ 对每个 $n$ 成立，矛盾。因此算子有界，所述上确界为其范数。此论证未将 $T$ 与尚不能交换的无限和交换，并未预设其连续性。

</div>

<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

**解答。** 记正锥上的 $F(x)=\sup_{|y|\le x} f(y)$。序区间中心对称，所以 $F(x)=\sup_{|y|\le x}|f(y)|$ 且 $0\le F(x)\le\|f\|\|x\|$。由第二题的区间恒等式， $u+v$ 的约束可分解为两个独立的序约束；取上确界得 $F(u+v)\le F(u)+F(v)$。反向分别取泛函值距各自上确界小于 $\varepsilon$ 的元素，相加再令 $\varepsilon\downarrow0$，即得等号。正齐次性由序区间缩放得到。对 $x=u-v$ 定义 $F(x)=F(u)-F(v)$：若还有 $x=u'-v'$，则 $u+v'=u'+v$，故定义与选取无关。由不同向量的正分解相加可得可加性，正缩放与交换 $u,v$ 分别处理非负与负标量，因而是线性泛函。它为正，从 $-|x|\le x\le|x|$ 得 $|F(x)|\le F(|x|)\le\|f\|\|x\|$，所以连续。

对于 $x\ge0$，$F(x)\ge\pm f(x)$。若 $g\in X^*$ 是 $\pm f$ 的公共上界，则在正锥上 $g\ge0$；若 $|y|\le x$，有 $f(y)\le g(y^+)+g(y^-)=g(|y|)\le g(x)$。取上确界得 $F(x)\le g(x)$。故延拓的泛函恰为 $\pm f$ 的最小上界，即对偶格模 $|f|$。

</div>

<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

**解答。** 令 $1/p+1/q=1$，在 $p=1$ 时取 $q=\infty$。由 $\ell^p$ 的对偶表示，$f(y)=\sum_i a_i y_i$，$a\in\ell^q$。对 $x\ge0$、$|y|\le x$，由 Hölder 不等式级数绝对收敛，且 $\sum_i a_i y_i\le\sum_i |a_i|x_i$。取 $y_i=\operatorname{sgn}(a_i)x_i$，它属于 $\ell^p$ 并满足限制，且等号成立。故

$$
|f|(x)=\sum_i |a_i|x_i.
$$

延拓后 $|f|$ 的对偶数列恰为 $(|a_i|)_i$，其 $\ell^q$ 范数与 $a$ 相同，从而 $\||f|\|=\|a\|_q=\|f\|$，包括 $q=\infty$ 的情形。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

**解答。** 设 $x_n\downarrow0$ 是 $L^p$ 格序中的下降序列。非负性和相邻项的序不等式都是几乎处处成立的；除去可数个例外零集的并集后，所选代表函数均非负且逐点下降。令 $u=\lim_n x_n$（在该零集上置零）。$0\le u\le x_1$ 说明 $u\in L^p$，且它为每项的下界。若 $v$ 是任意公共下界，另除去依赖于 $v$ 的可数个零集，即有 $v\le x_n$ 对所有 $n$ 成立，取极限得 $v\le u$ 几乎处处成立。所以 $u$ 的等价类是格下确界，故等于零。因 $0\le x_n^p\le x_1^p$，支配收敛定理给出 $\|x_n\|_p^p\to0$。因此 $\|x_n\|_p\to0$。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

**解答。** 对每个 $t>0$，当 $n>1/t$ 时 $u_n(t)=0$；对 $t=0$ 恒有 $u_n(0)=1$。因此在按逐点序定义的全体实函数空间中，下确界是 $\mathbf{1}_{\{0\}}$ 而非零函数。该函数在 $0$ 不连续，不属于 $C[0,1]$。若连续 $g$ 满足 $g\le u_n$ 对每个 $n$ 成立，则每个 $t>0$ 都有 $g(t)\le0$，由连续性 $g(0)\le0$。因此任意连续下界不超过零，而零是连续下界，所以 $C[0,1]$ 中的格下确界为零。由于 $\|u_n\|_\infty=u_n(0)=1$，该范数并非序列序连续。

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

**解答。** 两个不交正元素 $u,v$ 满足 $u\wedge v=0$，从 $u+v=u\vee v+u\wedge v$ 得 $u+v=u\vee v$。若 $u,v$ 都与正元素 $w$ 不交，对于 $0\le z\le u+v,w$，由第九十七章第二题的正分解可写成 $z=z_1+z_2$、$0\le z_1\le u$、$0\le z_2\le v$。又因 $z_i\le z\le w$，得 $z_i=0$，故 $(u+v)\wedge w=0$。归纳即得有限不交正元素的和等于格上确界。设 $|x_n|\le u$、$|x_n|\wedge|x_m|=0$（$n\ne m$），则每个有限和 $\sum_{n=1}^N|x_n|$ 都不超过 $u$。任取 $f\in X^*$，对偶格模给出

$$
\sum_{n=1}^N |f(x_n)|\le\sum_{n=1}^N |f|(|x_n|)
=|f|\left(\sum_{n=1}^N|x_n|\right)\le |f|(u).
$$

左端单调不减且有界，故标量级数 $\sum |f(x_n)|$ 收敛，故 $f(x_n)\to0$。由连续泛函的任意性，知该序列弱收敛于零。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

**解答。** 令 $s_0=0$，$s_N=\sum_{n=1}^N|x_n|$。由上题 $s_N\le u$ 且 $s_N$ 递增，因此序列 Dedekind 完备性给出 $s=\sup_Ns_N$。令 $v_n=s-s_{n-1}\ge0$，显然 $v_{n+1}\le v_n$。任何公共下界 $v$ 使得 $s-v\ge s_{n-1}$ 对所有 $n$ 成立，从最小上界性质得到 $s-v\ge s$，所以 $v\le0$。因此 $v_n\downarrow0$，序列序连续性推出 $\|v_n\|\to0$。另一方面 $s\ge s_n$ 给出 $v_n\ge s_n-s_{n-1}=|x_n|$，故 $0\le\|x_n\|\le\|v_n\|\to0$。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

**解答。** 标准基 $e_n$ 为非负数列，逐项有 $e_n\le\mathbf1$，且不同向量的非零坐标互异，因此两两不交。由98.3知 $e_n\rightharpoonup0$（对整个 $\ell^\infty$ 的连续对偶空间成立），而 $\|e_n\|_\infty=1$。若紧线性算子 $T:\ell^\infty\to Y$ 的 $\|Te_n\|$ 不趋零，则存在 $\varepsilon>0$ 及子列 $e_{n_k}$ 使 $\|Te_{n_k}\|\ge\varepsilon$。由紧性及 $(e_n)$ 的有界性，进一步取子列使其像在 $Y$ 中按范数收敛至 $y$。紧线性算子有界，故对任意 $g\in Y^*$，$g\circ T\in(\ell^\infty)^*$，相应泛函值趋零；由范数收敛得 $g(y)=0$。由 Hahn–Banach 分离性知 $y=0$，与子列像范数的统一正下界矛盾。因此 $\|Te_n\|\to0$。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

**解答。** 若 $a,b,c\ge0$ 且 $a\wedge c=b\wedge c=0$，令 $z=(a+b)\wedge c\ge0$。由正序区间分解可写 $z=z_1+z_2$，其中 $0\le z_1\le a$、$0\le z_2\le b$。又因 $z_i\le z\le c$，所以 $z_1\le a\wedge c=0$，$z_2\le b\wedge c=0$，从而 $z=0$。故正元素的和仍与该元素不交；由归纳，正整数倍保持不交，再由序支配知非负实倍也保持不交。

若 $x,y\in S^\perp$，则对每个 $s\in S$，$|x|+|y|$ 与 $|s|$ 不交，而 $|x+y|\le|x|+|y|$，所以 $x+y\in S^\perp$。标量乘法由数乘保持不交性得到，故为线性子空间。若 $|z|\le|x|$ 且 $x\in S^\perp$，则 $|z|\wedge|s|\le |x|\wedge|s|=0$，得序理想性质。最后，若 $x_n\to x$ 于范数，$x_n\in S^\perp$，则由格模及格运算的连续性得 $|x|\wedge|s|=\lim_n |x_n|\wedge|s|=0$ 对每个 $s$ 成立，故不交补是范数闭的。

</div>

<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

**解答。** 对 $z=(x+y)\wedge nu$ 使用正序区间分解写 $z=z_1+z_2$、$0\le z_1\le x$、$0\le z_2\le y$，且 $z_i\le z\le nu$，所以 $z_1\le x\wedge nu,z_2\le y\wedge nu$，得左边不等式。右端不等式由两个截断的和同时不超过 $x+y$ 和 $2nu$ 得到。若两个递增序列各有上确界 $p,q$，则和序列的上确界为 $p+q$：任一上界 $v$ 为所有同指标和的上界，因而亦为任意不同指标和的上界（取较大指标），先对第一个指标再对第二个取上确界得到 $v\ge p+q$。对上述格不等式取上确界，且偶数截断与全部正整数截断共尾，得 $P_u(x+y)=P_ux+P_uy$。正数 $\lambda$ 乘法保格下确界，故 $(\lambda x)\wedge nu=\lambda(x\wedge(n/\lambda)u)$，而正整数和 $n/\lambda$ 两种参数彼此共尾，故 $P_u(\lambda x)=\lambda P_ux$。零倍也显然成立。

</div>

<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

**解答。** 令 $p_n=x\wedge nu$、$p=\sup_n p_n$、$q=x-p$。由于 $0\le p\le x$，$q\ge0$。若 $h=q\wedge u$，则 $p_n+h\le p+q=x$ 以及 $p_n+h\le(n+1)u$，所以 $p_n+h\le p_{n+1}\le p$。取上确界 $p+h\le p$，故 $h=0$，即 $q\perp u$。

若 $y\in D_u$，则 $|y|\perp u$，从而 $|y|\perp p_n$ 对每个 $n$ 成立。令 $z=|y|\wedge p$，则 $z\perp p_n$，且二者均不超过 $p$，因此 $z+p_n=z\vee p_n\le p$。由此得 $z\le p-p_n$ 对所有 $n$ 成立；因为 $p_n$ 的上确界为 $p$，$p-p_n$ 的下确界是零，故 $z=0$。故 $p$ 与所有 $y\in D_u$ 不交，即 $p\in D_u^\perp=B_u$。

</div>

<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

**解答。** 对正向量已由上题证明 $x=P_ux+(I-P_u)x$，其中第一项属于 $B_u$、第二项属于 $D_u$。对一般向量，利用正负部分解与两个序理想线性性亦得同一形式的分解。由于任意 $z\in B_u\cap D_u$ 既与所有 $D_u$ 中的元素不交又属于 $D_u$，故 $|z|\wedge|z|=0$，故二者的交为零子空间。于是分解唯一。对 $x\in B_u$，$x+0$ 就是唯一分解，故 $P_ux=x$；对 $x\in D_u$，$0+x$ 是唯一分解，故 $P_ux=0$。由此得像为 $B_u$，核为 $D_u$，且 $P_u^2=P_u$。

在正锥上 $0\le P_ux\le x$，所以 $P_u,I-P_u$ 均为正，且都不超过恒等算子。对一般 $x$，对 $-|x|\le x\le|x|$ 应用 $P_u$ 得 $|P_ux|\le P_u|x|\le |x|$，故 $\|P_ux\|\le\|x\|$。对 $I-P_u$ 作相同论证，所以两个投影范数均不超过一。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

**解答。** $u$ 在 $(0,1/2)$ 为正、在 $(1/2,1)$ 为零，所以主带投影为乘以 $\mathbf1_{(0,1/2)}$。因此

$$
P_ux=(1-t)\mathbf1_{(0,1/2)},\qquad
(I-P_u)x=(1-t)\mathbf1_{(1/2,1)}.
$$

它们的范数平方分别是

$$
\|P_ux\|_2^2=\int_0^{1/2}(1-t)^2dt=\frac7{24},
\qquad
\|(I-P_u)x\|_2^2=\int_{1/2}^1(1-t)^2dt=\frac1{24}.
$$

两者之和为 $8/24=1/3$，等于 $\int_0^1(1-t)^2dt=\|x\|_2^2$。此等式在 $L^2$ 中由两分量支撑不交得到；一般 Banach 格中不必满足这一平方范数恒等式。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

**解答。** 若 $|x|\le au,|y|\le bu$，则 $|x+y|\le|x|+|y|\le(a+b)u$，数乘亦保持有限倍序支配。因此 $I_u$ 为线性子空间；由 $|z|\le|x|$ 直接推出 $|z|\le au$，故为序理想。对 $x\in I_u$，令 $\alpha=\inf\{c:|x|\le cu\}$，取控制常数 $c_n\to\alpha$。原 Banach 格中 $c_nu-|x|\to \alpha u-|x|$，正锥闭性给出 $\alpha u-|x|\ge0$，所以控制常数下确界达到。$\alpha=0$ 则 $|x|=0$，即 $x=0$。正数乘法保序及格模齐次给出 $\|\lambda x\|_u=|\lambda|\|x\|_u$；对加法，$|x+y|\le(\|x\|_u+\|y\|_u)u$，故有三角不等式。以上即为范数公理。最后 $|x|\le\|x\|_u u$，用原范数的格单调性及齐次性即得 $\|x\|_X\le\|u\|_X\|x\|_u$。

</div>

<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

**解答。** 设 $(x_n)$ 在 $\|\cdot\|_u$ 下 Cauchy，由 $\|x_n-x_m\|_X\le\|u\|_X\|x_n-x_m\|_u$ 故该序列在原空间为 Cauchy 序列，由 $X$ 的完备性存在极限 $x$。任给 $\varepsilon>0$，取 $N$ 使得 $n,m\ge N$ 时 $|x_n-x_m|\le\varepsilon u$。固定 $n\ge N$ 后令 $m\to\infty$，利用格模连续和正锥闭，得 $|x_n-x|\le\varepsilon u$。于是 $x-x_n\in I_u$，从而 $x\in I_u$，且 $\|x_n-x\|_u\le\varepsilon$。故主理想在该范数下完备。对正 $x,y$，设 $\alpha=\max(\|x\|_u,\|y\|_u)$，则 $x,y\le\alpha u$，所以 $x\vee y\le\alpha u$，从而 $\|x\vee y\|_u\le\alpha$。另一方面 $x,y\le x\vee y$，由序单位范数单调性，得到反向不等式，合并为 AM 等式。

</div>

<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

**解答。** 对 $u=(1/n)$，逐坐标的控制条件 $|x_n|\le c/n$ 等价于 $\sup_n n|x_n|<\infty$。所以

$$
I_u=\{x\in c_0:\sup_{n\ge1}n|x_n|<\infty\},\qquad
\|x\|_u=\sup_{n\ge1}n|x_n|.
$$

每个有限支撑数列都满足该条件；而对任意 $x\in c_0$，取保留前 $N$ 个坐标的有限支撑截断 $x^{(N)}$，有 $\|x-x^{(N)}\|_\infty=\sup_{n>N}|x_n|\to0$。故主理想在原范数下稠密。然而 $x_n=n^{-1/2}$ 属于 $c_0$ 而 $\sup n|x_n|=\infty$，不属于 $I_u$。最后若 $y\perp u$，则每个坐标 $\min(|y_n|,1/n)=0$；因 $1/n>0$，故所有 $y_n=0$，故 $u$ 为弱序单位。

</div>

<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

**解答。** 若 $u$ 为弱序单位，则 $D_u=\{0\}$，由上一章的分解 $P_u=I$。对 $x\ge0$，因此 $x\wedge nu\uparrow x$，从而 $x-(x\wedge nu)\downarrow0$。序列序连续性给出 $\|x-x\wedge nu\|_X\to0$，并且每个截断属于 $I_u$。对一般向量，用 $(x^+\wedge nu)-(x^-\wedge nu)$ 逼近，所得向量也属于 $I_u$，范数收敛由两正部分的收敛及三角不等式得到。故主理想稠密。反之，无需假设序列 Dedekind 完备性或序连续性，若 $I_u$ 稠密，则对任意 $y\perp u$，由倍数不交及 $|x|\le cu$ 的定义知 $y\perp x$ 对每个 $x\in I_u$ 成立。取 $x_n\in I_u$ 趋于 $y$，由格运算连续性得 $|y|\wedge|y|=\lim_n(|y|\wedge|x_n|)=0$，故 $y=0$，即 $u$ 是弱序单位。

</div>

<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

**解答。** 若 $y\perp u$，则 $\min(|y(t)|,t)=0$ 几乎处处；由于 $t>0$ 几乎处处，必有 $y=0$，所以 $u$ 是弱序单位。任取 $f\in I_u$ 有 $|f(t)|\le ct$ 几乎处处。若 $c>0$，任给 $0<\varepsilon<1$，在 $0<t<\min(1,\varepsilon/c)$ 的正测度区间上，$|1-f(t)|\ge1-|f(t)|\ge1-\varepsilon$。所以 $\|1-f\|_\infty\ge1-\varepsilon$ 对所有正 $\varepsilon$ 成立，即至少为一。$c=0$ 时 $f=0$，也恰为一；距离下确界由 $f=0$ 达到。因此常量一到理想的距离等于一。对截断，

$$
1-1\wedge nu=\max(1-nt,0).
$$

其本质上确界为一（对任意 $0<\varepsilon<1$，$0<t<\varepsilon/n$ 给函数值大于 $1-\varepsilon$）。故 $\|1-1\wedge nu\|_\infty=1$。尽管误差函数几乎处处单调下降到零，但误差的原范数不趋零，因为 $L^\infty$ 的范数不具有序列序连续性。

</div>

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

**解答。** 对正泛函 $g$，由于 $-|x|\le x\le|x|\le\|x\|e$，有 $|g(x)|\le g(|x|)\le\|x\|g(e)$，故 $g$ 连续且 $\|g\|\le g(e)$。而 $\|e\|=1$，在 $e$ 处取等得到 $\|g\|=g(e)$。若 $x\ge0$ 非零，Hahn–Banach 给出范数为一的 $h$ 使 $h(x)=\|x\|$。取第97章构造的对偶模 $|h|$，它为正，满足 $\||h|\|=\|h\|=1$，因而 $|h|(e)=1$，是态。又 $|h|(x)\ge h(x)=\|x\|$ 且由范数至多 $\|x\|$，所以恰取得 $\|x\|$。任意态 $f$ 都满足 $f(x)\le\|x\|$，故 $\|x\|=\max_{f\in S(X)}f(x)$。对零向量等式亦成立，态空间的非空性可由 $x=e$ 的论证得到。

</div>

<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

**解答。** 对正 $z$，$z\wedge nu$ 随 $n$ 递增且以 $z$ 为上界，由 $f$ 正性知 $f(z\wedge nu)$ 单调递增、上界为 $f(z)$，故 $0\le g(z)\le f(z)$。对正 $z,w$，使用正分解不等式

$$
(z+w)\wedge nu\le z\wedge nu+w\wedge nu\le(z+w)\wedge 2nu.
$$

应用 $f$ 并取极限，由偶数指标集的共尾性，得 $g(z+w)=g(z)+g(w)$。对 $\lambda>0$，$(\lambda z)\wedge nu=\lambda(z\wedge(n/\lambda)u)$；参数列与正整数共尾，得到 $g(\lambda z)=\lambda g(z)$，零标量也成立。对一般 $x=x_1-x_2$（$x_i\ge0$），定义 $g(x)=g(x_1)-g(x_2)$。如果 $x=y_1-y_2$，则 $x_1+y_2=y_1+x_2$，由可加性知定义独立于选择。由正锥上的可加性与正齐次性得到线性延拓；且 $g,f-g$ 均正，因为正锥上 $0\le g\le f$。对任意 $x$，$|g(x)|\le g(|x|)\le f(|x|)\le\|x\|$，故连续。

</div>

<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

**解答。** 反设不交正向量 $u,v$ 均满足 $f(u),f(v)>0$。按前题由 $u$ 构造 $g$，则 $g(u)=f(u)$，而 $v\wedge nu=0$ 对所有 $n$ 成立，所以 $g(v)=0$。因此两个正泛函 $g$ 和 $f-g$ 都非零，后者在 $v$ 上取 $f(v)>0$。令 $\alpha=g(e)$，由第一题可知 $0<\alpha<1$。令 $f_1=g/\alpha$、$f_2=(f-g)/(1-\alpha)$，二者均为态，且在 $v$ 上评价不同。于是 $f=\alpha f_1+(1-\alpha)f_2$ 为严格凸组合，这与 $f$ 为极端态矛盾。故极端态不可能在一对不交正元素上同时为正。对任意 $x$ 的正负部分解 $x=x^+-x^-$，二者不交，所以 $f(x^+),f(x^-)$ 至少一个为零，得到 $f(|x|)=f(x^+)+f(x^-)=|f(x^+)-f(x^-)|=|f(x)|$，即保持格模。

</div>

<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

**解答。** 假设态 $f$ 保持格模且 $f=\alpha g+(1-\alpha)h$，其中 $0<\alpha<1$，$g,h$ 也为态。若 $f(y)=0$，则 $f(|y|)=0$，由正性及严格为正的组合系数，$g(|y|)=h(|y|)=0$，从而 $g(y)=h(y)=0$。任取 $x$，令 $y=x-f(x)e$，它满足 $f(y)=0$，故 $g(x)=g(y)+f(x)g(e)=f(x)$，同理 $h(x)=f(x)$。因此 $f$ 是极端态。关于范数表示，第一题给出 $A_x=\{f\in S(X):f(|x|)=\|x\|\}$ 非空，它是紧凸态空间的弱星闭凸子集；若严格凸组合属于 $A_x$，两个态都必须在 $|x|$ 处取最大值，因此 $A_x$ 是面。由 Krein–Milman 定理 $A_x$ 有极点，由面的性质，该极点亦为整个态空间的极点。按第三题，它保持格模，于是 $|f(x)|=f(|x|)=\|x\|$。故任意向量的范数等于某个极端态评价值的绝对值。

</div>

<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

**解答。** 对逐坐标格，线性泛函写作 $f(x)=a_1x_1+a_2x_2+a_3x_3$，正性要求 $a_i\ge0$；归一化要求 $a_1+2a_2+3a_3=1$。因此令 $\lambda_i=e_i a_i$（这里 $e_i$ 为序单位 $e$ 的第 $i$ 坐标），则全部态恰为

$$
f(x)=\lambda_1x_1+\lambda_2x_2/2+\lambda_3x_3/3,
\qquad \lambda_i\ge0,\quad\sum_i\lambda_i=1.
$$

权重向量 $(\lambda_1,\lambda_2,\lambda_3)$ 构成标准概率单纯形；每个顶点无法表示为两个不同权重向量的严格凸组合，而若两个坐标均为正，则在这两坐标间增减充分小的同一正数，可将原权重表示成两个不同权重的中点。因此极点恰为三个坐标顶点，依次对应 $f_1(x)=x_1,f_2(x)=x_2/2,f_3(x)=x_3/3$。又由序单位范数定义，$\|x\|_e=\max_i|x_i|/e_i$。代入题设向量得 $\|x\|_e=\max(1,3/2,5/3)=5/3$；第三个极端态的评价为 $-5/3$，绝对值等于此范数，其余两个评价值的绝对值均严格较小，故第三个极端态唯一达到最大绝对评价。

</div>

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

**解答。** 上一章证明 $K$ 是所有保持格模的态的集合。对固定 $x$，约束 $f(|x|)=|f(x)|$ 是弱星闭条件，因为两边均为弱星连续的实值函数。故满足全部闭条件的集合 $K$ 为紧态空间 $S(X)$ 的闭子集，因而为非空紧 Hausdorff 空间（非空性由极端态存在性得到）。对任意 $x$，$Jx(f)=f(x)$ 为弱星连续的函数，所以属于 $C(K)$。$J$ 线性且 $Je=1$；由极端态确定范数，$\|Jx\|_\infty=\sup_{f\in K}|f(x)|=\|x\|$，故它等距单射。又 $J|x|(f)=f(|x|)=|f(x)|=|Jx(f)|$，所以保持格模，进而保持最大值、最小值。最后若 $Jx_n$ 在一致范数下收敛于 $g$，由等距性知 $(x_n)$ 为 $X$ 中的 Cauchy 列，由完备性可得极限 $x$。由连续性 $Jx_n\to Jx$，所以 $g=Jx$，像闭。

</div>

<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

**解答。** 设 $V$ 含常数，是分离点的实向量子格。给定 $h\in C(K)$、$\varepsilon>0$，对任意 $a,b$，当 $a\ne b$ 时选 $v\in V$ 且 $v(a)\ne v(b)$，对 $v$ 作仿射调整得到 $v_{a,b}\in V$ 在两点分别等于 $h(a),h(b)$；当两点相同时可直接取相应常数。固定 $a$，每个 $b$ 的一个邻域内 $v_{a,b}>h-\varepsilon$，这些邻域覆盖紧空间，取有限子覆盖并令 $g_a$ 为所选函数的逐点最大值。该函数属于 $V$，处处 $g_a>h-\varepsilon$，且 $g_a(a)=h(a)$。因连续性，在 $a$ 的邻域内 $g_a<h+\varepsilon$。当 $a$ 遍历空间时，再取有限邻域子覆盖，令 $g$ 为对应有限个 $g_a$ 的最小值。它仍在 $V$，并在每个点满足 $h-\varepsilon<g<h+\varepsilon$，所以 $\|h-g\|_\infty\le\varepsilon$，得到所需稠密性。

在第一题的 $JX$ 中，包含由 $e$ 的实数倍给出的全部常数函数；不同泛函 $f_1,f_2$ 在某 $x$ 上不同，故相应的 $Jx$ 分离它们；且 $JX$ 是向量子格。因此上述引理说明 $JX$ 稠密。且由第一题知其为闭集，故 $JX=C(K)$，完成表示定理。

</div>

<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

**解答。** $u=(1/n)$ 的主理想由条件 $\sup_n n|x_n|<\infty$ 刻画，序单位范数正是 $\|x\|_u=\sup_n n|x_n|$。定义 $J:I_u\to\ell^\infty$ 为 $(Jx)_n=nx_n$；它线性、保持格模，且 $\|Jx\|_\infty=\|x\|_u$。给定任意有界数列 $y$，令 $x_n=y_n/n$，则 $x_n\to0$，并满足 $|x_n|\le\|y\|_\infty/n$，故 $x\in I_u$ 且 $Jx=y$。故该映射为等距格同构。$c_0$ 的原范数为 $\sup_n |x_n|$，而非 $\sup_n n|x_n|$，因此新范数下的完备性和同构并不蕴涵理想在原范数下是整个 $c_0$。例如 $x_n=n^{-1/2}$ 属于 $c_0$ 而不满足 $\sup n|x_n|<\infty$，故不属于 $I_u$。

</div>

<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

**解答。** 每个点评价 $\delta_a$ 都为正、将常函数一映为一，并且 $\delta_a(|h|)=|\delta_a(h)|$，故由上一章为极端态。反之，设 $f$ 为极端态，已知它保持格模。任取有限多个连续函数 $h_1,\ldots,h_m$，令 $g=\sum_i |h_i-f(h_i)\mathbf1|$。由格模保持与线性性，$f(g)=0$。若 $g$ 在紧空间处处严格正，则有 $g\ge\varepsilon\mathbf1$ 对某个 $\varepsilon>0$，推出 $f(g)\ge\varepsilon$，矛盾。因此存在一点 $a$ 使 $g(a)=0$，即同时有 $h_i(a)=f(h_i)$。所以由所有连续函数 $h$ 确定的闭集 $\{a:h(a)=f(h)\}$ 具有有限交性质，紧性保证存在一点 $a$ 属于全部这些闭集。于是 $f(h)=h(a)$ 对所有 $h$ 成立，即为点评价。点的唯一性由连续函数能分离紧 Hausdorff 空间的不同点得到。映射 $a\mapsto\delta_a$ 连续（每个 $h$ 的评价函数即 $h(a)$，且弱星拓扑由这些评价确定），并为从紧空间到 Hausdorff 空间的双射，故是同胚。

</div>

<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

**解答。** 对任意 $h\in C(K)$，$-\|h\|_\infty\mathbf1\le h\le\|h\|_\infty\mathbf1$，应用正且保单位的 $T$ 得 $-\|h\|_\infty\mathbf1\le Th\le\|h\|_\infty\mathbf1$。于是 $\|T\|\le1$，取常函数一即得反向界。若还保持格模，任给 $b\in L$，$f_b(h)=(Th)(b)$ 为正线性、归一化、保持格模的态，所以是极端态。由上一题唯一存在 $\phi(b)\in K$ 使 $(Th)(b)=h(\phi(b))$ 对每个 $h$ 成立，亦即 $Th=h\circ\phi$。$b\mapsto f_b$ 弱星连续（所有评价 $Th(b)$ 连续），再利用 $K$ 与其点评价空间的同胚，$\phi$ 连续。

对题设平均算子 $Th(t)=(h(t)+h(1-t))/2$，连续性、实线性性、正性及保单位均直接成立。取 $h(t)=t-1/2$，则 $h(1-t)=-h(t)$，故 $Th=0$；而 $|h(1-t)|=|h(t)|$，所以 $T|h|(t)=|t-1/2|$，该连续函数不恒为零（例如在 $t=0$ 处为 $1/2$）。因此 $T|h|\ne|Th|$，故 $T$ 不是格同态，也不是单个连续映射的拉回。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

对于任意正分解 $x=u-v$，定义 $\phi(x)=\|u\|-\|v\|$。若另有正分解 $x=u'-v'$ 时，$u+v'=u'+v$，由 AL 范数在正锥上的可加性得 $\|u\|+\|v'\|=\|u'\|+\|v\|$，故定义与分解无关。对两向量取正分解并分别相加，得到 $\phi$ 可加；对于非负实数的齐次性由范数齐次性得到，负标量可通过交换正分解的两个分量处理。故 $\phi$ 为线性泛函。取 $x=x^+-x^-$，得到所述公式。因为 $|x|=x^++x^-$ 且两项非负，

$$
|\phi(x)|\le\|x^+\|+\|x^-\|=\||x|\|=\|x\|.
$$

对正向量 $v$，$\phi(v)=\|v\|\ge0$，所以 $\phi$ 正、连续且 $\phi(|x|)=\|x\|$。若空间非零，取非零正向量（例如非零向量的格模）并归一化为单位向量，则泛函取值为一，从而范数恰为一。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

对于递增正列 $(x_n)$，当 $m\ge n$，$x_m=x_n+(x_m-x_n)$ 为正和，故 $\|x_m-x_n\|=\|x_m\|-\|x_n\|$。范数序列递增且有界，因而右端趋零，由完备性得到范数极限 $x$。对固定 $n$，所有 $m\ge n$ 都有 $x_m-x_n\ge0$；令 $m\to\infty$，由正锥闭性得 $x-x_n\ge0$。另一方面若 $y$ 是该列的共同序上界，则 $y-x_n\ge0$，令 $n\to\infty$ 得 $y-x\ge0$。故 $x=\sup_n x_n$。对于有序上界 $y$ 的可数非空集合 $\{a_1,a_2,\ldots\}$，令 $z_n=(a_1\vee\cdots\vee a_n)-a_1$，它递增且满足 $0\le z_n\le y-a_1$。由前面结论 $z_n$ 有序上确界和范数极限 $z$，则 $a_1+z$ 是原集合的最小上界，因为有限格上确界列有相同的共同上界。故序列 Dedekind 完备性成立。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

令 $x_n=x\wedge ne$，则 $0\le x_n\le x$ 且递增，故第二题给出范数极限 $p=\sup_n x_n$。设 $h=(x-p)\wedge e$。因 $x_n+h\le p+(x-p)=x$，且 $x_n+h\le ne+e=(n+1)e$，所以 $x_n+h\le x_{n+1}\le p$。令 $n\to\infty$，由正锥闭性得到 $p+h\le p$，故 $h=0$，由弱单位性质 $x-p=0$。故 $x_n\to x$ 于原范数，并且每个 $x_n\in I_e$。对任意实向量 $x$，分别将 $x^+,x^-$ 按上述方式截断并取差；两个截断都在主理想中，差也在主理想中，并在范数下趋于 $x$。因此主理想稠密。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

在 $I_e$ 上赋予序单位范数，由第102章得到等距格同构 $J:I_e\to C(K)$、$Je=1$。第一题的泛函 $\phi$ 在 $I_e$ 上关于该范数连续，因为 $|x|\le\|x\|_e e$ 导出 $|\phi(x)|\le\|x\|_e\phi(e)$。于是 $\phi\circ J^{-1}$ 是正连续泛函，由 Riesz–Markov 定理表示为有限正正则测度 $\mu$，并且 $\mu(K)=\phi(e)=\|e\|$。利用格模保持性，

$$
\|x\|=\phi(|x|)=\int J|x|\,d\mu=\int|Jx|\,d\mu.
$$

因此视 $Jx$ 为 $L^1$ 等价类，映射对原范数等距。第三题说明 $I_e$ 在原空间稠密，所以此映射唯一延拓为等距线性映射 $\widehat J:X\to L^1(\mu)$，且像闭。正则有限测度下连续函数在 $L^1$ 中稠密：对 Borel 集作紧集内近似及开集外近似，再利用 Urysohn 引理构造指标函数的连续近似，从而得到简单函数的连续近似。像已包含全部连续函数的等价类，故像既稠密又闭，故延拓为满射。最后格模连续性使延拓保持格模，满射及单射性又使逆保持格模。这就是原 AL 空间的等距格同构。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

$e(t)=t$ 在 $(0,1)$ 上几乎处处严格正。若 $x\ge0$ 且 $x\wedge e=0$，则 $\min(x(t),t)=0$ 几乎处处成立，因 $t>0$ 可得 $x=0$，故 $e$ 为弱单位。若 $e$ 为序单位，则常函数 $1$ 由 $ce$ 序支配，对某个有限 $c\ge0$ 成立。$c=0$ 显然不可能；若 $c>0$，在正测度区间 $(0,\min(1,1/(2c)))$ 上有 $ct<1$，同样矛盾。故 $e$ 并非序单位。对任意正整数 $n$，截断误差为 $(1-nt)_+$，其积分为

$$
\|1-(1\wedge nt)\|_1=\int_0^{1/n}(1-nt)dt=\frac{1}{2n}.
$$

截断 $1\wedge nt$ 在 $I_e$ 中并按原范数收敛至常函数一，但常数一自身不属于 $I_e$。第三题给出全空间的稠密性，该反例表明稠密不意味着主理想等于全空间。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

由主带定义 $B_u=D_u^\perp$，$D_u=\{u\}^\perp$，若 $x\in (B_u)_+$ 且 $x\wedge u=0$，则 $x\in B_u\cap D_u=\{0\}$，因此 $u$ 为主带弱单位。由第99章，$x=P_ux+(I-P_u)x$，两项分别在 $B_u,D_u$，故互相不交。由104.1：不交向量的各正负部两两不交，其两个正和与两个负和也不交，由正向量 $v,w$ 的恒等式 $|v-w|=v+w-2(v\wedge w)$ 得不交向量的格模相加，

$$
|x|=|P_ux|+|(I-P_u)x|.
$$

第一项格模属于序理想 $B_u$，第二项格模属于 $D_u$，应用 $P_u$ 即得 $P_u|x|=|P_ux|$。同理补投影也保持格模。由 AL 范数对正和可加，再用 Banach 格范数的模不变性，得到 $\|x\|=\|P_ux\|+\|(I-P_u)x\|$。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

若 $i\ne j$，$u_j\perp u_i$ 表示 $u_j\in D_{u_i}$。所以任意 $x\in B_i=D_{u_i}^\perp$ 都与 $u_j$ 不交，因而 $x\in D_{u_j}$。由于 $B_j=D_{u_j}^\perp$，可知任何 $x\in B_i$ 和 $y\in B_j$ 都不交。同时 $B_i\subseteq D_{u_j}=\ker P_j$，因此 $P_jP_i=0$；交换指标也有 $P_iP_j=0$。对 $x\ge0$，$0\le P_ix\le x$，且这些项两两不交。有限个两两不交的正向量之和等于其格上确界（利用不交正向量的 $a+b=a\vee b$，再归纳），故任意有限集合 $E\subset I$ 有 $0\le\sum_{i\in E}P_ix\le x$。由 AL 范数可加和单调性，$\sum_{i\in E}\|P_ix\|\le\|x\|$。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

先设 $x\ge0$。由第二题，非负族 $(\|P_ix\|)$ 的有限部分和均以 $\|x\|$ 为上界，故对每个整数 $k\ge1$，至少 $1/k$ 的项只可能有限个；所有正项为这些有限集合的可数并。于是只有可数多个非零投影，其范数和有限。利用完备性，任意枚举后的级数 $\sum_iP_ix$ 绝对范数收敛到 $p$，并由有限和的序界及正锥闭性知 $0\le p\le x$。对任意固定 $j$，$P_j$ 连续且 $P_jP_i=0$ 若 $i\ne j$、$P_j^2=P_j$，故 $P_jp=P_jx$。差 $r=x-p\ge0$ 因而在每个 $P_j$ 的核内，即 $r\perp u_j$ 对全部 $j$ 成立。如果 $r\ne0$，则可将其加入原极大不交族，与极大性矛盾。所以 $p=x$。范数可加性及范数连续性进一步给 $\|x\|=\sum_i\|P_ix\|$。对任意实向量 $x$，分别应用于 $x^+,x^-$，两者的投影支撑的并仍可数且级数绝对可和，相减得投影分解。由第一题 $P_i$ 保持格模，对 $|x|$ 使用范数和公式，得到 $\|x\|=\sum_i\|P_i|x|\|=\sum_i\|P_ix\|$。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

定义 $\mathcal X=\{(x_i):x_i\in B_i,\sum_i\|x_i\|<\infty\}$，逐坐标格运算、范数为上述和。映射 $Tx=(P_ix)_i$ 由第一题保持格模且线性，由第三题等距。对给定 $(x_i)\in\mathcal X$，非零坐标至多可数，级数 $\sum_i x_i$ 绝对范数收敛，设和为 $x$，由投影的连续性及相互乘积为零得 $P_ix=x_i$，所以 $T$ 满射。对每个带弱单位的主带，第一百零三章得到 $B_i\cong L^1(\mu_i)$ 的等距格同构。

在不交并 $K=\bigsqcup_iK_i$ 定义由各分量可测性确定的 $\sigma$-代数，并令 $\mu(E)=\sum_i\mu_i(E\cap K_i)$。对于不交可数族 $E_n$，

$$
\sum_i\mu_i((\bigcup_nE_n)\cap K_i)=\sum_i\sum_n\mu_i(E_n\cap K_i)=\sum_n\sum_i\mu_i(E_n\cap K_i).
$$

非负项迭代和都等于有限子矩形和的上确界（固定有限外层指标后，内层有限部分和可用其有限并同时逼近），故无需 $I$ 可数。于是 $\mu$ 满足可数可加性，且 $\mu(\varnothing)=0$，为测度。积分公式对指标函数及非负简单函数由定义和有限求和成立；对非负可测函数以递增简单函数逼近，由单调收敛定理及非负和与单调极限可交换得出（固定有限指标集可将单调极限与有限和交换，再交换两个上确界）。据此，对 $|f|$ 应用积分公式，得 $\|f\|_{L^1(\mu)}=\sum_i\|f|_{K_i}\|_{L^1(\mu_i)}$。限制映射保持格模并对等价类良定义，因为 $\mu(E)=0$ 恰当各 $\mu_i(E\cap K_i)=0$。任意范数可和的分量等价类族可选代表函数并拼接，由逐分量可测及积分公式知其属于 $L^1(\mu)$，故限制映射满射。于是得到所需等距格同构。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

标准基的各向量各有唯一非零坐标且坐标互异，因此两两不交。任意非零正向量 $x$ 至少有一个正坐标 $x_i>0$，其与 $e_i$ 的格交在该坐标为 $\min(x_i,1)>0$，不可能与所有基向量不交。所以该族极大。任意候选弱单位 $u\in\ell^1(I)_+$ 的非零支撑至多可数：每个集合 $\{i:u_i\ge1/k\}$ 都有限，且它们的并包含全部正支撑。因为 $I$ 不可数，选取支撑外的 $j$，则 $e_j\ne0$ 且 $e_j\wedge u=0$，故 $u$ 不是弱单位。计数测度的有限测度集合必须为有限集合；可数个有限集合的并至多可数，不能覆盖不可数集 $I$，故计数测度不是 $\sigma$ 有限。

</div>

## 第一百零五章

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

对 $x,y\ge0$，$x\vee y\le c e$ 等价于 $x\le ce$ 且 $y\le ce$。若范数为序单位范数，定义为满足该序界的正数 $c$ 的下确界，由此

$$
\|x\vee y\|_e=\max(\|x\|_e,\|y\|_e).
$$

故为 AM 空间。对 $c_0$，非负序列逐项取最大，$\sup_j\max(x_j,y_j)=\max(\sup_jx_j,\sup_j y_j)$，故其范数满足 AM 条件。若一个候选序单位 $e\in(c_0)_+$ 某个坐标为零，则该坐标标准基无法被任何倍数 $ce$ 序支配；若所有项严格正，则 $e_j\to0$，而 $x_j=\sqrt{e_j}$ 仍属于 $c_0$，比值 $x_j/e_j=1/\sqrt{e_j}\to\infty$，不可能存在有限的统一控制常数。因此 $c_0$ 无序单位。

</div>

<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

在非零 AL 空间，$\phi(x)=\|x^+\|-\|x^-\|$ 是正泛函且 $\|\phi\|=1$，$\phi(u)=\|u\|$ 对 $u\ge0$ 成立。故对 $f\in X^*,u\ge0$，$|f(u)|\le\|f\|\phi(u)$，即序关系 $-\|f\|\phi\le f\le\|f\|\phi$。这等价于 $|f|\le\|f\|\phi$，所以 $\phi$ 是序单位。反过来若 $|f|\le c\phi$，则对偶格的范数单调性给 $\|f\|=\||f|\|\le c\|\phi\|=c$。因此

$$
\inf\{c\ge0:|f|\le c\phi\}=\|f\|,
$$

对偶范数正是序单位范数，第一题推出 $X^*$ 具有 AM 条件。

</div>

<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

若 $f$ 正，则对任意 $x$，由 $-|x|\le x\le|x|$ 得 $|f(x)|\le f(|x|)$，故其范数等于正单位球上取值的上确界。给定两个正泛函 $f,g$，对任意 $\varepsilon>0$，选择正单位球内向量 $x,y$ 满足 $f(x)>\|f\|-\varepsilon$、$g(y)>\|g\|-\varepsilon$。由 AM 条件得 $z=x\vee y$ 的范数至多一，且 $z\ge x,y$。因此

$$
\|f+g\|\ge(f+g)(z)\ge f(x)+g(y)>\|f\|+\|g\|-2\varepsilon.
$$

令 $\varepsilon\to0$，并应用三角不等式，得到 $\|f+g\|=\|f\|+\|g\|$ 对所有正泛函成立。故对偶格 $X^*$ 满足 AL 条件，不需要先假设原 AM 空间有序单位。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

对任意 $f\in X_+^*$，双对偶格模定义给

$$
|Jx|(f)=\sup\{|g(x)|:g\in X^*, |g|\le f\}\le f(|x|).
$$

设 $x\ne0$，$p(y)=f(|y|)$ 为连续半范数（次可加性由格三角不等式及 $f$ 正推出）。在 $\mathbb Rx$ 上定义线性泛函 $g_0(tx)=t f(|x|)$，有 $|g_0(tx)|=p(tx)$。Hahn–Banach 定理给延拓 $g$ 满足 $g(y)\le p(y)$ 对所有 $y$ 成立；应用于 $-y$ 得 $|g(y)|\le p(y)\le\|f\|\|y\|$，因此该泛函属于 $X^*$。若 $u\ge0$，对于所有 $|y|\le u$，$|g(y)|\le f(|y|)\le f(u)$，取上确界得 $|g|(u)\le f(u)$，从而 $|g|\le f$。此 $g$ 满足 $|g(x)|=f(|x|)$，故上确界达到并等于 $f(|x|)=J|x|(f)$。对于 $x=0$ 直接成立。由正泛函生成对偶格的线性空间，这证明作为双对偶泛函 $|Jx|=J|x|$，且格上、下确界由格模表达，故规范嵌入保持格运算。

</div>

<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

第二题已经证明 $X$ 为 AL 则 $X^*$ 为 AM，第三题证明 $X$ 为 AM 则 $X^*$ 为 AL。若 $X^*$ 为 AM，第三题应用于 $X^*$ 得 $X^{**}$ 为 AL；第四题的规范嵌入使 $X$ 等距格同构于 $X^{**}$ 的向量子格，正锥范数可加性限制于该子格仍成立，所以 $X$ 为 AL。同样若 $X^*$ 为 AL，第二题给 $X^{**}$ 为 AM，其等距格子空间 $X$ 也满足 AM 条件。对经典实序列空间 $\ell^1$，正范数泛函为 $\phi(x)=\sum_j x_j$，在对偶 $\ell^\infty$ 中由常数一序列表示。对任意对偶系数序列 $a$，其格模逐坐标为 $|a_j|$，满足 $|a|\le c\mathbf1$ 的最小 $c$ 恰为 $\sup_j|a_j|$，由此验证对偶的序单位范数。上述论证仅使用 $(\ell^1)^*=\ell^\infty$，不意味着 $(\ell^\infty)^*$ 恰为 $\ell^1$。

</div>

## 第一百零六章

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

由第103章，主理想 $I_e$ 与 $C(K;\mathbb R)$ 等距格同构（序单位范数），并且原空间 $X$ 等距格同构于有限正正则测度的 $L^1(K,\mu)$。若 $K$ 有限，$C(K;\mathbb R)$ 有限维，因此 $I_e$ 在原 AL 范数中为闭子空间；因其稠密，$X=I_e$ 有限维，矛盾。若 $O\subset K$ 为非空开集，取 $q\in O$，选开集 $W$ 使 $q\in W\subset\overline W\subset O$，由 Urysohn 引理得到在 $q$ 取一、在 $K\setminus W$ 上为零的非负连续函数 $h\le1$。其支撑包含于 $O$，且 $h$ 的 $L^1$ 范数等于相应非零主理想元素在原 AL 范数下的范数，故 $0<\int h\,d\mu\le\mu(O)$。

无限紧 Hausdorff 空间有聚点 $p$；否则每个点有单点开邻域，空间离散且紧，必有限。令 $V_1=K$，递归在 $V_n$ 内另选一点，再取分别包含 $p$ 和另一点的互不交开邻域 $V_{n+1},O_n$，均限制在 $V_n$ 内。各 $O_n$ 两两不交且非空，因此 $\mu(O_n)>0$。令 $e_n=\mathbf1_{O_n}/\mu(O_n)$，在 $L^1$ 中均为非负范数一向量且两两不交。应用等距格同构的逆映射，即得原空间中的相应序列。

</div>

<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

第104章给出非零 AL 空间关于极大两两不交正族 $(u_i)_{i\in I}$ 的主带直和表示 $X\cong(\bigoplus_i B_i)_{\ell^1}$。若 $I$ 无限，选取可数无穷个互异指标，将对应非零正向量按原范数归一化，即得所求不交序列。若 $I$ 有限，则因为 $X$ 无限维，至少一个 $B_i$ 无限维，否则有限个有限维向量空间的直和有限维。在主带 $B_i$ 中，$u_i$ 是弱单位，由第一题可构造两两不交的范数一正向量序列。主带为原空间的向量子格，故这些向量在 $X$ 中也是不交正向量。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

设 $(e_j)$ 为两两不交非负向量并且各 $\|e_j\|=1$。对任意有限实系数族，格模相加公式给 $|\sum_j a_je_j|=\sum_j|a_j|e_j$，由 AL 范数可加得

$$
\left\|\sum_j a_j e_j\right\|=\sum_j|a_j|.
$$

对 $a\in\ell^1$，由原空间的完备性级数 $\sum_j a_je_j$ 绝对范数收敛，定义 $Sa$ 为其和。从有限和公式及范数连续性得到 $\|Sa\|=\|a\|_1$，因此它线性、等距、单射。由格模连续性，在有限和的模恒等式中取范数极限，得到 $|Sa|=S|a|$，所以它保持格模。$\ell^1$ 完备且 $S$ 等距，故像在 $X$ 中闭，并为向量子格。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

由正范数泛函 $\phi$ 与主带投影 $P_j$ 的格模保持性，$|\phi(P_jx)|\le\phi(P_j|x|)=\|P_j|x|\|$。对于正向量 $|x|$，投影部分两两不交且各自不超过 $|x|$，有限和等于格上确界并不超过 $|x|$；对有限和应用 AL 范数可加性，再取上确界，得 $\sum_j|\phi(P_jx)|\le\|x\|$。所以 $Rx=(\phi(P_jx))_j$ 定义范数不超过一的正线性算子 $X\to\ell^1$。因 $P_i e_j=0$ 若 $i\ne j$、$P_j e_j=e_j$，且 $\phi(e_j)=1$，故 $RS=I$（先在有限支撑向量上验证，再连续延拓）。令 $Q=SR$，则 $Q^2=Q$、像为 $S(\ell^1)$、由两算子的正性知其为正，$\|Q\|\le1$，而 $Qe_1=e_1$ 给 $\|Q\|=1$。例子：在 $\ell^1(\{1,2\})$ 只取单个非负范数一向量 $e=(1/2,1/2)$。其主带为整个空间，$P_e=I$，$\phi(x)=x_1+x_2$。故 $Qx=(x_1+x_2)e$。当 $x=(1,-1)$，$Qx=0$ 而 $Q|x|=(1,1)$，故该投影不保持格模。

</div>

<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

在 $\ell^\infty$ 中，$c_0$ 为闭线性子空间，而常数一序列到 $c_0$ 的一致距离为一。故在 $c_0+\mathbb R\mathbf1$ 上定义 $f_0(y+t\mathbf1)=t$ 是良定义的有界线性泛函：$y_j+t\to t$ 说明 $|t|\le\|y+t\mathbf1\|_\infty$。Hahn–Banach 延拓得到 $f\in(\ell^\infty)^*$，满足 $f|_{c_0}=0$ 且 $f(\mathbf1)=1$。若它是 $\ell^1$ 的规范双对偶像，则存在 $a\in\ell^1$ 使对任意 $y\in\ell^\infty$，$f(y)=\sum_j a_jy_j$。取每个标准坐标向量（都在 $c_0$）得到 $a_j=0$ 对所有 $j$，与 $f(\mathbf1)=1$ 矛盾。因此 $\ell^1$ 不自反。由第三题任意无限维 AL 空间含闭等距 $\ell^1$ 子空间，而自反空间的闭子空间自反，故它不自反。反向有限维 Banach 空间均自反，所以AL 空间自反当且仅当有限维。

</div>

## 第一百零七章

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

无限紧 Hausdorff 空间 $K$ 存在非孤立点 $p$，否则全空间离散，离散紧空间必有限。取 $V_1=K$，在含 $p$ 的开邻域 $V_n$ 内选另一个点 $p_n$，然后利用 Hausdorff 性取两个互不相交、均在 $V_n$ 内的开邻域 $O_n$（含 $p_n$）和 $V_{n+1}$（含 $p$）。所有后续 $O_j$ 都在 $V_{n+1}$ 内，故 $O_n$ 两两不交。由紧 Hausdorff 空间的正规性，取开集 $W_n$ 使 $p_n\in W_n\subset\overline W_n\subset O_n$，再应用 Urysohn 引理分离闭点 $\{p_n\}$ 和闭集 $K\setminus W_n$，得到 $0\le e_n\le1$、$e_n(p_n)=1$、在 $K\setminus W_n$ 为零的连续函数。支撑包含于 $\overline W_n$，从而包含于 $O_n$。

任意有限实系数组合 $\sum_n a_ne_n$ 在每个点至多一个项非零，所以绝对值不超过 $\max_n|a_n|$。在取得最大系数的 $p_n$ 处函数值恰为 $a_n$，因此范数等于 $\max_n|a_n|$。

</div>

<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

对 $a=(a_n)\in c_0$，由第一题，任意有限尾和的范数为该段系数绝对值的最大值。因 $a_n\to0$，有限部分和为一致 Cauchy 列，于是 $\sum_n a_ne_n$ 一致收敛到连续函数 $J(a)$。由有限和的线性性及极限运算知该映射线性。有限部分和的范数趋于 $\|a\|_\infty$，又因范数连续，故 $\|J(a)\|_\infty=\|a\|_\infty$。每个点至多一个 $e_n$ 非零且 $e_n\ge0$，故 $|J(a)|=J(|a|)$，它是格同态。$c_0$ 完备，由等距性知像为闭集。

根据第102章，带序单位的无限维 AM 空间等距格同构于某无限 $K$ 的 $C(K)$，因而含有上述闭 $c_0$ 子空间。$c_0^*$ 为 $\ell^1$，其对偶为 $\ell^\infty$，而 $c_0$ 的规范嵌入在此识别下不是满射（比如恒一序列不趋零），所以 $c_0$ 不自反。自反 Banach 空间的闭子空间自反，故原 AM 空间不能自反。有限维空间则均自反。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

设原点列为 $r_n\to p$ 且 $r_n$ 彼此不同、均不等于 $p$。令 $V_1=K$。在每一步，$V_n$ 是含 $p$ 的开邻域，包含序列充分靠后的全部点，故可选新峰点 $p_n=r_{j_n}\in V_n$（$j_n$ 严格递增）。为 $p_n$ 与 $p$ 分别选取 $V_n$ 内两个互不相交的开邻域 $O_n,V_{n+1}$。由归纳，$O_n$ 两两不交且不含 $p$；所选子列仍趋于 $p$。第一题构造的峰函数满足 $e_n(p_n)=1$、$e_n(p)=0$、$e_n(p_m)=0$ 对 $m\ne n$。

令 $(Af)_n=f(p_n)-f(p)$。连续性保证其趋于零，故 $A:C(K)\to c_0$ 良定义；且该映射线性且 $\|Af\|_\infty\le2\|f\|_\infty$。对 $a\in c_0$，$J(a)(p_n)=a_n$、$J(a)(p)=0$，因此 $AJ=I$。所以 $P=JA$ 满足 $P^2=J(AJ)A=JA=P$，像包含于 $Y$ 且在 $Y$ 上恒等；像恰为 $Y$。因为 $J$ 等距，$\|P\|\le2$。即得所求投影。

</div>

<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

给定有界投影 $Q:C(K)\to Y$，定义 $\lambda_n(f)=(J^{-1}Qf)_n$。由于 $J^{-1}$ 是等距、坐标评价泛函的范数为一，故 $\|\lambda_n\|\le\|Q\|$。$Qe_n=e_n$，因此 $\lambda_n(e_n)=1$。而 $J^{-1}Q\mathbf1$ 属于 $c_0$，即有 $\lambda_n(\mathbf1)\to0$。由 $0\le e_n\le1$ 知 $\|\mathbf1-2e_n\|_\infty\le1$，故

$$
2=\lim_{n\to\infty}|\lambda_n(\mathbf1)-2|
=\lim_{n\to\infty}|\lambda_n(\mathbf1-2e_n)|
\le\|Q\|.
$$

若另有正性，$e_n\le\mathbf1$ 会给 $Qe_n=e_n\le Q\mathbf1$。在峰值点 $p_n$ 处取值得 $1\le(J^{-1}Q\mathbf1)_n$，每个坐标皆如此，与该序列趋零矛盾。因此正投影不可能存在。

</div>

<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

集合 $K$ 中所有 $1/n$ 都为孤立点，唯一聚点为零。在孤立点的函数值可任意取定，只需 $f(1/n)\to f(0)$ 即保证在零点连续。因此 $C(K)$ 等距识别为实收敛序列空间 $c$，以 $a_n=f(1/n)$ 表示，$f(0)=\lim a_n$。函数范数等于 $\sup_n|a_n|$（极限绝对值不超过此上确界）。

峰函数 $e_n$ 的闭线性张成空间就是 $f(0)=0$ 的子空间，亦即 $c_0$。显式投影为 $(Pa)_n=a_n-\lim_j a_j$，对应 $(Pf)(0)=0$、$(Pf)(1/n)=f(1/n)-f(0)$。它在 $c_0$ 上恒等，值总趋于零，且 $\|Pa\|_\infty\le2\|a\|_\infty$。

取收敛序列 $a=(1,-1,-1,\ldots)$，范数为一、极限为负一。则 $Pa=(2,0,0,\ldots)$，范数二，故 $\|P\|=2$。相应的范数达到函数为：$f(1)=1$，其余所有点函数值为负一。

</div>

## 第一百零八章

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

若 $a\in\ell^1(I)$，有限部分和的绝对值之和有统一上界。因而对每个正整数 $m$，满足 $|a_i|\ge1/m$ 的指标只有有限个，否则有限和可以任意大。取这些有限集的并得到至多可数的非零支撑。对弱零序列 $(a^{(n)})$，全部支持的并仍可数；若有限，弱零的逐坐标收敛推出范数趋零，否则枚举为自然数坐标。

假定存在 $\epsilon>0$ 与无穷多 $n$ 满足 $\|a^{(n)}\|_1\ge\epsilon$。设 $N_0=0$，递归先选 $n_j>n_{j-1}$ 在该无限子序列中并使 $\sum_{i\le N_{j-1}} |a_i^{(n_j)}|\le\epsilon/8$（每个固定坐标趋零），再用绝对可和性取 $N_j>N_{j-1}$ 使 $\sum_{i>N_j}|a_i^{(n_j)}|\le\epsilon/8$。故对应区块的绝对质量至少为 $3\epsilon/4$。在第 $j$ 个区块中，定义 $g_i=\overline{a_i^{(n_j)}}/|a_i^{(n_j)}|$ 若该坐标非零，零值与支持外均置零（实情形即使用符号）。该固定序列有界，故 $a\mapsto\sum_i g_i a_i$ 为连续泛函。它在第 $j$ 个已选向量上的取值实部至少为区块质量减去两边余量，即 $\epsilon/2$，不可能趋零，矛盾。所以弱零列范数趋零，减去弱极限即得 Schur 性质。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

若原子 $A_1,A_2$ 的交具有正测度，交作为两个原子的可测子集在两个原子中的测度均等于相应原子测度，故它们仅相差零测集合。否则两原子几乎处处不交。按零集等价选原子代表，对于每个 $k\ge1$，测度至少 $1/k$ 的代表个数有限（任意有限个的测度之和不能超过总测度）。各原子的测度均为正，因此它们的等价类至多为这些有限族的可数并。按序从每个代表删去以前的交集，不改变其测度，故可取真正不交的代表。它们的可测并的补集无原子，否则产生一个未包含的原子等价类。

对任意原子 $A$ 和可积实函数 $f$，令 $G(t)=\mu(A\cap\{f\le t\})/\mu(A)$。因原子性，$G(t)$ 只取零或一；由于 $f$ 几乎处处有限，$G(-\infty)=0,G(+\infty)=1$，且 $G$ 非减、右连续。因此设 $c=\inf\{t:G(t)=1\}$（有限），有 $G(t)=0$ 当 $t<c$，$G(t)=1$ 当 $t\ge c$。由分布函数的定义得 $f=c$ 在 $A$ 上几乎处处成立。

若剩余空间为零测集，则 $f$ 在每个原子 $A_j$ 分别取常数 $c_j$，且 $\|f\|_1=\sum_j\mu(A_j)|c_j|$。映射 $f\mapsto(\mu(A_j)c_j)_j$ 保持范数、线性及格模。任意绝对可和序列 $a_j$ 给出可测可积函数在 $A_j$ 上取 $a_j/\mu(A_j)$，所以映射满射，证毕。

</div>

<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

无原子的有限测度集 $D$ 若有正测度，则不是原子，可分解成两个均正测度的可测子集；选取测度较小的子集，其测度至多为原测度的 $1/2$。保留部分仍无原子，重复即可在有限步后找到正测度不超过任意给定 $\delta>0$ 的子集。

取 $0<t<\mu(D)$，设 $E_0=\varnothing$。给定 $E_j$ 后，若其测度等于 $t$，即得所求集合；否则在余集 $D\setminus E_j$ 上令 $M_j$ 为不超过剩余所需测度 $t-\mu(E_j)$ 的可测子集的测度的上确界。余集具有正测度且无原子，前述小集性质保证 $M_j>0$。按上确界定义选其中一个可测子集 $C_j$ 使 $M_j/2\le\mu(C_j)\le t-\mu(E_j)$，并置 $E_{j+1}=E_j\cup C_j$。

递增并集 $E$ 的测度 $v\le t$。若 $v<t$，最终余集具有正测度且无原子，故含一个小集 $D'\subset D\setminus E$ 满足 $0<\mu(D')\le t-v$。它与每一个 $E_j$ 不交且质量不大于每一步的剩余所需测度，所以 $M_j\ge\mu(D')$。这迫使每个增量 $\mu(C_j)\ge\mu(D')/2>0$，无穷步后即与递增并集总测度不超过 $t$。因此 $v=t$，取 $E$ 即得所求。端点 $t=0,\mu(D)$ 则分别选择空集、整个 $D$。

</div>

<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

设 $B$ 是无原子、测度 $b\in(0,\infty)$ 的可测集。由上一题可以递归地等分每个单元。第 $n$ 层有 $2^n$ 个可测单元、各测度 $b/2^n$。在第 $n$ 次划分中，在每个父集的两个子集上分别取值 $+1$ 与 $-1$ 得函数 $r_n$，在 $B$ 外为零。因此 $\int_Br_n^2=b$。若 $m<n$，$r_m$ 在每个第 $n-1$ 层单元上常值，$r_n$ 在此单元积分为零，故 $\int_Br_mr_n=0$。

令 $f_n=r_n/b$，则 $\|f_n\|_1=b/b=1$。任给 $L^1(B)$ 的有界线性泛函，可写为与某个 $g\in L^\infty(B)$ 配对。因 $b<\infty$，有 $g\in L^2(B)$。以标准正交列 $r_n/\sqrt b$ 应用 Bessel 不等式，平方内积之和有限，因而 $\int_B gr_n/\sqrt b\to0$，进而 $\int_B gf_n\to0$；即 $f_n\rightharpoonup0$。扩展到任何包含该有限部分的更大空间时，限制一个全局连续泛函到这个部分即可应用同一结论。

在 $[0,1]$ 的 Lebesgue 测度上，第 $n$ 层可取半开二进区间 $[k2^{-n},(k+1)2^{-n})$，其中 $0\le k<2^n$，并在最后一个区间补入端点1使其成为真正分割。令 $r_n(x)=(-1)^k$ 于第 $k$ 个区间（包括相应补入端点），则每一个父区间的两个子区间有等测度且符号相反，因此各层 Rademacher 型函数正交。这里 $b=1$，故归一化函数即为该 $r_n$；由前述 Bessel 不等式论证知其弱收敛于零但范数恒为一。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

第104章给 AL 空间的等距格同构为 $(\bigoplus_i L^1(\Omega_i,\mu_i))_{\ell^1}$，各 $\mu_i$ 有限。若每个有限部分纯原子，第二题给出各自对应的 $\ell^1(J_i)$；令所有原子指标的不交并为 $J=\coprod_i J_i$，由非负项求和的分组性质知整个直和等距格同构于 $\ell^1(J)$。第一题证明此空间具有 Schur 性质（不要求 $J$ 可数）。

若存在部分具有正测度的无原子剩余集，第四题在该有限部分中构造范数一弱零序列。将其嵌入整个直和后仍有范数一，而且整个空间的任何连续泛函限制到该部分仍连续，故仍弱零，故整体不具有 Schur 性质。有限测度原子分解保证上述两种情形穷尽所有情形；零空间包含在空指标集情形中。这证明充要判据。

具体而言，$\ell^1(\mathbb N)\oplus_1 L^1([0,1])$ 含有无原子的第二部分，所以不具有 Schur 性质；而即便 $I$ 不可数，$\ell^1(I)$ 中每个弱零序列的支持并仍至多可数，第一题的证明仍成立，所以具有 Schur 性质。这两个空间均为非自反的无限维空间，可见 Schur 性质与自反性不同。

</div>

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

紧算子是使定义域单位球的像在范数拓扑下相对紧的有界线性算子；弱紧算子只要求该像相对弱紧；完全连续指任意弱收敛的输入序列的像在范数下收敛至相应的极限向量的像。因为范数收敛蕴含弱收敛，范数紧集也是弱紧集，故紧算子弱紧。

若 $T$ 紧且 $x_n\rightharpoonup x$，由一致有界原理知该序列有界。假设 $\|Tx_n-Tx\|$ 不趋零，可取各项误差至少为 $\epsilon>0$ 的子序列。由紧性可取该像序列的范数收敛子列 $Tx_{n_j}\to y$，所以它也弱收敛到 $y$。然而 $T$ 连续线性，由原序列的弱收敛性得 $Tx_{n_j}\rightharpoonup Tx$，弱极限唯一使 $y=Tx$，与选取的距离下界矛盾。因此紧算子完全连续。

上述证明利用紧性选取像序列的范数收敛子列。弱紧只提供弱紧性，并不能直接保证范数收敛子列的存在。是否对某个定义域的全部弱紧算子仍成立，即为 DP 空间性质的要求，而不是弱紧性本身的直接定义。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

设 $x_n\rightharpoonup0$ 于 $X$，$T:X\to Y$ 弱紧。若 $\|Tx_n\|$ 不趋零，取子序列重新编号，使每项至少 $\epsilon>0$。由 Hahn–Banach，选 $\|y_n^*\|\le1$ 且 $y_n^*(Tx_n)=\|Tx_n\|\ge\epsilon$。第46章伴随弱紧定理使 $(T^*y_n^*)$ 相对弱紧；用 Eberlein–Šmulian 定理取弱收敛至 $\varphi\in X^*$的子列。于是 $\psi_j=T^*y_{n_j}^*-\varphi\rightharpoonup0$ 在 $X^*$ 中。由双弱配对假设得 $\psi_j(x_{n_j})\to0$，而 $x_{n_j}\rightharpoonup0$ 蕴涵 $\varphi(x_{n_j})\to0$，所以

$$
y_{n_j}^*(Tx_{n_j})=\psi_j(x_{n_j})+\varphi(x_{n_j})\to0.
$$

与统一正下界矛盾。故弱零序列的像按范数收敛至零；对一般弱收敛序列减去极限即可得到完全连续性。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

给定 $\varphi_n\rightharpoonup0$ 在 $X^*$，令 $Tx=(\varphi_n(x))_n$。由于固定 $x$ 的评价对应 $X^{**}$ 的一个元素，由弱收敛知相应评价趋零，即 $Tx\in c_0$。一致有界原理给 $\sup_n\|\varphi_n\|<\infty$，所以 $T$ 有界线性。

$c_0$ 的对偶为 $\ell^1$，其标准坐标向量 $e_n$ 满足 $(T^*e_n)(x)=(Tx)_n=\varphi_n(x)$。故对任意 $x^{**}\in X^{**}$，其双伴随像作为 $\ell^\infty$ 序列的第 $n$ 个坐标为

$$
(T^{**}x^{**})_n=x^{**}(T^*e_n)=x^{**}(\varphi_n).
$$

$\varphi_n$ 是弱零而非仅弱星零，故对任意 $x^{**}$ 相应坐标值均趋于零，即 $T^{**}x^{**}\in c_0$。第46章的 Gantmacher 弱紧判据知 $T$ 弱紧。若 $X$ 有 DP 性质，且 $x_n\rightharpoonup0$，则 $\|Tx_n\|_\infty\to0$。第 $n$ 个坐标绝对值 $|\varphi_n(x_n)|$ 不超过该范数，故该值趋零，逆向得证。

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

令

$$
\lambda=\sum_{n\ge1}\frac{2^{-n}}{1+\|\mu_n\|}|\mu_n|.
$$

每项均为正测度，且其总质量不超过 $2^{-n}$，所以 $\lambda$ 有限。有限部分和正则，尾部的统一质量趋零，故 $\lambda$ 正则。若 $\lambda(E)=0$，各非负项均为零，所以 $|\mu_n|(E)=0$，即 $\mu_n\ll\lambda$。由 Radon–Nikodym 定理，$\mu_n=g_n\lambda$、$g_n\in L^1(\lambda)$。

映射 $J:g\mapsto g\lambda$ 将可积实函数映为有限正则符号测度，正则性可由 $g$ 的积分截断和 $\lambda$ 的正则性获得；全变差测度为 $|g|\lambda$，故 $\|Jg\|_{M(K)}=\|g\|_1$，是线性等距嵌入、像闭。对任意 $\psi\in(L^1(\lambda))^*$，$\psi\circ J^{-1}$ 是像上的有界泛函，Hahn–Banach 将其延拓为 $\widetilde\psi\in M(K)^*$。因 $\mu_n$ 弱零，

$$
\psi(g_n)=\widetilde\psi(Jg_n)=\widetilde\psi(\mu_n)\to0.
$$

由 $\psi$ 的任意性可得 $g_n\rightharpoonup0$ 在 $L^1(\lambda)$。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

设 $f_n$ 在 $C(K)$ 弱零，$\mu_n$ 在 $M(K)$ 弱零。由第四题得到共同有限支配测度 $\lambda$ 及弱零密度 $g_n$。弱收敛序列的一致可积性（有限测度的 Dunford–Pettis 紧性定理）使 $\sup_n\int_{|g_n|>R}|g_n|d\lambda\to0$。因 $f_n$ 弱零，由点评价可得 $f_n(x)\to0$，一致有界定理给 $\sup_n\|f_n\|_\infty=M<\infty$，故 $\int|f_n|d\lambda\to0$。分区域估计积分得，

$$
\left|\int f_n\,d\mu_n\right|\le
R\int|f_n|d\lambda+M\int_{|g_n|>R}|g_n|d\lambda.
$$

先固定 $R$，第一项随序列指标趋于无穷而趋零，再取充分大的 $R$ 使第二项一致充分小。由定理 109.1，$C(K)$ 具有 DP 性质。

在 $[0,1]$ 上取 $e_n$ 为支撑包含于 $[2^{-n-1},2^{-n}]$ 的连续三角峰函数：区间两端为零，中点值为一，内部按线性插值定义，区间外为零。各支撑的内部两两不交，零点及端点处函数值为零；故对任意固定 $t\in[0,1]$，有 $e_n(t)\to0$，而 $\|e_n\|_\infty=1$。对任意连续线性泛函，由 Riesz 表示定理可写成有限正则符号或复测度 $\nu$ 的积分；由支配收敛，$\int|e_n|\,d|\nu|\to0$，从而 $|\int e_n\,d\nu|\le\int|e_n|\,d|\nu|\to0$。故该序列弱收敛于零而范数恒为一，知 $C([0,1])$ 具有 DP 性质但不具有 Schur 性质。

</div>

## 第一百一十章

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

有限正测度上的实 $L^\infty$ 具有序单位 $\mathbf1$，序单位范数就是本质上确界范数，并满足 AM 性质。由第102章，有等距格同构 $J:L^\infty(\mu)\to C(K)$、$J\mathbf1=\mathbf1$。积分泛函 $\Lambda(g)=\int g\,d\mu$ 为正有界线性泛函，故 $\Lambda J^{-1}$ 由有限正则正测度 $\sigma$ 表示，$\sigma(K)=\mu(\Omega)$。保持格模给

$$
\int|g|d\mu=\int_K J(|g|)d\sigma=\int_K|Jg|d\sigma.
$$

若 $g_n\rightharpoonup0$ 在 $L^\infty$，连续线性格同构将其映为 $C(K)$ 的弱零序列。因此所有固定点的评价趋零，由一致有界原理得范数统一界。对有限测度 $\sigma$ 使用支配收敛，得到 $\|g_n\|_1=\int_K|Jg_n|d\sigma\to0$。

这里 $K$ 的点评价是 $C(K)$ 的连续泛函，其拉回是 $(L^\infty)^*$ 中的泛函，未必来自 $L^1(\mu)$ 的积分测试。若只知道弱星收敛（仅由 $L^1(\mu)$ 测试），不能直接推出上述逐点评价趋零；第三题将给反例。

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

给定两个弱零序列 $f_n\in L^1(\mu),g_n\in L^\infty(\mu)$。有限测度上的 Dunford–Pettis 定理保证弱零 $f_n$ 一致可积，故 $\sup_n\int_{|f_n|>R}|f_n|d\mu\to0$。$g_n$ 由一致有界原理得 $M=\sup_n\|g_n\|_\infty<\infty$，又由第一题得 $\int|g_n|d\mu\to0$。所以

$$
\left|\int f_ng_n\,d\mu\right|\le
R\int |g_n|d\mu+M\int_{|f_n|>R}|f_n|d\mu.
$$

任给误差 $\eta>0$，若 $M>0$，先取 $R>0$ 使第二项对所有 $n$ 小于 $\eta/2$，再取 $n$ 充分大使第一项小于 $\eta/2$；$M=0$ 时配对恒为零。故 $\int f_ng_n\,d\mu\to0$。由109.1，有限正测度上的 $L^1$ 具有 DP 性质；若总测度为零，亦成立。复标量情形采用110.1的复版本及有限测度的复 $L^1$ 一致可积性定理，估计不变。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

对 $n\ge1$，令 $r_n(t)=(-1)^k$ 于二进区间 $[k2^{-n},(k+1)2^{-n})$，$0\le k<2^n$；可将端点1归入最后区间。每个第 $n-1$ 层区间的两个子区间等长，$r_n$ 分别取一、负一，故在该父区间的积分为零。若 $m<n$，$r_m$ 在第 $n-1$ 层每个单元上为常数，因而 $\int r_nr_m=0$。又 $\int r_n^2=1$，故为 $L^2$ 中标准正交序列。

任给 $g\in L^\infty([0,1])$，有限测度性保证 $g\in L^2$，由 Bessel 不等式得 $\int gr_n\to0$（复情形可对共轭测试函数使用内积）。故 $r_n\rightharpoonup0$ 于 $L^1$。对于任意实或复 $h\in L^1$，取有界截断 $h_R=h\mathbf1_{\{|h|\le R\}}$，则 $\|h-h_R\|_1\to0$。于是

$$
\left|\int hr_n\right|\le
\left|\int h_Rr_n\right|+\|h-h_R\|_1
$$

因为 $\|r_n\|_\infty=1$。先令 $n\to\infty$，再令 $R\to\infty$，得对任意 $L^1$ 测试函数的配对积分趋零，即 $r_n$ 在 $L^\infty$ 中弱星零。

然而 $\int r_n r_n=1$，不趋零。由第二题知该 $L^\infty$ 序列不可能弱零。故弱星零不能替换双弱零配对条件中的对偶弱零条件。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

由第104章，$X$ 等距格同构于 $(\bigoplus_{i\in I}L^1(\mu_i))_{\ell^1}$，每个 $\mu_i$ 有限。给定 $x_n\rightharpoonup0$ 在 $X$、$\varphi_n\rightharpoonup0$ 在 $X^*$，每个向量的非零分量指标至多可数，因而整个序列的分量支持并 $J$ 至多可数。将所有分量在 $J$ 外为零的闭子空间记作 $Y$，则 $x_n$ 在 $Y$ 中弱零（Hahn–Banach 延拓 $Y$ 上的泛函）；另一方面限制映射 $X^*\to Y^*$ 有界线性，故 $\psi_n=\varphi_n|_Y\rightharpoonup0$ 在 $Y^*$。

对可数 $J=\{j_k\}$ 的有限测度部分，不交并上分别设 $\lambda_k=c_k\mu_{j_k}$，其中 $c_k=2^{-k}/(1+\mu_{j_k}(\Omega_{j_k}))>0$。再取不交并的测度 $\lambda$，总质量不超过一。映射 $x\mapsto g$ 在第 $k$ 个部分定义为 $g=x_{j_k}/c_k$，其范数

$$
\int |g|d\lambda=\sum_k c_k\int |x_{j_k}/c_k|d\mu_{j_k}
=\sum_k\|x_{j_k}\|_1.
$$

该映射线性且保持格模，逆映射是各部分乘以 $c_k$，因此 $Y$ 等距格同构于有限测度的 $L^1(\lambda)$。由第二题知 $Y$ 有 DP 性质，再用第109章的双弱配对判据，得 $\psi_n(x_n)\to0$。这等于 $\varphi_n(x_n)$，所以原空间 $X$ 也满足配对判据、具有 DP 性质。有限个分量可用同样有限求和；若支持为空则所有 $x_n$ 为零，结论直接成立。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

自然嵌入 $Tf=f$ 满足 $\|Tf\|_1\le\|f\|_\infty$，所以有界。单位球的像中所有函数绝对值不超过一，因而在有限 Lebesgue 测度上构成一致可积族。由有限测度的 Dunford–Pettis 紧性定理，这个像相对弱紧，故 $T$ 弱紧。

第109章表明 $C([0,1])$ 有 DP 性质，所以 $T$ 完全连续。亦可直接证明：若 $f_n\rightharpoonup f$，则 $f_n-f$ 逐点趋零且一致有界，支配收敛定理给出 $\|Tf_n-Tf\|_1\to0$。

然而取 $f_n(t)=\sin(2\pi nt)$，$n\ge1$，各函数上确界范数一。对 $m\ne n$，由三角函数正交，

$$
\int_0^1|f_n-f_m|^2dt=\int_0^1f_n^2+\int_0^1f_m^2-2\int_0^1f_nf_m=1.
$$

又 $|f_n-f_m|\le2$，故 $1\le2\int_0^1|f_n-f_m|dt$，即 $\|Tf_n-Tf_m\|_1\ge1/2$。该单位球像中的序列不具有范数 Cauchy 子列，故 $T$ 不紧。因此该算子同时弱紧且完全连续，但不紧，说明弱紧、完全连续与紧算子的条件。

</div>

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

设 $J:Y\to X$ 为有补空间的包含映射、$P:X\to Y$ 为有界投影，$PJ=I_Y$。对 $Y$ 中弱零列 $y_n$、$Y^*$ 中弱零列 $\psi_n$，有界线性映射保持弱零，故 $Jy_n$ 于 $X$ 弱零、$P^*\psi_n$ 于 $X^*$ 弱零。由 $X$ 的 DP 判据，

$$
\psi_n(y_n)=(P^*\psi_n)(Jy_n)\to0,
$$

从而 $Y$ 有 DP。若 $U:Y\to X$ 为 Banach 空间同构，取 $J=U$、$P=U^{-1}$，上述配对论证仍适用；再对逆同构应用该论证即证明性质双向不变。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

对 $E=(\bigoplus X_j)_{\ell^1}$ 的泛函 $\varphi$，限制到坐标得 $\varphi_j\in X_j^*$、$\|\varphi_j\|\le\|\varphi\|$。有限支撑向量在 $E$ 中稠密，故由各坐标限制唯一确定 $\varphi(x)=\sum_j\varphi_j(x_j)$。任何 $\sup_j\|\varphi_j\|<\infty$ 的族均使此级数绝对收敛，泛函范数不超过该上确界，在单个坐标单位球上取上确界得反向不等式，故得到等距对应。

设弱零序列 $x^n$ 其范数尾和不一致趋零，存在 $\epsilon>0$，对所有 $N$ 可找 $n$ 使 $\sum_{j>N}\|x_j^n\|>\epsilon$。递归构造如下：已有前面块上的总泛函 $a^{(k-1)}$，支撑包含在前 $Q_{k-1}$，范数不超过一。由弱零可取 $N_k>n_{k-1}$，对 $n\ge N_k$ 有 $|a^{(k-1)}(x^n)|<\epsilon/8$。对有限多个 $n<N_k$ 其各自尾和趋零，选 $P_k\ge Q_{k-1}$ 令这些尾全小于 $\epsilon$。由反设取得尾大于 $\epsilon$ 的 $x^{n_k}$，故必须 $n_k\ge N_k$。选择 $Q_k>P_k$ 使 $x^{n_k}$ 在 $Q_k$ 后尾小于 $\epsilon/8$，则当前块范数和超过 $7\epsilon/8$。在本块各坐标用 Hahn–Banach 选范数至多一的泛函取到对应向量的正实范数；其他未分配空隙置零。合并各块得到范数至多一的单个泛函 $\varphi$。它在每个 $x^{n_k}$ 上，此前各块配对值之和的绝对值小于 $\epsilon/8$，本块配对实值超过 $7\epsilon/8$，后续各块配对值之和的绝对值小于 $\epsilon/8$，故实部超过 $5\epsilon/8$。与弱零矛盾，即得一致尾和结论。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

若各坐标空间有 DP，给定 $\ell^1$ 直和中弱零列 $x^n$ 与其对偶中的弱零列 $\varphi^n$。固定坐标的原、对偶限制映射有界，所以各坐标均弱零，由 DP 性质得 $\varphi_j^n(x_j^n)\to0$。令 $M=\sup_n\|\varphi^n\|<\infty$，有

$$
|\varphi^n(x^n)|\le\sum_{j\le N}|\varphi_j^n(x_j^n)|+M\sum_{j>N}\|x_j^n\|.
$$

第二题引理使范数尾和一致充分小，有限和趋零，故总配对趋零。不可数情形下，每个绝对可和向量的非零支持至多可数（它为阈值 $\|x_i\|\ge1/k$ 的有限集合之并），全序列支持并仍可数。通过坐标投影把向量及对偶泛函限制到这个可数子直和，各限制映射有界线性，保持相应弱收敛性，且实际配对不变，因此同样成立。反过来，每个坐标空间在全直和中皆有补，由第一题继承 DP 性质。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

设 $D=(\bigoplus X_j)_{c_0}$。对 $\varphi\in D^*$，坐标限制为 $\varphi_j$。给定任意有限指标集合，取每个坐标范数至多一的向量，使配对为任意接近 $\|\varphi_j\|$ 的非负实数，构造为有限支撑向量，范数仍至多一；令误差趋于零得 $\sum_{j\in J}\|\varphi_j\|\le\|\varphi\|$。所以坐标泛函绝对可和。从有限支撑向量的稠密性和绝对和估计，该泛函可表示为 $\sum_j\varphi_j(x_j)$，范数等于该绝对范数和。反过来任一 $\ell^1$ 泛函族都定义这种有界泛函。给定原、对偶的弱零列 $x^n,\varphi^n$，固定坐标上由 DP 性质得配对趋零。由于对偶为 $\ell^1$ 直和，引理 111.1 给其弱零列的一致范数尾；原序列的一致范数界 $M$ 于是控制

$$
|\varphi^n(x^n)|\le\sum_{j\le N}|\varphi_j^n(x_j^n)|+M\sum_{j>N}\|\varphi_j^n\|.
$$

给定任意 $\eta>0$，先取 $N$ 使 $M\sup_n\sum_{j>N}\|\varphi_j^n\|<\eta/2$（$M=0$ 时结论直接成立），再令 $n$ 充分大使有限和小于 $\eta/2$，因此 $\varphi^n(x^n)\to0$。对不可数指标集，有限支撑向量在 $c_0$ 直和中仍稠密，故其对偶的 $\ell^1$ 表示由相同有限集测试得到。对偶序列支撑并集至多可数，以有界坐标截断及包含映射的伴随分别限制原序列与对偶序列，两者仍弱零，配对保持不变。应用可数情形即可；逆命题由坐标空间的有补性成立。注意所控制的是对偶的绝对范数尾和，而非原空间的上确界范数尾。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

$c_0$ 的对偶是 $\ell^1$，而每个 $\varphi=(\varphi_j)\in\ell^1$ 满足 $\varphi(e_n)=\varphi_n\to0$，故标准单位向量列弱零。但对每个 $N$，取 $n>N$ 就有 $\sup_{j>N}|(e_n)_j|=1$，因此 $\sup_n\sup_{j>N}|(e_n)_j|=1$，不具有一致 $c_0$ 尾。在 $\ell^1$ 上，标准单位向量列在常值泛函 $(1,1,\ldots)\in\ell^\infty$ 处取值恒为一，所以并不弱零。这不与引理矛盾：引理适用于 $\ell^1$ 直和中的弱零序列，$c_0$ 直和中的应用对象则是其 $\ell^1$ 对偶的弱零序列，而非原序列。

</div>

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

任给有界序列 $x_n$，由第一个算子的弱紧性知 $(Ax_n)$ 包含于弱紧集，Eberlein–Šmulian 定理可取子列 $Ax_{n_k}\rightharpoonup y$。中间空间 $Y$ 有 DP 性质且第二个算子 $B$ 弱紧，故 $B$ 完全连续，于是 $\|BAx_{n_k}-By\|\to0$。由紧算子的序列判据，$BA$ 紧。综上，只需要 $A$ 弱紧、$B$ 完全连续即可；DP 性质用于保证第二个弱紧算子完全连续。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

若 $y_n\rightharpoonup0$ 于 $Y$，由一致有界原理得 $M=\sup_n\|y_n\|<\infty$。定义 $A(a)=\sum_na_ny_n$，对 $a\in\ell^1$ 绝对范数收敛，$\|A(a)\|\le M\|a\|_1$，且 $Ae_n=y_n$。由对偶定义 $A^*\varphi=(\varphi(y_n))_n\in c_0\subset\ell^\infty$。任意 $\Lambda\in(\ell^\infty)^*$，其在 $c_0$ 上的限制由某 $\ell^1$ 系数 $b=(b_n)$。于是

$$
(A^{**}\Lambda)(\varphi)=\Lambda(A^*\varphi)=\sum_n b_n\varphi(y_n)=\varphi(\sum_nb_ny_n).
$$

最后一个范数收敛级数确定 $y\in Y$，故 $A^{**}\Lambda$ 等于 $Y$ 的规范嵌入在 $y$ 的值。该结论对所有双对偶元素均成立，故 Gantmacher 判据说明 $A$ 弱紧。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

假设对任意弱紧 $A:\ell^1\to Y$ 和弱紧 $B:Y\to Z$（$Z$ 任意），$BA$ 均紧。若 $Y$ 没有 DP，则某弱紧 $B$ 不完全连续，故存在弱收敛序列，其像不范数收敛至相应的像极限。减去该弱极限并取子列，得到 $y_n\rightharpoonup0$、$\|By_n\|\ge\epsilon>0$。第二题构造弱紧 $A$ 使 $Ae_n=y_n$。由假设，$BA$ 紧，故有界列 $e_n$ 的像 $BAe_n=By_n$ 含范数收敛子列。由于 $By_n$ 弱零，范数子列的极限只能为零，但这与正范数下界 $\epsilon$ 矛盾。矛盾说明所有弱紧 $B$ 均完全连续，即 $Y$ 有 DP 性质。第一题给从 DP 到任意第一段定义域的复合紧性，将定义域限制为 $\ell^1$ 则是该复合条件的特例，故三者等价。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

令 $Y=C([0,1])\oplus_{\ell^1}L^1([0,1])$。由第109、110章，两个分量空间均具有 DP 性质；第111章保证 $Y$ 也具有 DP 性质。记自然嵌入为 $J$，取 $T(f,g)=(0,Jf)$，这是由第一分量投影、弱紧 $J$、第二分量包含复合而成的弱紧算子。弱紧性在与有界线性算子复合下保持，这是因为左复合有界线性映射弱连续，右复合有界则只改变输入球的固定倍数。取 $\|(\sin(2\pi nt),0)\|=1$ 的输入，对不同正整数 $n,m$，正交性给差的 $L^2$ 范数平方为一，且其上确界范数不超过二，所以

$$
\|J(\sin(2\pi n\cdot))-J(\sin(2\pi m\cdot))\|_1\ge\frac12.
$$

故 $T$ 非紧。由于输出的第一分量总为零，再作用一次得到 $T^2=0$，故为紧算子。故复合紧不蕴含单个算子紧。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

自反 $Y$ 的闭单位球弱紧，故恒等算子弱紧。若它有 DP 性质，恒等算子完全连续，因此弱收敛序列均按范数收敛；结合 Eberlein–Šmulian，单位球中每个序列有范数收敛子列，故单位球范数紧，只能是有限维（Riesz 引理）。反之，有限维的弱、范数拓扑相同，因此有 DP。取实无限维 Hilbert 空间 $H$，令 $K$ 为赋予弱拓扑的闭单位球，自反性给 $K$ 紧而 Hausdorff。$Jh(k)=\langle h,k\rangle$ 在 $K$ 上连续，且 $\|Jh\|_\infty=\|h\|$，因为 Cauchy–Schwarz 给上界，$h\ne0$ 时取 $k=h/\|h\|$ 得等号。故 $J(H)$ 为 $C(K)$ 闭子空间；$C(K)$ 有 DP，而 $J(H)$ 与无限维自反 $H$ 同构没有 DP。因此像不可能有补，否则第111章的传递性导致矛盾。另取所有 $X_j=\mathbb R$，各自均有 DP，但当 $1<p<\infty$ 时，$\ell^p$ 直和为无限维自反 $\ell^p$，没有 DP，故中间指数的直和不保 DP。

</div>

## 第一百一十三章

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

若 $A$ 范数相对紧，给定弱星零序列 $\varphi_n$，一致有界原理给 $M=\sup_n\|\varphi_n\|<\infty$。对任意 $\epsilon>0$ 取有限 $\epsilon$ 网 $x_1,\ldots,x_N$，则 $\sup_A|\varphi_n(x)|\le M\epsilon+\max_j|\varphi_n(x_j)|$；第二项趋零，再令 $\epsilon\downarrow0$，得有限制性。弱零对偶序列亦弱星收敛于零，故有限制集合必为 DP 集合。在 $c_0$ 中，$e_n\rightharpoonup0$ 因任何 $\ell^1$ 系数数列的第 $n$ 项趋零。集合 $\{0\}\cup\{e_n\}$ 弱紧，而第111章知 $c_0$ 有 DP 性质，因此定理 113.1 给 $\{e_n\}$ 为 DP 集合。另一方面 $\varphi_n=e_n^*$ 在 $c_0^*=\ell^1$ 中弱星零（$\varphi_n(x)=x_n\to0$ 对任意 $x\in c_0$），却有 $\sup_j|\varphi_n(e_j)|=1$，所以该集合不是有限制集合。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

设 $X$ 有 DP，反设相对弱紧集合 $A$ 不是 DP 集合。可选弱零对偶序列 $\varphi_n$、$x_n\in A$ 及 $\epsilon>0$，使 $|\varphi_n(x_n)|\ge\epsilon$（先取违反上确界收敛的子列，再选用较小的正阈值）。由相对弱紧性和 Eberlein–Šmulian 定理，选取子列使 $x_{n_k}\rightharpoonup x$。双弱零配对判据给 $\varphi_{n_k}(x_{n_k}-x)\to0$，而 $\varphi_{n_k}(x)\to0$，矛盾。反过来若每个相对弱紧集合都 DP，取任意弱零原序列 $x_n$、弱零对偶序列 $\varphi_n$，集合 $A=\{0,x_1,x_2,\ldots\}$ 弱紧：开覆盖中的一个零邻域包含所有充分晚的项，剩余有限项可用有限子覆盖覆盖。故 $\sup_{x\in A}|\varphi_n(x)|\to0$，特别 $|\varphi_n(x_n)|\to0$，由配对判据 $X$ 有 DP 性质。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

假设有界 $A$ 非相对紧。若对任意 $\epsilon>0$ 都有有限维 $E$ 使 $\sup_A\operatorname{dist}(x,E)\le\epsilon$，则取误差不超过 $2\epsilon$ 的 $E$ 中近似向量；它们范数统一有界，由有限维全有界性存在有限 $\epsilon$ 网。故 $A$ 可取有限 $3\epsilon$ 网，对任意 $\epsilon$ 都如此，因此是全有界集；由完备性相对紧，矛盾。故存在统一 $\epsilon>0$，使每个有限维 $E$ 都有 $x\in A$ 距离超过 $\epsilon$。

递归选 $x_n\in A$，令 $E_{n-1}=\operatorname{span}(x_1,\ldots,x_{n-1})$，且 $\operatorname{dist}(x_n,E_{n-1})>\epsilon$。在商空间上为 $x_n+E_{n-1}$ 选范数一的支撑泛函，与商映射复合得 $\varphi_n\in B_{X^*}$，在 $E_{n-1}$ 上恒为零，在 $x_n$ 上取正实值严格大于 $\epsilon$。若 $B_{X^*}$ 弱星序列紧，取子列 $\varphi_{n_k}\rightharpoonup^*\varphi$；对每个固定 $x_j$，所有充分靠后的泛函在该点取零，所以 $\varphi(x_j)=0$。于是 $\psi_k=\varphi_{n_k}-\varphi$ 弱星零，但 $\sup_{x\in A}|\psi_k(x)|\ge|\psi_k(x_{n_k})|>\epsilon$。若 $A$ 有限制便产生矛盾，所以所有有限制有界集合相对紧，即 $X$ 有 GP 性质。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

$X$ 可分时，选范数稠密的可数点集 $(v_j)$。对任何单位球中的对偶序列，由标量有界性依次选取在 $v_j$ 上收敛的子列，再应用对角线法得到在所有这些点上均收敛的子列 $\varphi_{n_k}$。对任意 $x$ 及逼近它的 $v_j$，

$$
|\varphi_{n_k}(x)-\varphi_{n_\ell}(x)|
\le 2\|x-v_j\|+|\varphi_{n_k}(v_j)-\varphi_{n_\ell}(v_j)|.
$$

先使距离小，再使最后差小，故所得序列在全空间逐点评价为 Cauchy，极限为范数至多一的线性泛函。于是单位球弱星序列紧，应用定理 113.2。若 $X$ 自反，则 $X^*$ 自反，其单位球弱紧，Eberlein–Šmulian 给弱序列紧性；在 $X^*$ 上由 $X$ 与 $X^{**}$ 定义的拓扑相同（规范映射满射），所以也弱星序列紧。再应用定理 113.2 得 GP 性质。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

令 $T:E\to X$ 有界。由伴随范数定义，

$$
\|T^*\varphi_n\|=\sup_{\|u\|\le1}|\varphi_n(Tu)|,
$$

所以对每个弱星零对偶列要求左端趋零，恰是 $T(B_E)$ 有限制的要求。紧算子的单位球像相对紧，故一定有限制；若 $X$ 有 GP 性质，有限制算子的像必相对紧，故紧。对于闭子空间 $Y\subset X$ 和在 $Y$ 中有限制的 $A\subset Y$，任意 $\varphi_n$ 在 $X^*$ 中弱星零，其限制在 $Y^*$ 中弱星零，故 $\sup_A|\varphi_n(x)|\to0$，证明在 $X$ 中有限制。若 $P:X\to Y$ 为有界投影且 $A$ 在 $X$ 中有限制，对任意弱星零 $\psi_n\in Y^*$，$P^*\psi_n$ 在 $X^*$ 中弱星零（其评价为 $\psi_n(Px)$），且在 $A$ 上等于原 $\psi_n$，故 $A$ 在 $Y$ 中有限制。没有有界投影时，后一证明一般不能通过逐个延拓来证明。

</div>

## 第一百一十四章

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

给 $\varphi\in(\ell^\infty)^*$，令 $\mu(A)=\varphi(\mathbf1_A)$，因有限个两两不交集的指标函数之和是并集指标，$\mu$ 有限可加。对 $E$ 的有限分割 $(E_j)$，选择模不超过一的相位 $\alpha_j$ 使 $\alpha_j\mu(E_j)=|\mu(E_j)|$（零项可任取模不超过一的相位），则 $\|\sum_j\alpha_j\mathbf1_{E_j}\|_\infty\le1$，所以 $\sum_j|\mu(E_j)|=|\varphi(\sum_j\alpha_j\mathbf1_{E_j})|\le\|\varphi\|$。取上确界得 $|\mu|(E)\le\|\varphi\|$，显然也有 $|\mu(E)|\le|\mu|(E)$。若 $E\subset F$，把 $E$ 的任意有限分割补上 $F\setminus E$ 便得 $F$ 的分割，所得绝对值和不减少，故变差非减。若 $E_1,\ldots,E_k$ 不交，对每个 $E_i$ 选接近其变差的分割，合并所有分割，得到统一上界 $\|\varphi\|$；再令逼近误差零便有 $\sum_{i=1}^k|\mu|(E_i)\le\|\varphi\|$。因 $k$ 任意，可知任意无限不交集族中，变差不小于给定正阈值的集合至多有限个。

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

若 Phillips 引理结论不成立，存在 $\epsilon>0$ 与无限多个 $n$ 使单点集合函数值绝对和大于 $\epsilon$。令 $M_0=n_0=0$。前一坐标终点 $M_{j-1}$ 固定时，各单点值 $\mu_n(\{k\})\to0$，可取反设中的 $n_j>n_{j-1}$ 使前 $M_{j-1}$ 个单点值绝对和小于 $\epsilon/4$，于是剩余尾和超过 $3\epsilon/4$。由绝对和有限及有限部分和的逼近，取 $M_j>M_{j-1}$ 使有限块 $F_j=(M_{j-1},M_j]$ 内绝对和大于 $\epsilon/2$。记 $z_k=\mu_{n_j}(\{k\})$。对复数，$\sum_{k\in F_j}(|\operatorname{Re}z_k|+|\operatorname{Im}z_k|)>\epsilon/2$，故正负实部、正负虚部四个非负投影和中至少一个超过 $\epsilon/8$。取对应方向投影为正的指标为 $A_j$，由有限可加性 $\mu_{n_j}(A_j)=\sum_{k\in A_j}z_k$，其在所选方向的投影绝对值超过 $\epsilon/8$，故 $|\mu_{n_j}(A_j)|>\epsilon/8$。实情形只需正负两组，同一下界亦成立。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

令 $\delta=\epsilon/8$，由第二题已得不交有限集合 $A_j$，且 $|\mu_{n_j}(A_j)|>\delta$。递归时保有无限指标储备集 $R_{k-1}$。此前已选集合的并为 $B_{k-1}$；因为它是固定集合，$\mu_n(B_{k-1})\to0$，故从 $R_{k-1}$ 选足够大 $j_k>j_{k-1}$ 使该读数在 $n_{j_k}$ 处绝对值小于 $\delta/4$。从储备中删除不大于 $j_k$ 的指标后，将剩余无限集分为可数个不交无限组。各组的集合并 $U_i$ 不交。对固定 $\mu_{n_{j_k}}$，其总变差有限，由有限分割估计 $\sum_{i=1}^m|\mu_{n_{j_k}}|(U_i)$ 对任何有限和均有同一上界，所以只有有限组的变差至少 $\delta/4$。取某无限组作为新储备 $R_k$，使其整个集合并的变差小于 $\delta/4$。未来所选集合均在该并中，由变差非减性，其未来并 $C_k$ 的变差仍小于 $\delta/4$。

取最终 $A=\bigcup_k A_{j_k}$。对任意 $k$，它是三块不交集合 $B_{k-1},A_{j_k},C_k$ 的有限并；有限可加性给 $\mu_{n_{j_k}}(A)$ 为这三份集合值之和。因此由反三角不等式，

$$
|\mu_{n_{j_k}}(A)|>\delta-\delta/4-\delta/4=\delta/2.
$$

与固定集合 $A$ 的集合函数值趋零矛盾，Phillips 引理得证。整个证明需要的只是有限可加性（有限块估计及三部分并集）及有限分割变差上界、非减性（控制后续集合的并集）；从未使用可数可加性把最终集合函数值化为无限级数。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

令任意 $\varphi_n\rightharpoonup^*0$ 于 $(\ell^\infty)^*$，定义 $\mu_n(A)=\varphi_n(\mathbf1_A)$，则其对所有集合 $A$ 的集合函数值趋零。一致有界原理给 $\sup_n\|\varphi_n\|<\infty$，所以第一题给它们的总变差一致有界。由 Phillips 引理，$\sum_j|\varphi_n(e_j)|=\sum_j|\mu_n(\{j\})|\to0$。故 $\sup_j|\varphi_n(e_j)|\to0$；由于弱星零序列任意，集合 $E=\{e_j\}$ 在 $\ell^\infty$ 中有限制。但不同基向量间距离恒为一，故其不全有界，因而不相对紧。因此 $\ell^\infty$ 没有 GP 性质。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

在 $c_0$ 中，取对偶坐标泛函 $e_n^*\in\ell^1$，对每个固定 $x\in c_0$，$e_n^*(x)=x_n\to0$，故它弱星零。但 $\sup_{e_j\in E}|e_n^*(e_j)|=1$，所以同一个 $E$ 在 $c_0$ 中不是有限制集合。若有有界投影 $P:\ell^\infty\to c_0$，则 $P^*e_n^*$ 在 $(\ell^\infty)^*$ 中弱星零，因为对任意固定 $x\in\ell^\infty$，$e_n^*(Px)\to0$（$Px\in c_0$）。但 $Pe_j=e_j$，特别 $(P^*e_n^*)(e_n)=1$，与第四题的原空间有限制结论矛盾。因此 $c_0$ 在 $\ell^\infty$ 中无补。这里使用的反证仅要求投影有界且在子空间上为恒等，不要求其保持序或范数为一。

</div>

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

由弱星零性，$Tx=(\varphi_n(x))_n$ 属于 $c_0$，且由一致有界原理 $C=\sup_n\|\varphi_n\|<\infty$。故 $\|Tx\|_\infty\le C\|x\|$ 得 $\|T\|\le C$。反之，对每个 $n$ 有 $|\varphi_n(x)|\le\|Tx\|_\infty$，对单位球取上确界得 $\|\varphi_n\|\le\|T\|$，再对 $n$ 取上确界即得所需等式。

令 $e_n\in\ell^1=c_0^*$ 为坐标泛函，则 $T^*e_n(x)=e_n(Tx)=\varphi_n(x)$，故 $T^*e_n=\varphi_n$。由双伴随算子的定义，

$$
(T^{**}x^{**})_n=(T^{**}x^{**})(e_n)=x^{**}(T^*e_n)=x^{**}(\varphi_n).
$$

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

令 $u_n=(\mathbf1_{\{j\ge n\}})_{j\ge1}\in\ell^\infty=(\ell^1)^*$。对于任意 $a\in\ell^1$，

$$
\left|\sum_j a_ju_n(j)\right|\le\sum_{j\ge n}|a_j|\to0,
$$

故 $u_n$ 弱星零。另一方面，在闭子空间 $c\subset\ell^\infty$ 上，极限泛函 $L(v)=\lim_jv_j$ 是范数一的线性泛函。由 Hahn–Banach 定理将其延拓至整个 $\ell^\infty$ 上，记为 $\widetilde L\in(\ell^\infty)^*$。固定每个 $u_n$，其坐标序列收敛于一，即 $\widetilde L(u_n)=1$，不趋零，故 $(u_n)$ 非弱零。因此 $\ell^1$ 不具有 Grothendieck 性质。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

由开映射定理，存在 $c>0$ 使 $c B_Y^\circ\subset Q(B_X^\circ)$，其中上标圆圈表示开单位球。故任意 $\psi\in Y^*$，

$$
\|Q^*\psi\|=\sup_{\|x\|<1}|\psi(Qx)|\ge
\sup_{\|y\|<c}|\psi(y)|=c\|\psi\|.
$$

于是 $Q^*$ 单射。如果 $Q^*\psi_n\to u$ 在 $X^*$ 中按范数收敛，由下界估计知 $(\psi_n)$ 是范数 Cauchy 序列，由完备性得 $\psi_n\to\psi\in Y^*$，由连续性得 $Q^*\psi=u$。故其像为闭子空间，且其逆映射至 $Y^*$ 的范数至多 $1/c$。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

$\ell^1$ 可分，故115.2的可分目标结论给 $T:X\to\ell^1$ 弱紧。给定 $X$ 单位球中任意序列 $x_n$，$(Tx_n)$ 相对弱紧，Eberlein–Šmulian 给弱收敛子列。$\ell^1$ 的 Schur 性说明该子列范数收敛。因此 $T(B_X)$ 中每个序列包含范数收敛子列，由度量空间的相对紧判据，$T$ 紧。若目标为 $\ell^2$ 则无法照搬最后一步，其弱零标准基范数不趋于零。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

在 Grothendieck 空间中，弱星零与弱零的对偶序列构成同一类序列，故 DP 集合与有限制集相同。Gelfand–Phillips 性质保证每个有限制集相对范数紧，结论得证。

若再有 Dunford–Pettis 性质，则相对弱紧集均为 DP 集，从而均相对范数紧。弱收敛于零的序列各项与零所成的集合为弱紧集（收敛序列及极限所成的集合在任意拓扑空间中均紧），于是每个弱零序列范数趋零：若否，可抽取范数具有正下界的子列，并从相对范数紧性再抽取范数收敛子列，其弱极限必须为零，矛盾。因此 $X$ 有 Schur 性质。现设 $(x_n)$ 弱 Cauchy 而非范数 Cauchy，则存在 $\eta>0$、递增趋于无穷的指标 $n_j,m_j$，使 $\|x_{n_j}-x_{m_j}\|\ge\eta$。但对于每个 $x^*$，$x^*(x_n)$ Cauchy，故 $x_{n_j}-x_{m_j}$ 弱零，Schur 性质保证其范数趋零，矛盾。于是 $(x_n)$ 范数 Cauchy，由完备性得范数收敛。

</div>

## 第一百一十六章

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

若结论不成立，则存在 $\eta>0$，抽取并重新编号两两不交的 Borel 集子列 $A_n$ 后，可选取 $\mu_n\in\mathcal H$ 使 $|\mu_n|(A_n)\ge\eta$（先减小原正下界）。由116.1节的实测度 Hahn 分解或复测度的单位圆四扇区分解，可选 Borel 集 $B_n\subset A_n$ 满足 $|\mu_n(B_n)|\ge\eta/8$。由于两两不交，$\sum_n|\mu(B_n)|\le\sum_n|\mu|(B_n)\le\|\mu\|$，故 $T\mu=(\mu(B_n))_n$ 定义范数不超过一的线性算子 $T:M(K)\to\ell^1$。因 $\mathcal H$ 相对弱紧，其像相对弱紧，再由 Eberlein–Šmulian 定理及 Schur 性质知像相对范数紧。

给定 $\varepsilon>0$，取有限 $\varepsilon/2$ 范数网覆盖此像；有限个网中心的坐标序列均趋于零，故对充分大的 $n$，各中心的第 $n$ 坐标模不超过 $\varepsilon/2$，像集中各元素的该坐标模不超过 $\varepsilon$。这与 $|\mu_n(B_n)|\ge\eta/8$ 矛盾。此结论不要求 $A_n$ 开，也不依赖经典判据的充分性。

</div>

<div data-mb-solution="ch116-ex02-answer" data-mb-for="ch116-ex02">

令 $\rho=|\mu|$，它是有限正则正测度。取紧集 $L\subset B$ 使 $\rho(B\setminus L)<\delta/2$，取开集 $O\supset B$ 使 $\rho(O\setminus B)<\delta/2$；可将 $O$ 与 $U$ 相交，仍满足要求。由开闭集拓扑基，为每个 $x\in L$ 选取开闭集 $C_x$ 含 $x$ 且含于 $O$。由紧性得有限子覆盖，它们的并 $C$ 为开闭集并满足 $L\subset C\subset O\subset U$。由于 $B\setminus C\subset B\setminus L$、$C\setminus B\subset O\setminus B$，得到 $\rho(B\triangle C)<\delta$。若 $L$ 为空集，可取 $C=\emptyset$，同样成立。

在 $[0,1]$ 中，由连通性，只有空集和全空间是开闭集。取 Lebesgue 测度、$B=[0,1/2]$、$U=[0,1]$，与任一开闭集的对称差测度都是 $1/2$，故不能任意小。

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

定义 $(Va)(i)=a_j$ 当 $i\in A_j$，其余坐标为零。由两两不交性知定义无歧义，且该映射为线性，且 $\|Va\|_\infty\le\|a\|_\infty$。因每个 $A_j$ 非空，选 $i_j\in A_j$，则 $(Va)(i_j)=a_j$，得到反向不等式，故 $V$ 等距。令 $(Wb)_j=b_{i_j}$，为线性映射且范数不超过一，取常一序列知范数为一。又 $(WVa)_j=(Va)(i_j)=a_j$，故 $WV=I$。于是 $V(\ell^\infty)$ 为范数一投影 $VW$ 的闭像。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

无须假定每个 $A_j$ 非空，仍可按上题定义范数不超过一的 $V$，且 $Ve_j=\mathbf1_{A_j}$。对于固定 $a\in\ell^\infty$，$(V^*\varphi_n)(a)=\varphi_n(Va)\to0$，故 $(V^*\varphi_n)$ 是 $(\ell^\infty)^*$ 中弱星零列。由 Phillips 引理得

$$
\sum_j|\varphi_n(\mathbf1_{A_j})|
=\sum_j|(V^*\varphi_n)(e_j)|\longrightarrow0.
$$

对每个固定 $n$ 及任意有限集 $F$，选标量 $\lambda_j$（$j\in F$）使 $|\lambda_j|\le1$ 且 $\lambda_j\varphi_n(\mathbf1_{A_j})=|\varphi_n(\mathbf1_{A_j})|$（零值处可取 $\lambda_j=0$）。由两两不交性，$\|\sum_{j\in F}\lambda_j\mathbf1_{A_j}\|_\infty\le1$，故 $\sum_{j\in F}|\varphi_n(\mathbf1_{A_j})|\le\|\varphi_n\|$。取有限部分和的上确界即得绝对和有界。证明无须假定相应的集合函数可数可加。

</div>

<div data-mb-solution="ch116-ex05-answer" data-mb-for="ch116-ex05">

假设存在有界线性满射 $Q:\ell^\infty\to c_0$。由于母空间 Grothendieck，商空间 $c_0$ 也 Grothendieck；它可分，故必反身。但 $c_0^{**}=\ell^\infty$ 而自然嵌入非满射，故矛盾。无限维 $\ell^1$ 同样可分且非反身，例如其标准基序列无弱收敛子列（Schur 性），所以也不可能是该有界线性满射的目标。

若存在 $\ell^\infty$ 到 $c_0$ 的有界投影，当然给出到 $c_0$ 的有界线性满射。因此上述结论比第114章的无投影推论更强，它甚至禁止不要求在 $c_0$ 上为恒等的满射；前章仅用 Phillips 引理的证明则不需要本章引入的测度弱紧判据。

</div>

## 第一百一十七章

<div data-mb-solution="ch117-ex01-answer" data-mb-for="ch117-ex01">

设 $U_j=\{x:f_j(x)\ne0\}$，取连续非负函数 $g_j(x)=\min(1,|f_j(x)|)$。其余零集仍为 $U_j$，而

$$
g=\sum_{j\ge1}2^{-j}g_j
$$

由 Weierstrass 判别法知该级数一致收敛，故 $g$ 连续非负。由于所有项非负，$g(x)>0$ 当且仅当至少有一项 $g_j(x)>0$，故 $\{g>0\}=\bigcup_jU_j$，为余零集。若 $K$ 基本不连通，则按定义其闭包开，而闭包本身为闭集，故为开闭集。

</div>

<div data-mb-solution="ch117-ex02-answer" data-mb-for="ch117-ex02">

若 $U\cap V=\emptyset$ 且 $V$ 开，则 $V\cap\overline U=\emptyset$：否则 $V$ 是与 $U$ 不交的开邻域，却包含 $U$ 闭包中的一点，矛盾。若 $\overline U$ 也是开集，则 $K\setminus\overline U$ 为闭集，且包含 $V$，故包含 $\overline V$。于是 $\overline U\cap\overline V=\emptyset$。对不交开闭集族 $C_j$，有限值序列的不同坐标值对应不交下标集合 $A_i$；相应并集 $\bigcup_{j\in A_i}C_j$ 是不交开集。它们的闭包由基本不连通性知为开闭集，再由本题结论，各闭包两两不交。

</div>

<div data-mb-solution="ch117-ex03-answer" data-mb-for="ch117-ex03">

对有限值序列 $a$，拼接函数在 $C_j$ 上为 $a_j$，在 $\overline{\bigcup_j C_j}$ 的补集上为零；由稠密性知至多有一个满足这些条件的连续函数。若 $a,b$ 为有限值序列，$a+b$ 和与标量的乘积仍为有限值序列，$V(a)+V(b)$ 及标量倍满足对应取值条件，故由唯一性 $V$ 线性。各有限值块的开闭支撑两两不交，故 $\|Va\|_\infty\le\|a\|_\infty$。由有限值序列在 $\ell^\infty$ 的范数下稠密且 $C(K)$ 完备，$V$ 存在唯一的保范数有界线性延拓。若每个 $C_j$ 非空，选 $x_j\in C_j$，定义

$$
Wf=(f(x_j))_{j\ge1}\in\ell^\infty.
$$

该算子范数不超过一且在常值函数一处达到一。由构造知 $WVa=a$，该式先对有限值序列成立，再由连续性推广至所有有界序列。因此 $W$ 是范数一的左逆，$V$ 等距。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

每个 $1/n$ 是孤立点，其单点开闭。零点的邻域基可取 $K_N=\{0\}\cup\{1/n:n\ge N\}$，这些集合开闭（补集是有限个孤立单点）。故该空间具有开闭集基。取 $U=\{1/(2n):n\ge1\}$，它是可数个开闭集的并，因而为余零集。其闭包是 $U\cup\{0\}$，它不包含零点的任何一个尾部邻域，故非开集。因此该空间不是基本不连通空间。

若指定序列 $a_n=(-1)^n$，若存在连续函数满足 $f(1/n)=a_n$，则 $1/n\to0$ 必有 $a_n\to f(0)$，但该序列不收敛，故不存在这样的连续函数。因此这一赋值不具有连续延拓。

</div>

<div data-mb-solution="ch117-ex05-answer" data-mb-for="ch117-ex05">

由离散集合 $I$ 在 $\beta I$ 中稠密可知：对于开集 $U$，每个 $x\in U$ 的任意邻域与 $U\cap I$ 相交，故 $U\subset\overline{U\cap I}$；反之有 $\overline{U\cap I}\subset\overline U$。因此 $\overline U=\overline{U\cap I}$。任何 $A\subset I$ 的指标函数在离散空间连续有界，延拓至紧化后只取零或一（由稠密性），其取值为一的集合恰为 $\overline A$，于是开闭。故 $\overline U$ 开，即极端不连通。由 $\ell^\infty(I)\cong C(\beta I)$，本章定理给出 Grothendieck 性质。

若 $I$ 无限，在通常选择公理下取可数个互不相同的指标 $i_j$。在这些指标外取值为零且沿 $j$ 趋零的序列构成等距同构于 $c_0$ 的闭子空间。若 $\ell^\infty(I)$ 自反，则其闭子空间自反，但 $c_0$ 非自反，矛盾。因此这是非自反的 Grothendieck 空间。

</div>

## 第一百一十八章

<div data-mb-solution="ch118-ex01-answer" data-mb-for="ch118-ex01">

若每个非空可数有序上界的集合都有最小上界，则递增且具有序上界的序列是特殊情形。反之，设 $\{x_1,x_2,\ldots\}$ 有一个序上界 $y$，令 $z_n=x_1\vee\cdots\vee x_n$。$z_n$ 递增且 $z_n\le y$，故存在 $z=\sup_nz_n$。每个 $x_i\le z$，且各 $x_i$ 的任一共同上界也是所有 $z_n$ 的共同上界，故不小于 $z$。故 $z$ 为原集合的上确界。有限集的上确界可直接取有限格并。

范数有界与具有序上界是不同的条件。例如 $c_0$ 的标准单位向量 $e_n$ 的范数均为一，但若存在序上界 $y\in c_0$，则每个 $y_n\ge1$，与 $y_n\to0$ 矛盾。故仅有范数有界性不足以应用可数 Dedekind 完备性。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

令 $f(x)=\max(0,x-1/2)$，$f_n(x)=\min(nf(x),1)$。它们连续、非负、递增且以常值函数一为上界。若存在序上确界 $F\in C([0,1])$，则 $0\le F\le1$，且原函数序列在 $(1/2,1]$ 上逐点收敛于一，故在 $[1/2,1]$ 上 $F=1$。另一方面，对任意 $x<1/2$，可取连续函数 $\eta:[0,1]\to[0,1]$，$\eta(x)=1$ 且在 $[1/2,1]$ 上为零。于是 $(1-\eta)F$ 仍为全部 $f_n$ 的上界，由最小上界性得 $F(x)=0$。因此 $F=0$ 于 $[0,1/2)$、$F=1$ 于 $[1/2,1]$，不连续，矛盾。这证明该空间不具可数 Dedekind 完备性。

</div>

<div data-mb-solution="ch118-ex03-answer" data-mb-for="ch118-ex03">

对 $F(x)=\sup\{r\in\mathbb Q:x\in C_r\}$，若 $F(x)>t$，存在 $r>t$ 且 $x\in C_r$，反之亦然；故 $\{F>t\}=\bigcup_{r>t}C_r$ 开。若 $F(x)<t$，选取 $r$ 严格介于两者之间，必有 $x\notin C_r$。反之，若某 $r<t$ 使 $x\notin C_r$，由于 $C_r$ 关于 $r$ 单调递减，$F(x)\le r<t$。故 $\{F<t\}=\bigcup_{r<t}(K\setminus C_r)$ 亦开。因此 $F$ 连续。

对任意 $n$，取有理数 $r<f_n(x)$，则 $x\in U_r\subset C_r$，令 $r\uparrow f_n(x)$ 得 $F(x)\ge f_n(x)$。任意连续共同上界 $g$ 在 $U_r$ 上严格大于 $r$，故在 $C_r$ 上至少为 $r$，从而 $g(x)\ge F(x)$，证得最小上界。逐点上确界不一定连续。具体取 $K=\beta\mathbb N$，将 $f(j)=1/j$ 延拓为连续函数 $f$，其在非主超滤子处为零（因为对任意正阈值，大于该阈值的自然数集合有限）。令 $U=\{f>0\}=\mathbb N$，这是稠密非闭的余零集。$f_n=\min(nf,1)$ 的逐点上确界为 $\mathbf1_U$，而其连续格中的序上确界为 $\mathbf1_{\overline U}=1$，故不能以逐点上确界替代。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

由第一题，只需处理递增且有序上界的序列 $f_n\in L^\infty$。取各自的可测代表和上界 $g$ 的代表。序关系给每条 $f_n\le f_{n+1}$、$f_n\le g$ 各有一个可测零集作为例外；有限本质范数的下上界也各有零集。把这些可数例外并成一个零集 $N$。在补集上定义 $F(\omega)=\sup_n f_n(\omega)$，在 $N$ 上置零，因可数上确界而 $F$ 可测（不要求底空间有拓扑）。在 $N$ 外 $f_1\le F\le g$，故 $F\in L^\infty$。对任何其他序上界 $h$，将 $f_n\le h$ 的可数例外零集也并起来，在满测集上 $F\le h$，于是 $F$ 是序上确界。

不可数个可测零集的并未必为零，甚至未必可测。例如 Lebesgue 区间的每个单点均为零测集，但所有单点的并为整个区间，具有正测度。这里仅说明上述可数并零集的证明不能直接推广；不能据此断言该测度空间的 $L^\infty$ 不具通常的 Dedekind 完备性。

</div>

<div data-mb-solution="ch118-ex05-answer" data-mb-for="ch118-ex05">

Rademacher 函数 $r_j$ 在 $L^2[0,1]$ 中正交归一。由 Bessel 不等式得

$$
\sum_j\left|\int_0^1 f(t)r_j(t)dt\right|^2\le\|f\|_{L^2}^2
\le\|f\|_{L^\infty}^2.
$$

因此 $T$ 有界线性且范数不超过一。因为 $Tr_j=e_j$，且 $\|r_j\|_\infty=1$，其的单位球像含有一个不存在范数收敛子列的序列，故 $T$ 非紧（事实上范数等于一）。$\ell^2$ 自反，所以该有界算子弱紧，亦满足 Grothendieck 性质所得结论。若目标为 $\ell^1$，其可分，由 Grothendieck 性质及第115章知任意有界算子弱紧；再由 $\ell^1$ 的 Schur 性与 Eberlein–Šmulian 定理，弱紧算子单位球像相对范数紧，故紧。

</div>

## 第一百一十九章

<div data-mb-solution="ch119-ex01-answer" data-mb-for="ch119-ex01">

由于 $-r_3$ 与 $r_3$ 同分布并独立于其他两项，原和的分布与 $r_1+2r_2+r_3$ 相同。在八种等概率的符号配置中 $-4,4$ 各出现一次，$-2,2$ 各出现两次，零出现两次。因此

$$
\mathbb E|S|=2,\quad \mathbb E S^2=(2\cdot16+4\cdot4)/8=6,\quad
\mathbb E S^4=(2\cdot256+4\cdot16)/8=72.
$$

四阶矩公式亦给出 $3\cdot6^2-2(1+16+1)=72$。L¹ 范数下界为 $\sqrt6/\sqrt3=\sqrt2$、上界为 $\sqrt6$，绝对值的期望为2，介于两界之间。

</div>
<div data-mb-solution="ch119-ex02-answer" data-mb-for="ch119-ex02">

设 $Ja_m$ 在 $L^1$ 中收敛到 $f$。由 $\|a_m-a_n\|_2\le\sqrt3\|Ja_m-Ja_n\|_1$，系数序列在Banach 空间 $\ell^2$ 中 Cauchy，收敛至某 $a$。再由 $\|J(a_m-a)\|_1\le\|a_m-a\|_2$，得 $Ja_m\to Ja$；由极限唯一性得 $f=Ja$，故其像为闭子空间。对于任意 $f=Ja$，$\|J^{-1}f\|_2=\|a\|_2\le\sqrt3\|f\|_1$，即 $\|J^{-1}\|\le\sqrt3$。

</div>
<div data-mb-solution="ch119-ex03-answer" data-mb-for="ch119-ex03">

任何原像 $f$ 都满足 $|c|=\|Tf\|_2\le\|f\|_\infty$。取 $f=cr_j$，由正交归一性 $Tf=ce_j$，且 $\|f\|_\infty=|c|$。因此所求下确界为 $|c|$ 且该下确界可取到。零坐标的情形同样由 $f=0$ 得出。

</div>
<div data-mb-solution="ch119-ex04-answer" data-mb-for="ch119-ex04">

第115章的算子刻画表明从 Grothendieck 空间到可分 Banach 空间的所有有界算子均弱紧。第119.3节又证明 DP 空间上的弱紧算子严格奇异，故结论成立。这类算子不一定紧：$L^\infty[0,1]$ 具有上述两种性质，目标 $\ell^2$ 可分；系数算子 $T$ 满足 $Tr_j=e_j$，而 $(r_j)$ 范数有界、$(e_j)$ 不存在范数收敛子列，所以 $T$ 非紧。

</div>
<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

若存在有界线性 $R:Y\to X$ 使 $AR=I$，则 $P=I-RA$ 满足 $AP=0$，在 $\ker A$ 上 $P$ 是恒等，故为到该核的有界投影。反之，若 $P$ 是到 $\ker A$ 的有界投影，则闭子空间 $M=\ker P$ 上的 $A|_M$ 单射：若 $Ax=0$ 且 $Px=0$，则 $Px=x=0$；满射：任意原像减去其在 $P$ 下的像即属于 $M$。由有界逆定理得 $R=(A|_M)^{-1}$。若 $Y$ 无限维，$M$ 也无限维，$A|_M$ 有下界 $1/\|R\|$，与严格奇异性矛盾。

</div>

## 第一百二十章

<div data-mb-solution="ch120-ex01-answer" data-mb-for="ch120-ex01">

设 $M>0$。若 $|s|>M$，令 $u=|s|/M>1$；此时 $\frac{u-1}{u^2}\le1/4$ 等价于 $4u-4\le u^2$，即 $(u-2)^2\ge0$。因双方非负，平方后乘以 $s^4/M^2$，得

$$
(|s|-M)^2\le s^4/(16M^2).
$$

在 $s=\pm2M$ 时等号成立且误差平方为 $M^2>0$，故不能采用更小的常数。$|s|\le M$ 时原不等式因左侧误差为零而成立，零点亦为平凡的等号情形。

</div>
<div data-mb-solution="ch120-ex02-answer" data-mb-for="ch120-ex02">

选取该常数时有 $q=1/2$，$c/(1-q)=\sqrt3$。要求 $2^{-N}\le10^{-6}$，即 $N\ge\log_2 10^6$，最小整数为20（$2^{19}=524288<10^6<1048576=2^{20}$）。故迭代20次后系数残差范数不超过 $2^{-20}\|b\|_2$，原像级数余项范数不超过 $\sqrt3\,2^{-20}\|b\|_2$。

</div>
<div data-mb-solution="ch120-ex03-answer" data-mb-for="ch120-ex03">

令 $b=he_j$，$h\ne0$。此时 $Jb=hr_j$ 绝对值恒为 $|h|$，而 $M=c|h|$ 且 $c=\sqrt3/2<1$。故 $L_c(b)=chr_j$，$TL_c(b)=cb$，下一步残差为 $(1-c)b$。由实齐次性，第 $k$ 次迭代的输出 $f_k=c(1-c)^khr_j$，所以

$$
R_c(b)=\sum_{k=0}^\infty c(1-c)^khr_j=hr_j .
$$

$h=0$ 时原像为零。

</div>
<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

设 $u_j=Ae_j$，取其实可测代表，记 $u(t)=(u_j(t))_{j=1}^n$。由 Cauchy–Schwarz，对任意固定 $a$，$|(Aa)(t)|=|\sum_j a_ju_j(t)|\le\|a\|_2\|u(t)\|_2$ 几乎处处，故 $\|A\|\le\operatorname{ess\,sup}\|u(t)\|_2$。反向在单位球面中选取可数稠密集合，并除去这些单位向量各自范数估计所对应的例外零集之并；在补集上由连续性知所有单位向量满足 $|\langle a,u(t)\rangle|\le\|A\|$，对单位向量取上确界后再取本质上确界得反向不等式。若 $n=4$ 且 $A$ 为右逆，有 $\mathbb E u_jr_i=\delta_{ij}$，由 Cauchy–Schwarz 得 $4=\mathbb E\sum_{j=1}^4u_jr_j\le2\|A\|$。而标准 Rademacher 和的范数不超过2；取单位向量 $(1,1,1,1)/2$，在全正号的正测度集合上取得值2，故最小范数为2。

</div>
<div data-mb-solution="ch120-ex05-answer" data-mb-for="ch120-ex05">

由有限支撑保持性知，同一构造给出 $T_n$ 的右逆，且取 $c=\sqrt3/2$ 后 $\|R_c(b)\|_\infty\le\sqrt3\|b\|_2$，常数与 $n$ 无关。若该映射线性，则为范数不超过 $\sqrt3$ 的线性右逆，但120.4节表明任何线性右逆范数至少 $\sqrt n$；当 $n\ge4$，$\sqrt n\ge2>\sqrt3$，矛盾。有限维满射确有线性右逆，本例的标准 Rademacher 和即为一个线性右逆；上述结论说明线性右逆无法达到非线性构造中与维数无关的范数上界。

</div>

## 第一百二十一章

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

由开映射定理可知存在 $c>0$，使所有满足 $\|y\|<c$ 的向量均有范数小于一的原像。给定 $y\ne0$，令 $u=cy/(2\|y\|)$，则 $\|u\|=c/2<c$，存在 $Tx'=u$ 且 $\|x'\|<1$。取 $x=(2\|y\|/c)x'$，由线性性 $Tx=y$ 且 $\|x\|\le(2/c)\|y\|$，故可取 $K=2/c$。$y=0$ 时直接取 $x=0$ 即满足全部要求。

</div>
<div data-mb-solution="ch121-ex02-answer" data-mb-for="ch121-ex02">

每个 $w_j(y)=2^{-j}(\theta-\|y-y_j\|)_+$ 都连续，且 $0\le w_j(y)\le2^{-j}\theta$。由于 $\sum_j2^{-j}=1$，由 Weierstrass 判别法知标量级数一致收敛，故 $W$ 连续。对于每个 $y$，因 $(y_j)$ 稠密，存在 $j$ 使 $\|y-y_j\|<\theta$，对应权函数值严格为正，故 $W(y)>0$。又

$$
\sup_{y\in S_Y}\|w_j(y)x_j\|\le 2^{-j}\theta K,
$$

由于 $\sum_j 2^{-j}\theta K<\infty$，且 $X$ 完备，向量级数绝对且一致收敛，其和为连续映射。固定 $y\in S_Y$，由 $W(y)>0$ 及连续性，在 $y$ 的某邻域内 $W$ 具有正下界，故分式连续。若 $Y$ 有限维，球面紧且 $W$ 连续正，故存在统一正下界。若 $Y$ 无限维，则任取 $N$，由 Riesz 引理选单位向量到前 $N$ 个中心线性张成的距离大于 $\theta$，前 $N$ 个权重均为零，从而 $W(y)\le\theta 2^{-N}$，所以没有统一正下界。然而逐点局部正下界已足以保证连续性。

</div>
<div data-mb-solution="ch121-ex03-answer" data-mb-for="ch121-ex03">

令 $S_1(y)=(S_0(y)-S_0(-y))/2$，则 $S_1(-y)=-S_1(y)$，且 $\|S_1(y)\|\le(\|S_0(y)\|+\|S_0(-y)\|)/2\le K$。同样

$$
TS_1(y)-y=\tfrac12[(TS_0(y)-y)-(TS_0(-y)+y)],
$$

故范数不超过 $\theta$。径向扩张 $S(y)=\|y\|S_1(y/\|y\|)$ 具有正齐次性，由奇性亦知其关于负标量齐次，零标量情形由定义成立。$y\ne0$ 时它连续；当 $y\to0$，$\|S(y)-S(0)\|\le K\|y\|\to0$，故在零连续。径向扩张还给出 $\|S(y)\|\le K\|y\|$ 与 $\|TS(y)-y\|\le\theta\|y\|$。

</div>
<div data-mb-solution="ch121-ex04-answer" data-mb-for="ch121-ex04">

例如取 $\theta=1/10$，则截面的增长界常数为 $K/(1-\theta)=10\sqrt3/9<2$（平方比较 $300/81<4$）。令 $R_M(y)=\sum_{n=0}^{M-1}S(e_n(y))$，由递推恒等式得残差 $y-TR_M(y)=e_M(y)$，故 $\|TR_M(y)-y\|\le10^{-M}\|y\|$。因此由几何上界，对所有 $M\ge4$ 均保证残差范数不超过 $10^{-4}\|y\|$；在 $M=4$ 时原像级数余项范数不超过 $(10\sqrt3/9)10^{-4}\|y\|$。

</div>
<div data-mb-solution="ch121-ex05-answer" data-mb-for="ch121-ex05">

若 $R(y)=R(z)$，应用 $T$ 得 $y=z$，因此 $R:Y\to R(Y)$ 是连续双射。对任意 $x=R(y)$，$T(x)=y$，故其逆映射恰为 $T|_{R(Y)}$，为连续映射。因此该映射为同胚。这里 $R(Y)$ 只赋予诱导拓扑；它不一定为线性子空间，而且 $R$ 未必可加。故这一拓扑同胚不必是 Banach 空间线性同构，亦不能推出有界线性右逆。

</div>

## 第一百二十二章

<div data-mb-solution="ch122-ex01-answer" data-mb-for="ch122-ex01">

若 $e,e+h$ 属于较小球内，则对核支撑上的每个 $u$，$e-u,e+h-u$ 均属于 $S$ 原定义球内。因此

$$
\begin{aligned}
\|S_\phi(e+h)-S_\phi(e)\|
&\le\int_E \phi(u)\|S(e+h-u)-S(e-u)\|du\\
&\le L\|h\|\int_E\phi(u)du=L\|h\|.
\end{aligned}
$$

这一估计利用了核的非负性及其积分为一。若在原球边界附近直接作同样卷积，则某些 $e-u$ 可能超出 $S$ 定义域；限制到较小球可保证卷积良定义，而无须延拓。

</div>
<div data-mb-solution="ch122-ex02-answer" data-mb-for="ch122-ex02">

取固定紧球 $K$，将卷积表示为 $S_\phi(e)=\int_K\phi(e-v)S(v)dv$。$S(v)$ 连续有界，标量函数 $\phi$ 在包含 $e-K$ 的紧集上可微且其一阶 Taylor 余项关于积分变量一致趋零。因此

$$
D S_\phi(e)[h]=\int_K D\phi(e-v)[h]\,S(v)dv.
$$

为此将 $\phi(e+h-v)-\phi(e-v)-D\phi(e-v)[h]$ 除以 $\|h\|$，其在 $v\in K$ 一致趋零，利用 $\|S(v)\|$ 的可积上界即得 Fréchet 微分。高阶微分同理。对任意方向 $h$，较小球内差商 $\|[S_\phi(e+th)-S_\phi(e)]/t\|\le L\|h\|$。令 $t\to0$ 得 $\|D S_\phi(e)[h]\|\le L\|h\|$，故导数算子范数至多 $L$。

</div>
<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

若 $Y=\{0\}$，零右逆（以及零截面）给最优常数零。若 $Y\ne\{0\}$ 且存在局部 Lipschitz 截面，应用第122.1节定理于 $E=Y$，得到同一范数界的有界线性右逆。反之若有界线性 $A:Y\to X$ 满足 $TA=I$，其在全空间的 Lipschitz 常数等于 $\|A\|$，自然限制为任意开球上的 Lipschitz 截面。因此所有局部 Lipschitz 截面常数的下确界与所有线性右逆范数的下确界相等：前一集合的每个常数都是后一集合某个元素的上界，反向由线性右逆本身作为截面给出。若最小值之一达到，则相应另一最小值也能达到，但不需声称一般最小值总存在。

</div>
<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

第120章证明 $n$ 坐标的线性右逆最小范数为 $\sqrt n$。应用第122.1节线性化可知任意局部 Lipschitz 截面的常数不小于 $\sqrt{25}=5$。另一方面

$$
A(a_1,\ldots,a_{25})=\sum_{j=1}^{25}a_jr_j
$$

由 Rademacher 函数的正交性知其为线性右逆，范数至多 $\sqrt{25}=5$（Cauchy–Schwarz），取所有系数均为 $1/5$ 并利用全正号事件具有正测度，知等号成立。因此将其限制于任意非空开球得到常数为5的 Lipschitz 截面；线性映射的范数也等于其限制在非空开球上的最优 Lipschitz 常数（沿任意方向可在开球内选取足够短的线段）。

</div>
<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

设 $R$ 在全空间一致连续，取 $a>0$，使 $\|u-v\|\le a$ 时 $\|R(u)-R(v)\|\le1$。给定 $y\ne z$，设 $\lambda=a/\|y-z\|$，则 $\|\lambda y-\lambda z\|=a$，由正齐次性

$$
\|R(y)-R(z)\|=\lambda^{-1}\|R(\lambda y)-R(\lambda z)\|
\le a^{-1}\|y-z\|.
$$

故该映射全局 Lipschitz 连续。第122.3节已证明 Rademacher 系数算子不存在局部 Lipschitz 截面，所以第121章的实齐次连续截面不可能在全空间一致连续。另一方面第121.3节有 $R(0)=0,\|R(y)\|\le K/(1-\theta)\|y\|$，因而满足相对于原点的线性增长估计；该估计不能推出对任意两点的 Lipschitz 界。

</div>

## 第一百二十三章

<div data-mb-solution="ch123-ex01-answer" data-mb-for="ch123-ex01">

取任意 $\|y\|=1$，$E=\operatorname{span}\{y\}$。由 $TS_Ey=y$，有 $1\le\|T\|\|S_Ey\|\le\|T\| C$。因此若目标空间非零，必有 $\|T\|C\ge1$。

在乘积 $K=\prod_{y\in Y}C\|y\|B_{X^{**}}$ 中，加法条件 $s(u+v)-s(u)-s(v)=0$ 是有限坐标之间的线性等式，对任意 $x^*$ 评价后得到连续标量函数的零点条件，故为闭条件。数乘条件同理；提升条件可由全部 $y^*\in Y^*$ 的评价等式 $s(y)(T^*y^*)=y^*(y)$ 表示，亦为闭条件。

任取有限个此类约束，将其中出现的有限个向量（含 $u+v,\lambda u$ 等）的线性张成记为 $E$，在相应坐标上以 $J_XS_E$ 赋值。每个赋值均属于对应球，所有给定线性约束和提升约束均由 $S_E$ 保证。其余坐标置零。故闭条件族具有有限交性质。

</div>
<div data-mb-solution="ch123-ex02-answer" data-mb-for="ch123-ex02">

对每个整数 $m\ge1$，应用本章定理，取常数 $C+1/m$ 得到双对偶截面，范数不超过 $C+1/m$。为达到常数 $C$，在固定紧乘积

$$
K=\prod_{y\in Y}(C+1)\|y\|B_{X^{**}}
$$

中考虑所有线性及提升闭条件，并加入对每个 $m,y$ 的范数条件 $\|s(y)\|\le(C+1/m)\|y\|$。这些范数约束为弱星闭条件，因为范数是对单位对偶球评价绝对值的上确界。任取有限个条件，取其中最大的 $m$ 的双对偶截面（没有范数条件时任选 $m=1$），即可满足所有选定条件。由紧性得共同满足条件的元素，令 $m\to\infty$ 即知其范数至多 $C$。

也可直接在有限交证明中使用范数 $C+1/m$ 的局部提升；其中须采用同一个紧乘积，并同时施加所有范数约束。

</div>
<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

由 $S$ 定义 $R:X^*\to Y^*$ 为 $(Rx^*)(y)=(Sy)(x^*)$，则 $RT^*=I$。$P=T^*R$ 满足 $P^2=T^*RT^*R=P$，且值域为 $T^*Y^*$，范数至多 $\|T\|\|S\|$。

反之，设 $P:X^*\to T^*Y^*$ 是有界投影，并在其值域上为恒等。由于 $T$ 满射，由开映射定理存在 $K$，对每个 $y$ 可选取 $Tx=y,\|x\|\le K\|y\|$。因此对每个 $y^*\in Y^*$，

$$
|y^*(y)|=|(T^*y^*)(x)|\le K\|T^*y^*\|\|y\|.
$$

对单位球取上确界，得 $\|y^*\|\le K\|T^*y^*\|$，故 $T^*$ 单射且在值域上的逆范数不超过 $K$。令 $R=(T^*)^{-1}P$，便有 $RT^*=I$。由正文的构造 $S=R^*J_Y$，满足 $T^{**}S=J_Y$。该方向未要求投影弱星连续，因此只能得到双对偶截面。

</div>
<div data-mb-solution="ch123-ex04-answer" data-mb-for="ch123-ex04">

若 $TS_0=I$，则 $P=I_X-S_0T$ 满足 $TP=0$，故其值域包含于 $M=\ker T$；且对 $x\in M$ 有 $Px=x$，因此 $P$ 是到 $M$ 的投影，$\|P\|\le1+\|S_0\|\|T\|$。

反之，若 $P$ 是 $X$ 到 $M$ 的有界投影，令 $N=\ker P$（闭子空间）。$T|_N:N\to Y$ 单射，因为若 $x\in N\cap\ker T$，则 $Px$ 既等于零，也等于 $x$。该限制映射亦满射：对任意 $y=Tx$，有 $T(x-Px)=y$ 且 $x-Px\in N$。故由有界逆定理，$S_0=(T|_N)^{-1}$ 是有界线性右逆。

若 $M$ 自反且一致有限维提升常数为 $C$，第123.4节给出 $\|S_0\|\le C$；代入上述构造得 $P=I_X-S_0T$、$\|P\|\le1+C\|T\|$。

</div>
<div data-mb-solution="ch123-ex05-answer" data-mb-for="ch123-ex05">

令 $S_0=\Pi S:Y\to X$，它是有界线性映射，范数至多 $\|\Pi\|C$。由兼容条件与双对偶右逆等式，

$$
J_YTS_0=J_YT\Pi S=T^{**}S=J_Y .
$$

$J_Y$ 单射，故 $TS_0=I$。

仅有 $\Pi J_X=I_X$，只能保证两算子 $J_YT\Pi$ 与 $T^{**}$ 在 $J_X(X)$ 上一致，而 $Sy$ 未必在规范像中。它们未必关于相应弱星拓扑连续，不能由 Goldstine 定理所给弱星稠密性推出相等；若希望如此推理，必须验证两算子的弱星连续性或另证相容等式。事实上下一章的 $T=\pi:\ell^\infty\to\ell^\infty/c_0$ 给出反例：因 $\ell^\infty=(\ell^1)^*$，有有界线性映射 $\Pi=(J_{\ell^1})^*:(\ell^\infty)^{**}\to\ell^\infty$，且 $\Pi J_{\ell^\infty}=I$（直接评价 $\ell^1$ 元素即得）。第124章给出双对偶截面，却由 Phillips 引理知原空间无有界线性截面。故该 $\Pi$ 不能满足额外相容条件，并且合成 $\Pi S$ 不能是原空间的线性右逆。

</div>

## 第一百二十四章

<div data-mb-solution="ch124-ex01-answer" data-mb-for="ch124-ex01">

令 $L=\limsup_n |x_n|$。由于任意 $z\in c_0$ 均有 $|x_n-z_n|-|x_n|$ 的绝对值不超过 $|z_n|\to0$，故 $\|x-z\|_\infty\ge L$。由有限截断逼近得距离不超过 $L$，如正文所示。

为使距离下确界取到，令 $w_n=\max(-L,\min(x_n,L))$，$z_n=x_n-w_n$。则 $|z_n|=(|x_n|-L)_+\to0$（由上极限定义），所以 $z\in c_0$。而 $\|x-z\|_\infty=\|w\|_\infty\le L$，结合下界知距离为 $L$，且 $\pi w=\pi x$。当 $L=0$ 时取 $z=x$ 即可。注意本构造依赖原序列代表元，并未定义商上的单值截面：例如常一序列与其第一项改为零所得序列代表同一商向量，二者均有 $L=1$ 而剪裁后仍为两个不同原像。因此不能据此断言存在商向量的线性选择。

</div>
<div data-mb-solution="ch124-ex02-answer" data-mb-for="ch124-ex02">

给定线性提升 $L:E\to X$，令 $(Ly)_n=\lambda_n(y)$。对单位球面与坐标指标取上确界的次序可以交换，故

$$
\sup_{n>N}\|\lambda_n\|=
\sup_{\|y\|=1}\sup_{n>N}|\lambda_n(y)|
=\sup_{\|y\|=1}\|P_N L y\|_\infty.
$$

由商范数公式，右端上确界所对应的函数随 $N$ 逐点单调递减至一，且连续。由紧单位球面的有限子覆盖论证知该收敛一致，从而上述上确界趋一。

令 $\widetilde\lambda_n=\lambda_n/\max(1,\|\lambda_n\|)$，为与输入 $y$ 无关的标量乘法，故 $S_Ey=(\widetilde\lambda_n(y))_n$ 线性。且

$$
|(S_Ey)_n-(Ly)_n|
\le(\|\lambda_n\|-1)_+\|y\|\longrightarrow0.
$$

故差属于 $c_0$，$\pi S_Ey=y$。由 $\|\widetilde\lambda_n\|\le1$ 得 $\|S_Ey\|_\infty\le\|y\|$，再由商映射的范数估计得反向不等式，故等距。

</div>
<div data-mb-solution="ch124-ex03-answer" data-mb-for="ch124-ex03">

取稠密列 $(y_j)$，固定代表元 $x^{(j)}$，并在 $E_m=\operatorname{span}\{y_1,\ldots,y_m\}$ 上取等距提升 $S_m$。对每个 $j\le m$，因 $\pi S_m y_j=\pi x^{(j)}$，二者差属于 $c_0$，可选取统一的整数 $N_m>N_{m-1}$ 使 $|(S_m y_j)_n-x_n^{(j)}|\le1/m$ 对 $n\ge N_m$ 及所有 $j\le m$ 成立。

对 $N_m\le n<N_{m+1}$，将坐标泛函 $(S_m\cdot)_n$ 以保持范数的方式延拓至 $E$，记作 $\lambda_n$。对 $n<N_1$ 取 $\lambda_n=0$。于是 $\|\lambda_n\|\le1$，而 $Sy=(\lambda_n(y))_n$ 给有界线性映射。固定 $j$，当 $n\ge N_j$，其块指标 $m(n)\ge j$，$\lambda_n(y_j)=(S_{m(n)}y_j)_n$，故误差不超过 $1/m(n)\to0$。因此对每个 $j$，$\pi Sy_j=y_j$。

由 $\pi S$ 与自然嵌入均连续，上述等式由稠密性延拓至整个 $E$。最后利用 $\pi$ 与 $S$ 均为收缩映射，有 $\|y\|=\|\pi Sy\|\le\|Sy\|\le\|y\|$，故 $S$ 等距。该构造无须相邻提升彼此相容，仅需对同一组代表元进行尾部近似。

</div>
<div data-mb-solution="ch124-ex04-answer" data-mb-for="ch124-ex04">

$\mathcal A$ 由各坐标值 $a_n=\varphi(e_n)$ 唯一确定，且 $(\mathcal A\varphi)(e_n)=a_n$，所以 $\mathcal A^2=\mathcal A$，其值域为全部由 $\ell^1$ 系数表示的泛函。$\mathcal N=I-\mathcal A$ 因而也是投影，值域为 $c_0^\perp$。由正文的范数可加性，$\|\mathcal A\|,\|\mathcal N\|\le1$。$\mathcal A$ 的值域含非零坐标泛函，$\mathcal N$ 的值域含非零商泛函的拉回：常一序列的商范数为一，Hahn–Banach 定理给出在该商向量上非零的 $Y^*$ 元素。非零投影范数至少一，所以两者范数均为一。

$\pi^*$ 是 $Y^*$ 到 $c_0^\perp$ 的等距同构，故 $R=(\pi^*)^{-1}\mathcal N$ 的范数至多一，且对 $\psi\in Y^*$，$\pi^*\psi\in c_0^\perp$，故 $\mathcal N\pi^*\psi=\pi^*\psi$，$R\pi^*\psi=\psi$。取任意非零 $\psi$，则 $\|\psi\|=\|R\pi^*\psi\|\le\|R\|\|\psi\|$，故 $\|R\|=1$。

</div>
<div data-mb-solution="ch124-ex05-answer" data-mb-for="ch124-ex05">

若这样的 $P$ 存在，对每个 $j$ 定义 $\mu_j(A)=(P\mathbf1_A)_j$。有限可加性来自 $P$ 的线性。任意有限分割 $\mathbb N=\bigsqcup_h A_h$ 中，选 $\sigma_h$ 使 $\sigma_h\mu_j(A_h)=|\mu_j(A_h)|$，则

$$
\sum_h|\mu_j(A_h)|=\left(P\sum_h\sigma_h\mathbf1_{A_h}\right)_j\le\|P\|.
$$

故总变差一致有界。对每个固定 $A$，$P\mathbf1_A\in c_0$，所以 $\mu_j(A)\to0$。第114章定理114.1 Phillips 引理给出 $\sum_n|\mu_j(\{n\})|\to0$。但 $\mathbf1_{\{n\}}=e_n\in c_0$，故 $Pe_n=e_n$，从而每个 $j$ 的单点绝对和恰为一，矛盾。

若对偶左逆 $R$ 弱星连续，由第123章结论得原空间有界线性右逆 $S$，进而 $P=I-S\pi$ 为上述投影。因此该对偶左逆必非弱星连续。这里引用第114章已证明的 Phillips 引理，不需要假定有限可加集合函数具有可数可加性。

</div>

## 第一百二十五章

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

取 $Y$ 的可数稠密列 $y_1,y_2,\ldots$，依次考察各项，只在当前 $y_j$ 不属于已选向量的有限线性张成时选取该向量。新选取的各向量均不属于先前所选向量的线性张成，所以得到线性无关序列 $(v_i)$。每个序列元素或被选取，或已属于当时的线性张成，故该稠密序列的各项均包含于 $\bigcup_n\operatorname{span}(v_1,\ldots,v_n)$，其闭包为 $Y$。因有限维子空间闭而原空间无限维，所选序列必含无穷多个元素。

给定原球半径 $\delta>0$，例如取 $e_i=\delta 2^{-i-2}v_i/\|v_i\|$。所得序列各项非零，保持原序列的线性无关性及线性张成，且 $\sum_{i\ge1}\|e_i\|=\delta/4<\delta/2$。故立方 $\sum_{i\le n}t_i e_i$（$0\le t_i\le1$）均包含于半径 $\delta/2$ 的球内，保证平移后仍处于原定义球内。

</div>
<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

当 $n=1$，

$$
A_1(se_1)=\int_0^1 R(y_0+(t+s)e_1)\,dt.
$$

将积分区间平移并减去 $A_1(0)$，得到 $\int_1^{1+s}R(y_0+te_1)dt-\int_0^sR(y_0+te_1)dt$，除以 $s$ 并取极限得

$$
S_1e_1=R(y_0+e_1)-R(y_0).
$$

在二维立方中，沿 $e_1$ 移位内层积分而保留 $t_2$，得到

$$
S_2e_1=\int_0^1[R(y_0+e_1+t_2e_2)-R(y_0+t_2e_2)]dt_2.
$$

同理沿另一坐标得到

$$
S_2e_2=\int_0^1[R(y_0+t_1e_1+e_2)-R(y_0+t_1e_1)]dt_1.
$$

将 $T$ 与这些积分交换，由 $TR(y)=y$，每个被积差在 $T$ 下的像为对应的 $e_i$；对单位区间上的常向量积分仍为 $e_i$，故对上述各基方向均有 $TS_ne_i=e_i$。

</div>
<div data-mb-solution="ch125-ex03-answer" data-mb-for="ch125-ex03">

对 $i\le n$，用 $z=y_0+\sum_{j\le n,j\ne i}t_je_j$。将 $S_ne_i$ 表示为在 $t\in[0,1]$ 上关于该变量的常值积分，则两次提升差的被积函数为

$$
R(z+e_i+te_{n+1})-R(z+e_i)
-\big(R(z+te_{n+1})-R(z)\big).
$$

由两次 Lipschitz 估计，该向量的范数不超过 $2Lt\|e_{n+1}\|$。其余积分变量区域体积为一，故积分范数不超过 $\int_0^1 2Lt\|e_{n+1}\|\,dt=L\|e_{n+1}\|$，即得所需估计。

对固定 $h=\sum_{i=1}^k a_i e_i$、$n\ge k$，对相邻提升之差求和，有

$$
\|Sh-S_nh\|\le
L\left(\sum_{i=1}^k|a_i|\right)\sum_{j=n+1}^\infty\|e_j\|.
$$

右侧给出了任意给定有限线性组合的尾和误差估计；由于系数绝对值和未必受全空间范数的统一控制，故不能据此推出算子范数收敛。

</div>
<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

记 $\lambda_{\rm lin}=\inf\{\|S\|: S:Y\to X\text{有界线性},\ TS=I\}$，$\lambda_{\rm Lip}$ 为定义在某非空开球上的截面的 Lipschitz 常数下确界。每个有界线性右逆本身为全局 Lipschitz 截面，其限制于开球后的 Lipschitz 常数不超过算子范数，所以 $\lambda_{\rm Lip}\le\lambda_{\rm lin}$。

反之，每个局部 Lipschitz 截面 $R$ 由第125.4节可得线性右逆 $S$，且 $\|S\|\le\operatorname{Lip}(R)$。对所有这种 $R$ 取下确界即 $\lambda_{\rm lin}\le\lambda_{\rm Lip}$。故两数相等。若某一集合为空，规定其下确界为 $+\infty$，由上述构造知另一集合也为空，因此等式在扩充实数意义下仍成立。该论证无须假定某个截面达到任一最优常数。

</div>
<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

若 $Z=\{0\}$ 则取零算子；否则在 $Z$ 内选范数可和的线性无关稠密张成方向 $e_i$（有限维时直接取有限基缩小），对 $E_n=\operatorname{span}(e_1,\ldots,e_n)\subset Z$ 作

$$
A_n(h)=\int_{[0,1]^n}R(y_0+h+\sum_{i\le n}t_ie_i)\,dt,\qquad h\in E_n,\ \|h\|<\delta/2.
$$

将方向选到 $\sum_i\|e_i\|<\delta/2$，与 $\|h\|<\delta/2$ 合起来保证移动量范数总和小于原球半径，截面均可评价，不要求 $y_0$ 在 $Z$ 中。施加 $T$，

$$
TA_n(h)=y_0+h+\frac12\sum_{i\le n}e_i.
$$

对 $h$ 求微分，中心 $y_0$ 和其余常数全部消失，因此 $TS_nh=h$。相邻平均仅在相同仿射位置加新方向 $t_{n+1}e_{n+1}$，第125.3节的可和误差证明不变。有限维时直接取最后一次立方平均的导数；无限维时取极限并从稠密子空间延拓，即可得 $S_Z:Z\to X$，$TS_Z z=z,\|S_Z\|\le L$。

</div>

## 第一百二十六章

<div data-mb-solution="ch126-ex01-answer" data-mb-for="ch126-ex01">

若 $(f_n)$ 在 Lipschitz 范数下为 Cauchy 序列，则 $|f_n(x)-f_m(x)|\le\|f_n-f_m\|_{\rm Lip}d(x,o)$，故其逐点极限 $f$ 存在且 $f(o)=0$。任给 $\epsilon>0$，对 $n,m$ 足够大及任意 $x,y$，有

$$
|(f_n-f_m)(x)-(f_n-f_m)(y)|\le\epsilon\,d(x,y).
$$

令 $m\to\infty$ 得同一估计对 $f_n-f$ 及任意 $x,y$ 成立，因此 $\|f_n-f\|_{\rm Lip}\le\epsilon$，$f$ 的 Lipschitz 范数有限。故空间完备。

由基点取零及 Lipschitz 定义有 $|\delta_x(f)|\le\|f\|_{\rm Lip}d(x,o)$。取 $f(z)=d(z,o)$，其 Lipschitz 常数不超过一且 $f(o)=0$，故 $\delta_x(f)=d(x,o)$，于是 $\|\delta_x\|=d(x,o)$（含 $x=o$）。同样，对任意 Lipschitz 范数不超过一的 $f$，有 $|(\delta_x-\delta_y)(f)|\le d(x,y)$，故相应范数上界成立。取 $f(z)=d(z,x)-d(o,x)$，其 Lipschitz 常数不超过一、基点取零，且 $|f(x)-f(y)|=d(x,y)$，取得下界。故 $\|\delta_x-\delta_y\|=d(x,y)$，即等距嵌入。

</div>
<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

若有限评价和 $u=\sum_i a_i\delta_{x_i}$，拟定义 $v=\sum_i a_i g(x_i)$。对每个 $x^*\in X^*$，由于 $x^*\circ g$ 为在基点取零值的 Lipschitz 函数，有

$$
|x^*(v)|=|u(x^*\circ g)|\le\|u\|\|x^*\|\operatorname{Lip}(g).
$$

对 $\|x^*\|\le1$ 取上确界，得 $\|v\|\le\|u\|\operatorname{Lip}(g)$。若两个评价线性组合表示同一元素 $u$，对其差应用该估计，输出之差为零，所以定义不依赖表示。连续线性延拓所得算子在 $\mathcal F(M)$ 上的范数不超过 $\operatorname{Lip}(g)$。

反之，由 $\delta$ 等距，对任意两点 $x,y$，$\|g(x)-g(y)\|\le\|\widehat g\|\|\delta_x-\delta_y\|=\|\widehat g\|d(x,y)$，取上确界得反向范数不等式。从而范数相等。若存在另一有界线性延拓，则在每个点评价上都相同，因而在稠密的线性张成上相同，由连续性知二者在整个空间相同，证明唯一性。

</div>
<div data-mb-solution="ch126-ex03-answer" data-mb-for="ch126-ex03">

对应的有向区间和为

$$
h=g_2-2g_1+g_{-1}
=-\mathbf1_{(-1,0]}-\mathbf1_{(0,1]}+\mathbf1_{(1,2]}.
$$

三个区间两两不交且长度均为1，所以 $\|u\|=\|h\|_1=3$。取 $f(t)=\int_0^t\operatorname{sgn}(h(x))dx$，此函数在零点取零值，且为 $1$-Lipschitz 函数。其在三个相关点的值为 $f(-1)=1,\ f(1)=-1,\ f(2)=0$。故

$$
u(f)=f(2)-2f(1)+f(-1)=0+2+1=3 .
$$

因此该函数达到范数上界。负向有向区间的符号决定对 $-1$ 的正确评价。

</div>
<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

当 $Y=\{0\}$，零映射即满足所需范数界。以下设 $Y\ne\{0\}$。若全局截面 $R$ 不以零为零，则 $TR(0)=0$，所以可用 $\widetilde R(y)=R(y)-R(0)$ 替换它而不改变提升等式及 Lipschitz 常数。由泛性质，存在 $\widehat R:\mathcal F(Y)\to X$，满足 $\widehat R(\delta_y)=\widetilde R(y)$、$\|\widehat R\|\le L$。对每个 $y$，$T\widehat R(\delta_y)=y=\beta_Y(\delta_y)$，因此按线性、稠密性和连续性，在整个自由空间上 $T\widehat R=\beta_Y$。

因为 $Y$ 可分，本章由立方平均方法得到等距线性提升 $J:Y\to\mathcal F(Y)$，$\beta_YJ=I_Y$。令 $S=\widehat R J$，则 $TS=T\widehat R J=\beta_YJ=I_Y$，且 $\|S\|\le \|\widehat R\|\|J\|\le L$。该构造未增大截面的 Lipschitz 常数。

</div>
<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

取度量空间 $M$ 的可数稠密集 $D$。由于 $\delta$ 等距，任意 $x\in M$ 可由 $D$ 中点逼近，$\delta_x$ 也可在自由空间范数下由 $\delta(D)$ 中元素逼近。于是任意有限点评价线性组合可由 $\delta(D)$ 中向量的有限实线性组合逼近。再利用每个固定有限组合的系数可由有理数逐项逼近（范数误差至多 $\sum_i|a_i-q_i|\|\delta_{d_i}\|$），知 $\delta(D)$ 的有限有理线性组合构成可数稠密集。因此 $\mathcal F(M)$ 可分。

对偶空间未必可分。取 $M=\mathbb R$，其自由空间等距同构于 $L^1(\mathbb R)$，对偶为 $L^\infty(\mathbb R)$，该空间非可分。也可直接证明 Lipschitz 函数空间的非可分性：对任意 $A\subset\mathbb N$ 取

$$
f_A(t)=\int_0^t \mathbf1_{\bigcup_{n\in A}(n,n+1]}(x)dx .
$$

每个 $f_A$ 在零点取零值且 Lipschitz 常数至多一。若 $A\ne A'$，在某个单位区间内 $f_A-f_{A'}$ 的斜率恰为1或 $-1$，故两者 Lipschitz 范数距离至少一。由此得到不可数的两两距离至少一的函数集合，故该空间不可分。因此可分 Banach 空间的对偶未必可分。

</div>

## 第一百二十七章

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

若某零质量系数组合的系数不全为零，则合并相同位置的系数后必有某个非基点 $x$ 的系数非零（否则基点非零将与总质量为零矛盾）。在有限支撑集与基点的并上令 $f(x)=1$、其余点取零值，有限个不同点之间的最小正距离为正，所以该赋值是某个有限 $L$-Lipschitz 函数。对任意子集合 $A$ 包含基点，定义

$$
\widetilde f(y)=\inf_{a\in A}\big(f(a)+Ld(y,a)\big).
$$

由 $f(o)=0$，$f(a)\ge-Ld(a,o)$，由三角不等式得下界 $f(a)+Ld(y,a)\ge-Ld(y,o)$；取 $a=o$ 给出上界 $Ld(y,o)$，故取下确界仍是有限值。由 $d(y,a)\le d(z,a)+d(y,z)$，取下确界得 $\widetilde f(y)\le\widetilde f(z)+Ld(y,z)$，交换两点即得 Lipschitz 估计。若 $y\in A$，原函数的 Lipschitz 条件保证每项至少 $f(y)$，选择 $a=y$ 给等号。因而上述公式给出保 Lipschitz 常数的延拓。对先前的有限系数组合，该测试函数的评价值为 $x$ 的非零系数，证明点评价分子不为零。

</div>

<div data-mb-solution="ch127-ex02-answer" data-mb-for="ch127-ex02">

任意有限分子可由相对于基点的差分给出有限代价的表示，故运输型下确界有限。对任意Lipschitz 范数不超过一的函数，

$$
\left|\sum_i t_i(f(u_i)-f(v_i))\right|
\le\sum_i|t_i|d(u_i,v_i).
$$

对测试函数取上确界、运输代价取下确界，得 $\|\gamma\|_{\mathcal F}\le\|\gamma\|_{\rm AE}$。因此正定性由自由范数的正定性得到；绝对齐次性由缩放分解及反向缩放得到，三角不等式由合并两个任意精度的近最优分解并取极限得到。

固定非零分子 $\gamma$，在其一维线性张成上定义 $\Phi(t\gamma)=t\|\gamma\|_{\rm AE}$，关于运输范数的范数为1。由实 Hahn–Banach 定理将其保范数延拓到全部有限分子空间。置 $f(x)=\Phi(\delta_x)$，则 $f(o)=0$ 且

$$
|f(x)-f(y)|\le\|\delta_x-\delta_y\|_{\rm AE}\le d(x,y),
$$

最后一个不等式由单项运输表示得到。故 $f$ 属于 Lipschitz 闭单位球，并有 $\gamma(f)=\Phi(\gamma)=\|\gamma\|_{\rm AE}$。由此得范数的反向不等式，并取得对偶范数的上确界。

</div>

<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

设流量边 $u\to v$ 对应系数 $t\ge0$ 的分子 $t(\delta_u-\delta_v)$，各顶点的净流出量等于分子系数。添加从超源到所有正质量点的边及从各负质量点到超汇的边，流量分别为正质量及负质量的绝对值，使每个普通顶点流入等于流出。若图内有正流回路，则对回路每条边同时减去其中最小流量。每个普通点的流入流出同时减少相同值，平衡保持，至少一条正流边被删去；成本由边长度非负知不增加。有限消环后图无正流有向回路。

沿超源任意一条正流量边出发，进入普通点后因为流守恒可继续沿正流量出边延伸路径；没有回路且图有限，故路径必到达超汇。将路径上各边流量均减去最小流量 $\eta>0$ 后至少一条正流边消失，重复直到超源出流量为零。若此时仍有正流普通边，则有限无环正流图内存在没有正流入量但具有正流出量的顶点，违反平衡，所以流量完全耗尽。每条已记录的路径以原正质量点开始、负质量点结束，以相同流量 $\eta$ 的直接运输替换，三角不等式保证其成本不超过路径成本。路径分解消耗全部超源、超汇边，故行和列和恰为规定质量。每一步删除一条有限集合中的正流边，故有限终止。

</div>

<div data-mb-solution="ch127-ex04-answer" data-mb-for="ch127-ex04">

正质量为点1处的2与点4处的1；负质量绝对值为点0处的1与点3处的2。取运输计划：点1向点0运1，向点3运1，点4向点3运1。距离成本为 $1+2+1=4$，满足规定的边际条件。

取测试函数 $f(0)=0,f(1)=1,f(3)=-1,f(4)=0$。相邻点值的差绝对值分别为1、2、1，恰等于相邻点的距离；沿实轴相邻点依次应用三角不等式可知所有点对均满足单位 Lipschitz 条件。因此

$$
\gamma(f)=2f(1)+f(4)-f(0)-2f(3)=4.
$$

由运输计划给出的上界与测试函数给出的下界相等，故最小运输代价及自由范数均为4。

</div>

<div data-mb-solution="ch127-ex05-answer" data-mb-for="ch127-ex05">

设 $A\subset M$ 含基点，任意单位 Lipschitz 函数定义于 $M$ 后限制至 $A$ 不增范数，反之，由习题1的公式得到保持范数的延拓。因此任意由 $A$ 点评价组成的有限分子的自由范数在 $A,M$ 中相同。有限分子上的自然映射线性等距，延拓到完备自由空间后仍为等距嵌入。

本题的 $\delta_0,\delta_2,\delta_5$ 在概率测度表达式中为 Dirac 质量；在自由空间中则取相应点评价泛函。抵消点2处共同质量后，有限净分子为 $(\delta_0-\delta_5)/2$。净正质量点0、净负质量点5之间只有一个可行直接运输计划，流量为 $1/2$，距离为5，故 $W_1(\mu,\nu)=5/2$。自由空间由等距嵌入性质满足 $\|\delta_0-\delta_5\|=5$，故 $\|\mu-\nu\|_{\mathcal F}=5/2$。原耦合由净计划加上点2处 $1/2$ 质量的零距离自耦合给出。

</div>

## 第一百二十八章

<div data-mb-solution="ch128-ex01-answer" data-mb-for="ch128-ex01">

令 $s_e$ 为删除边 $e$ 后远离根的分支的系数之和。对非根顶点 $x$，入边相应的 $s_e$ 计入该点及其全部后代，各出边的 $s_e$ 分别覆盖后代的互不相交分支，故两类系数贡献之差正是 $c_x$。根处系数由总质量为零得到，所以 $\gamma=\sum_es_e(\delta_{q_e}-\delta_{p_e})$，分子范数给上界 $\sum_e\ell_e|s_e|$。

取 $f(o)=0$，每条边增量 $\operatorname{sgn}(s_e)\ell_e$。由于根路径唯一，此定义无歧义，并且任意两个点之间函数值之差的绝对值由沿唯一路径的边增量求和得到，因而不超过相应路径长度，故 $f$ 为1-Lipschitz。代入分解可得 $\gamma(f)=\sum_e\ell_e|s_e|$，得反向不等式。线性变换 $\gamma\mapsto(\ell_es_e)_e$ 由此等距。对每条边的分子 $\delta_{q_e}-\delta_{p_e}$，只有删除自身边才分离这两个相邻顶点，其自身切割系数1，其余皆0，故变换像为对应坐标向量的 $\ell_e$ 倍。每条 $\ell_e>0$，因此所有坐标向量都能获得，满射成立。

</div>

<div data-mb-solution="ch128-ex02-answer" data-mb-for="ch128-ex02">

沿从根出发的边的定向，$o-a$ 的远离根的切割分支质量为 $2-1=1$，$a-b$ 的远离根的切割分支质量为2，$a-c$ 的为 $-1$。因此由切割公式得范数

$$
2|1|+1|2|+3|-1|=7.
$$

直接运输计划的唯一正质量点为 $b$，从 $b$ 向 $c$ 运输1单位质量、向 $o$ 运输1单位质量。其距离成本是 $d(b,c)+d(b,o)=(1+3)+(1+2)=7$，等于范数。取 $f(o)=0$，则由各边切割质量的符号，$f(a)=2,f(b)=3,f(c)=2-3=-1$。每条边的绝对差不超过边长，故为1-Lipschitz，并有

$$
2f(b)-f(c)-f(o)=6+1-0=7.
$$

因此测试函数取得对偶范数。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

对任意 $v\in[o,x)$，取稠密序列中的 $x_n$ 使 $d(x,x_n)<d(v,x)$。两根弧的公共初始弧终点 $c$ 由实树路径公式满足 $d(x,c)\le d(x,x_n)$，故 $c$ 位于由 $v$ 至 $x$ 的子弧上，且不同于前者，故 $v\in[o,c]\subset[o,x_n]$。因而除可能的终点 $x$ 外，根弧都包含于 $T_\infty$。

添加弧 $A_n=(b_n,x_n]$ 两两不交，且其与任何根弧的交集在该添加弧参数下为一个区间（可能为空）。在根弧自身的等距参数下，非退化公共子弧的两种长度参数化只差平移或反向，Lebesgue 长度相同，对 Borel 子集也保持长度。以这些交集分割根弧，除了根和可能的终点外覆盖全弧，而单点长度为零。由可数可加性得

$$
\lambda(E\cap[o,x]\cap T_\infty)
=\text{弧长测度}(E\cap[o,x])
$$

适用于任意根弧的 Borel 子集。特别地，有 $\lambda([o,x]\cap T_\infty)=d(o,x)$，且两根弧的非公共部分的测度等于相应弧长。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

映射 $x\mapsto h_x=\mathbf1_{[o,x]\cap T_\infty}$ 保持基点和距离，由126章泛性质给有界线性算子 $H$，范数不超过一。对任意有限分子 $\gamma=\sum_i c_i\delta_{y_i}$，取各根弧之并形成有限实树，并以根、所有 $y_i$（即使在某长根弧的内部）、所有末端及分叉点为有限顶点集合。加上基点系数而保持零总质量。由127.4节子空间等距性，分子在有限顶点度量和原空间中的自由范数相同，由习题128.1等于各边长度乘对应切割质量的绝对值。另一方面 $H\gamma=\sum_i c_i h_{y_i}$ 在每条不含其他支撑点或分叉点的边内部，取值为其远根一侧全部支撑点的系数和，且在有限子树之外为零；各边仅在零测度的端点相交，各边测度等于普通弧长。因此 $H\gamma$ 的 $L^1$ 范数与分子自由范数相同。由有限分子空间稠密性，$H$ 在整个自由空间中等距，因而值域闭。

任意添加弧 $A_n$ 内的有向子区间 $(v,w]$，其中 $w$ 比 $v$ 更远离根，指标函数在 $L^1$ 中等于 $h_w-h_v$，属于 $H$ 的像。每条弧上的区间阶梯函数稠密；各添加弧两两不交且至多可数，所以先将函数限制于有限多条弧（$L^1$ 绝对积分尾趋零），再分别以阶梯函数逼近，可得到全 $L^1$ 的稠密子空间。该稠密子空间包含于闭值域，故 H 满射。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

以 $c$ 为基点的分子 $s\delta_a+t\delta_b$ 在整棵树以原根为基点的自由空间中表示为

$$
\gamma=s\delta_a+t\delta_b-(s+t)\delta_c.
$$

这是自然等距嵌入：$c$ 为新基点时，$a,b$ 对应旧自由空间的差分 $\delta_a-\delta_c,\delta_b-\delta_c$；把定义在叶子集上、新基点取零的测试函数作 McShane 延拓再减去旧根处的值，因分子总质量为零，不改变评价值，故由限制与延拓得范数一致。三条切割边的长度均为1，其远根质量为 $s,t,-s-t$，故范数为 $|s|+|t|+|s+t|$。在整树长度空间中，该子空间对应三个分支上的常数函数 $s,t,-s-t$；前两常数任意，第三由总质量零确定，故维数为2。整树自由空间为三个 $L^1(0,1)$ 的 $\ell^1$ 直和，例如仅在某分支上取一个非恒定区间指标函数就不属于该像。因此嵌入非满射。

</div>

## 第一百二十九章

<div data-mb-solution="ch129-ex01-answer" data-mb-for="ch129-ex01">

有限集合是紧集，因此紧集定义推出有限集合性质。反之，若 $K$ 紧，任选一个有限 $\delta$-网 $F\subset K$，应用有限集合性质得 $\|S\|\le\Lambda$，使网点处的误差不超过 $\eta/2$。对任意 $x\in K$，选取 $y\in F$ 距离不超过 $\delta$，则

$$
\|Sx-x\|\le\|S(x-y)\|+\|Sy-y\|+\|y-x\|
\le(\Lambda+1)\delta+\eta/2.
$$

选择 $\delta$ 充分小即得误差一致不超过 $\eta$。同理，若算子序列或网各项范数不超过 $\Lambda$ 且在稠密集合逐点趋于恒等，则任意 $x$ 先选定稠密集中的近邻 $y$，误差上界为 $(\Lambda+1)\|x-y\|$ 加上 $y$ 的误差。依次控制近邻距离及该点误差，即得逐点收敛；对紧集取有限近邻网并利用有限个网点可同时满足收敛条件，得到紧集一致收敛。统一范数界正用于将近邻误差控制为统一常数乘距，否则该论证不能成立。

</div>

<div data-mb-solution="ch129-ex02-answer" data-mb-for="ch129-ex02">

假设对每个有限点集 $A\subset M$ 和任意给定误差，存在定义在整个 $M$ 上的保基点 Lipschitz 映射 $u:M\to\mathcal F(M)$，其 Lipschitz 常数不超过 $\Lambda$，且其值域张成有限维子空间，在 $A$ 上逼近相应点评价。由第126章得有界线性算子 $\widehat u$，$\|\widehat u\|\le\Lambda$，且有限点评价组合的像属于指定的有限维张成；由于它是闭子空间且有限分子稠密，线性化的全空间值域仍包含于其中，故有限秩。对有限多个分子 $\gamma_l=\sum_it_{li}\delta_{x_{li}}$，取所有所涉点的有限并作为 $A$。若在 $A$ 上的误差不超过 $\kappa$，则

$$
\|\widehat u\gamma_l-\gamma_l\|\le\kappa\sum_i|t_{li}|.
$$

给定任意有限向量集 $F\subset\mathcal F(M)$ 及 $\eta>0$，为每个 $\xi\in F$ 选分子 $\gamma_\xi$ 使 $\|\xi-\gamma_\xi\|<\eta/[2(\Lambda+1)]$。对这些分子取充分小的 $\kappa>0$，得到同一个有限秩算子 $\widehat u$ 使各分子误差至多 $\eta/2$。由统一范数界，$\|\widehat u\xi-\xi\|\le(\Lambda+1)\|\xi-\gamma_\xi\|+\|\widehat u\gamma_\xi-\gamma_\xi\|<\eta$，得 $\Lambda$-BAP。反向由 $\Lambda$-BAP 对 $\{\delta_x:x\in A\}$ 取有限秩 $S$，令 $u(x)=S\delta_x$，则 $u(o)=0$、$\operatorname{Lip}(u)\le\|S\|$，值域包含于有限维 $S(\mathcal F(M))$ 且满足指定误差界。

线性化是在点评价泛函的线性组合上定义，因此所需条件为该值域线性张成有限维，无须仅具有有限个取值。若连续映射在连通的 $M$ 上只有有限值，则必为常值映射，因为连通集的连续像连通，而有限度量空间的连通子集只能是单点。故一般不能以任意精度逼近多个不同的点评价泛函。

</div>

<div data-mb-solution="ch129-ex03-answer" data-mb-for="ch129-ex03">

由紧性可取有限个半径小于 $\epsilon/2$ 的球覆盖 $M$，每球中两点距离小于 $\epsilon$，所以每个 $\epsilon$-分离点集的基数不超过这些球的数目。依次添加与已选各点距离不小于 $\epsilon$ 的点，该过程经有限步必终止，得到极大分离网。若某点与全部网点的距离都不小于 $\epsilon$ 且未包含于网内，就可以再加入，矛盾，故覆盖性质成立。

从半径 $3\epsilon$ 的闭球开始，连续应用三次倍增条件，得至多 $D^3$ 个半径 $3\epsilon/8$ 的闭球。每个小球直径至多 $3\epsilon/4<\epsilon$，故每个小球至多包含一个 $\epsilon$-分离网点。因此原大球内最多有 $D^3$ 个网点，此界与网的全局规模无关。

</div>

<div data-mb-solution="ch129-ex04-answer" data-mb-for="ch129-ex04">

若 $d(x,y)<\epsilon$，令 $J$ 为在 $x$ 或 $y$ 处帽形权重非零的索引集合，则所有网点落在 $B(x,3\epsilon)$ 内，故 $|J|\le D^3=M_0$。每个帽形权重是1-Lipschitz，故

$$
\sum_i|w_i(x)-w_i(y)|\le M_0d(x,y),\qquad
|W(x)-W(y)|\le M_0d(x,y).
$$

将 $\alpha_i(x)-\alpha_i(y)$ 分解为 $(w_i(x)-w_i(y))/W(x)+w_i(y)(1/W(x)-1/W(y))$，对绝对值求和，并利用 $\sum_iw_i(y)=W(y)$，得到 $\sum_i|\alpha_i(x)-\alpha_i(y)|\le2M_0d(x,y)/\epsilon$。

两点的 $\alpha$ 权重和相同，故其差的系数之和为零；用 $\delta_{x_i}-\delta_x$ 代替 $\delta_{x_i}$ 不改变组合，且由等距性各相关向量范数受局部距离 $3\epsilon$ 的控制，无须估计到基点的距离。因此

$$
\|u_0(x)-u_0(y)\|\le 3\epsilon\cdot 2M_0 d(x,y)/\epsilon=6M_0d(x,y).
$$

当 $d(x,y)\ge\epsilon$ 时，一致近似 $\|u_0(x)-\delta_x\|\le2\epsilon$ 给出 $d(x,y)+4\epsilon\le5d(x,y)$，故 Lipschitz 常数不超过 $\max(5,6D^3)$。减去 $u_0(o)$ 保持 Lipschitz 常数，且对 $\delta_x$ 的误差至多 $4\epsilon$。故可应用自由空间逼近判据。

</div>

<div data-mb-solution="ch129-ex05-answer" data-mb-for="ch129-ex05">

由泛性质，保基点 Lipschitz 映射 $r$ 的线性化为 $\widehat r:\mathcal F(M)\to\mathcal F(A)$，其范数不超过 $L$。由 McShane 延拓定理得子度量空间自由空间的等距嵌入 $J:\mathcal F(A)\to\mathcal F(M)$。对每个 $a\in A$，$\widehat rJ\delta_a=\delta_{r(a)}=\delta_a$，由稠密性知 $\widehat rJ=I$，故 $J\widehat r$ 为到该像空间的有界投影。

若 $A$ 为单点，则自由空间为零，直接有 MAP；以下 $A$ 含两个不同点，回缩恒等于 $A$ 推出 $L\ge1$。若原空间有 $\Lambda$-BAP，给定 $\mathcal F(A)$ 的有限集合 $F$，可取范数不超过 $\Lambda$ 的有限秩近似 $S$ 在 $JF$ 上任意精度逼近恒等。组合 $T=\widehat r S J$ 的范数不超过 $\Lambda L$，有限秩且在 $F$ 上误差不超过原误差乘 $L$。由有限集判据得 $\Lambda L$-BAP。当 $L=1,\Lambda=1$ 时，该空间具有 MAP。

</div>

## 第一百三十章

<div data-mb-solution="ch130-ex01-answer" data-mb-for="ch130-ex01">

对于$\chi(r)$ 在 $r>0$ 时满足 $\chi(r)=\max(0,\min(1,1-\epsilon\log(r/R)))$，相对于对数变量的截断操作是 $1$-Lipschitz。因此对 $0<r\le s$，$\chi(r)\ge\chi(s)$ 且 $\chi(r)-\chi(s)\le\epsilon\log(s/r)$。当 $r=\|x\|\le s=\|y\|$ 且 $r>0$，由自由空间等距嵌入性质，

$$
\begin{aligned}
\|\chi(r)\delta_x-\chi(s)\delta_y\|
&\le\chi(s)\|\delta_x-\delta_y\|+
|\chi(r)-\chi(s)|\|\delta_x\|\\
&\le\|x-y\|+\epsilon r\log(s/r)\\
&\le\|x-y\|+\epsilon(s-r)
\le(1+\epsilon)\|x-y\|.
\end{aligned}
$$

若 $r=0$，则 $x=0$，$\delta_x=0$，所求差的范数不超过 $\|\delta_y\|=\|x-y\|$。若 $s<r$ 交换两点即得同一估计。由于 $\chi=0$ 当半径至少 $Re^{1/\epsilon}$，映射的支撑包含于有限维空间的紧闭球中，并在半径 $R$ 球内等于 $\delta_x$。

</div>

<div data-mb-solution="ch130-ex02-answer" data-mb-for="ch130-ex02">

在正维有限维空间 $E$ 上，选非负光滑紧支撑核 $\rho$，积分为1，支撑于半径 $\delta>0$ 的闭球。若 $h:E\to\mathcal F(E)$ 为有界 Lipschitz 映射，则对每个 $x$，$h(x-u)\rho(u)$ 连续紧支撑，Bochner 积分存在。由积分范数不等式，

$$
\|H(x)-h(x)\|\le \int\|h(x-u)-h(x)\|\rho(u)du
\le \operatorname{Lip}(h)\delta,
$$

且对 $x,y$，在同一积分变量 $u$ 下比较两点处的卷积值，得到 $\|H(x)-H(y)\|\le\operatorname{Lip}(h)\|x-y\|$。因此卷积平滑不增加 Lipschitz 常数。

因 $h$ 连续紧支撑，其值域为紧集。取该紧集的有限 $\eta$-网，使用最小可行网点指标的 Borel 分区选取 $h_\eta$，在原紧支撑之外取零，故 $\|h_\eta-h\|_\infty\le\eta$，且 $h_\eta$ 为强可测的有界有限值紧支撑函数。定义 $H_\eta=h_\eta*\rho$，其 Bochner 积分仍在有限维闭子空间 $\operatorname{span}h_\eta(E)$ 中。令 $b=h_\eta-h$，则该差映射的增量可估计为

$$
\left\|\int b(v)[\rho(x-v)-\rho(y-v)]dv\right\|
\le\eta\int|\rho(x-v)-\rho(y-v)|dv.
$$

用 $\rho(x-v)-\rho(y-v)=\int_0^1D\rho(y-v+t(x-y))(x-y)dt$，由 Tonelli 定理交换非负积分并平移变量，得到上界 $\eta\|x-y\|\int\|D\rho(w)\|_{E^*}dw=\eta C_\rho\|x-y\|$。固定卷积核后，选择充分小的 $\eta$ 即可同时控制 Lipschitz 增量误差与值误差。

</div>

<div data-mb-solution="ch130-ex03-answer" data-mb-for="ch130-ex03">

若 $E$ 为零空间，则 $\mathcal F(E)=\{0\}$，MAP 直接成立。否则取任意待逼近有限点集 $F$ 与目标误差 $\tau>0$，选 $R>0$ 使 $F$ 包含在对应闭球内。按前两题构造 $h$ 和 $H_\eta$，满足 $\operatorname{Lip}(H_\eta)\le1+\epsilon+\eta C_\rho$、$\|H_\eta-h\|_\infty\le(1+\epsilon)\delta+\eta$。先选 $\epsilon>0$ 使 $2\epsilon R<\tau/3$，次选 $\delta>0$ 使 $2(1+\epsilon)\delta<\tau/3$，固定核 $\rho$ 后再选 $\eta>0$ 使 $\eta C_\rho\le\epsilon$ 且 $2\eta<\tau/3$。中心化并缩放为

$$
u(x)=(H_\eta(x)-H_\eta(0))/(1+2\epsilon).
$$

该映射保持基点，且 Lipschitz 常数不超过1。对 $x\in F$，$h(x)=\delta_x$，$\|\delta_x\|\le R$，而 $h(0)=0$，所以

$$
\|u(x)-\delta_x\|
\le 2(1+\epsilon)\delta+2\eta+2\epsilon R.
$$

依次选择 $\epsilon,\delta,\eta$ 充分小可达到任意给定逼近精度；有限值近似经平滑后其像仍张成有限维，中心化和标量缩放保持此性质。由第129章度量判据，$u$ 的线性化有限秩且范数不超1，由有限集合刻画可得紧集上的一致恒等逼近。因此 $\mathcal F(E)$ 有 MAP。

</div>

<div data-mb-solution="ch130-ex04-answer" data-mb-for="ch130-ex04">

给定有限点集 $F\subset X$，选取 $\|T\|\le\Lambda$ 的有限秩算子使 $\|Tx-x\|\le\eta$ 在 $F$ 上成立。设 $E=T(X)$，由线性化泛性质得 $\widehat T:\mathcal F(X)\to\mathcal F(E)$，$\|\widehat T\|\le\Lambda$。由前题知 $\mathcal F(E)$ 有 MAP，故存在范数不超过1的有限秩算子 $S_E$，使 $\|S_E\delta_{Tx}-\delta_{Tx}\|\le\eta$ 对 $x\in F$。取自然等距嵌入 $J:\mathcal F(E)\to\mathcal F(X)$，组合 $S=JS_E\widehat T$ 为有限秩且 $\|S\|\le\Lambda$。对 $x\in F$，

$$
\|S\delta_x-\delta_x\|
\le\|S_E\delta_{Tx}-\delta_{Tx}\|+\|\delta_{Tx}-\delta_x\|
\le2\eta.
$$

故自由空间具有 $\Lambda$-BAP。这个证明对每个有限点评价集合分别成立，不需要 $X$ 可分。若仅使用 $\widehat T$ 而无 $S_E$，所得线性化未必为有限秩；例如 $T=I$ 为一维实线上的有限秩算子，但自由空间线性化是 $\mathcal F(\mathbb R)\simeq L^1(\mathbb R)$ 的恒等算子，它是无限秩算子。

</div>

<div data-mb-solution="ch130-ex05-answer" data-mb-for="ch130-ex05">

设可分实 Banach 空间 $X$ 的自由空间具有 $\Lambda$-BAP。若 $X=\{0\}$，结论平凡。以下 $X\ne\{0\}$。由第126章得到 $\beta_X:\mathcal F(X)\to X$ 和 $J_X:X\to\mathcal F(X)$，均范数一，且 $\beta_XJ_X=I_X$。给定有限集合 $F\subset X$，选择自由空间的有限秩算子 $S$，范数不超过 $\Lambda$，使 $\|SJ_Xx-J_Xx\|\le\eta$ 对 $x\in F$ 成立。则 $T=\beta_X S J_X$ 为 $X$ 上有限秩算子，范数不超过 $\Lambda$，且

$$
\|Tx-x\|=\|\beta_X(SJ_Xx-J_Xx)\|\le\eta.
$$

故 $X$ 具有 $\Lambda$-BAP。结合前题得等价性，取 $\Lambda=1$ 即得 MAP 的等价性。可分性用于第126章的等距线性重心截面 $J_X$ 的存在（其构造依赖可分 Lipschitz 提升线性化）。若不另证非可分空间也存在相应截面，就不能仅由上述复合构造推出非可分情形的反向结论。

</div>

## 第一百三十一章

<div data-mb-solution="ch131-ex01-answer" data-mb-for="ch131-ex01">

K 泛函的绝对齐次性由分解同时缩放得到；次可加由分别选取近最优分解并相加、令误差趋零得到。若 $K(t,x)=0$，存在分解序列 $x_0+x_1=x$，两端范数均趋零，由向共同 Hausdorff 空间的连续嵌入推出 $x=0$。固定分解的代价 $\|x_0\|+t\|x_1\|$ 为非减的仿射函数，其下确界仍非减；且对 $0<a<1$，每个仿射函数在 $(1-a)t+as$ 的值至少为 $(1-a)K(t,x)+aK(s,x)$，再取下确界说明凹性。若端点算子范数分别不超过 $M_i>0$，则对于任意分解 $K(t,Tx)\le M_0(\|x_0\|+(tM_1/M_0)\|x_1\|)$，故 $K(t,Tx)\le M_0K(tM_1/M_0,x)$。换元 $s=tM_1/M_0$ 后 $dt/t=ds/s$、$t^{-\theta}=(M_1/M_0)^\theta s^{-\theta}$，得到插值常数 $M_0^{1-\theta}M_1^\theta$；上确界情形同理。

</div>
<div data-mb-solution="ch131-ex02-answer" data-mb-for="ch131-ex02">

$d_f(a)$ 非增且右连续，因为当 $a_n\downarrow a$ 时 $1_{\{|f|>a_n\}}\uparrow1_{\{|f|>a\}}$。若 $s\ge d_f(a)$，定义中的阈值 $a$ 满足条件，故 $f^*(s)\le a$；若 $s<d_f(a)$，右连续性保证存在 $\epsilon>0$ 使 $d_f(a+\epsilon)>s$，区间 $[0,a+\epsilon]$ 中各阈值均不满足条件，故 $f^*(s)>a$。所以 $\{s:f^*(s)>a\}=(0,d_f(a))$（允许无穷长度）。对 $u\ge0$，$u^p=\int_0^\infty p a^{p-1}1_{\{u>a\}}da$，对原函数与重排分别积分并用 Tonelli 得二者的相同 $p$ 次积分 $p\int_0^\infty a^{p-1}d_f(a)da$，不要求积分事先有限。

</div>
<div data-mb-solution="ch131-ex03-answer" data-mb-for="ch131-ex03">

若 $f=g+h$，$g\in L^1,h\in L^\infty$，令 $a=\|h\|_\infty$，则 $(|f|-a)_+\le|g|$ 几乎处处，故分解代价至少为 $J_t(a)=ta+\int_a^\infty d_f(u)du$。反之，若 $J_t(a)<\infty$，取 $h=\operatorname{sgn}(f)\min(|f|,a)$（非零点符号为 $f/|f|$，零点取零）、$g=f-h$，得 $\|h\|_\infty\le a$、$\|g\|_1=\int_a^\infty d_f(u)du$。故 $K=\inf_{a\ge0}J_t(a)$ 且有有限候选值。任意 $a$ 都满足 $J_t(a)\ge\int_0^\infty\min(t,d_f(u))du$。由固定的原分解，大阈值处 $d_f(u)\le\|g\|_1/(u-\|h\|_\infty)$，趋零，故 $a=f^*(t)$ 有限。对 $u<a$ 有 $d_f(u)>t$；对 $u>a$，可行阈值集合有小于 $u$ 的元素，故 $d_f(u)\le t$，于是此次 $J_t(a)$ 精确等于下界，并由已有有限候选值知它有限。Tonelli 与重排等分布性质给最小值 $\int_0^t f^*(s)ds$。阈值截断作用于函数模值，不需要切分原子。

</div>
<div data-mb-solution="ch131-ex04-answer" data-mb-for="ch131-ex04">

令 $\theta=1-1/p$，则 $t^{-\theta}K(t,f)=t^{1/p}f^{**}(t)$。由于 $f^*$ 非增，$f^*\le f^{**}$ 给出下界。又
$$
t^{1/p}f^{**}(t)=\int_0^1 v^{-1/p}(tv)^{1/p}f^*(tv)\,dv.
$$
关于 $dt/t$ 取 $L^q$ 范数，由 Minkowski 不等式、换元 $s=tv$ 和 $\int_0^1v^{-1/p}dv=p/(p-1)$ 得上界 $(p/(p-1))L_{p,q}$。若 $q=\infty$，直接对各 $t$ 估计积分内的上确界。若 $L_{p,q}$ 有限，对任意 $s>0$，用 $t\in[s/2,s]$ 上 $f^*(t)\ge f^*(s)$ 可得 $L_{p,q}^q\ge (\log2)(s/2)^{q/p}(f^*(s))^q$，$q=\infty$ 直接由定义。因此 $f^*(s)\le C s^{-1/p}$，$\int_0^1f^*$ 有限。取 $a=f^*(1)$，分布性质表明 $\int_a^\infty d_f(u)du\le\int_0^1 f^*(s)ds<\infty$，据阈值截断构造得 $f\in L^1+L^\infty$。

</div>
<div data-mb-solution="ch131-ex05-answer" data-mb-for="ch131-ex05">

由 $\mu(E)=m\in(0,\infty)$，$f=A1_E$ 的递减重排为 $f^*=|A|1_{(0,m)}$（忽略端点），故 $K(t,f)=|A|\min(t,m)$。当 $A=0$ 时各范数为零。对 $1\le q<\infty$ 及 $0<\theta<1$，
$$
\|f\|_{\theta,q;K}^q=|A|^q\int_0^m t^{q(1-\theta)-1}dt+|A|^qm^q\int_m^\infty t^{-q\theta-1}dt
=|A|^qm^{q(1-\theta)}\left(\frac1{q(1-\theta)}+\frac1{q\theta}\right).
$$
因此有限 $q$ 时 $\|f\|_{\theta,q;K}=|A|m^{1-\theta}(1/[q(1-\theta)]+1/(q\theta))^{1/q}$。当 $q=\infty$，$t^{-\theta}K(t,f)$ 在 $t\le m$ 时为 $|A|t^{1-\theta}$，在 $t\ge m$ 时为 $|A|mt^{-\theta}$，所求上确界为 $|A|m^{1-\theta}$。对 $1<p<\infty$，在 $(0,1)$ 上令 $f(x)=x^{-1/p}$，则其重排为 $f^*(t)=t^{-1/p}$ 当 $0<t<1$，而 $t\ge1$ 时为零。故 $\sup_{t>0}t^{1/p}f^*(t)=1$，但 $\int_0^1|f(x)|^pdx=\int_0^1dx/x=+\infty$，即此函数属于弱 $L^p$ 而不属于强 $L^p$。

</div>

## 第一百三十二章

<div data-mb-solution="ch132-ex01-answer" data-mb-for="ch132-ex01">

令 $a,u>0$，模值较大的部分 $f^u$ 的 $p_0$ 次积分至多 $(au)^{p_0-p}\int|f|^p$，因为 $p_0-p<0$；模值较小的部分 $f_u$ 的 $p_1$ 次积分至多 $(au)^{p_1-p}\int|f|^p$，因为 $p_1-p>0$。故两部分分别属于所给端点空间。由次线性，若 $|Tf|>2u$，则至少有 $|Tf^u|>u$ 或 $|Tf_u|>u$（除零测例外）；应用两端弱型估计及测度的次可加性，得到
$$
d_{Tf}(2u)\le M_0^{p_0}u^{-p_0}\int_{|f|>au}|f|^{p_0}+M_1^{p_1}u^{-p_1}\int_{|f|\le au}|f|^{p_1}.
$$

</div>
<div data-mb-solution="ch132-ex02-answer" data-mb-for="ch132-ex02">

将上一题的不等式乘以 $p2^p u^{p-1}$ 并在正半轴积分，左侧等于 $\|Tf\|_p^p$。右侧被积函数非负，由 Tonelli 定理可交换积分。对 $b=|f(x)|>0$，模值较大部分内积分为 $\int_0^{b/a}u^{p-p_0-1}du=(b/a)^{p-p_0}/(p-p_0)$，模值较小部分为 $\int_{b/a}^\infty u^{p-p_1-1}du=(b/a)^{p-p_1}/(p_1-p)$；原始被积项在 $b=0$ 时为零。乘相应 $b^{p_i}$ 后均得到 $b^p$，所以
$$
\|Tf\|_p^p\le p2^p\left[\frac{M_0^{p_0}a^{p_0-p}}{p-p_0}+\frac{M_1^{p_1}a^{p_1-p}}{p_1-p}\right]\|f\|_p^p.
$$
取 $a^{p_1-p_0}=M_0^{p_0}/M_1^{p_1}$，两分子相等，等于 $M_0^{p_0(p_1-p)/(p_1-p_0)}M_1^{p_1(p-p_0)/(p_1-p_0)}$。由插值参数的倒数线性关系，知两个幂指数分别为 $p(1-\theta),p\theta$，取 $p$ 次方根得所需系数。

</div>
<div data-mb-solution="ch132-ex03-answer" data-mb-for="ch132-ex03">

设 $p_0<p<\infty$。取 $f_u=f1_{\{|f|\le u/M_\infty\}}$、$f^u=f-f_u$。大振幅块的 $p_0$ 次积分由 $(u/M_\infty)^{p_0-p}\|f\|_p^p$ 控制、小振幅块本质有界，因此两端假设均可应用，且 $\|Tf_u\|_\infty\le M_\infty\|f_u\|_\infty\le u$，所以 $d_{Tf}(2u)\le M_0^{p_0}u^{-p_0}\int_{|f|>u/M_\infty}|f|^{p_0}$。乘层蛋糕因子并交换积分，
$$
\|Tf\|_p^p\le p2^pM_0^{p_0}\int |f|^{p_0}\frac{(M_\infty |f|)^{p-p_0}}{p-p_0}\,d\mu
=2^p\frac p{p-p_0}M_0^{p_0}M_\infty^{p-p_0}\|f\|_p^p.
$$
取相应次数方根即得结论。分解阈值含 $M_\infty^{-1}$，保证模值较小的输入部分的输出不超过阈值 $u$，故该部分无需使用弱型分布函数估计。

</div>
<div data-mb-solution="ch132-ex04-answer" data-mb-for="ch132-ex04">

固定 $\lambda>0$，令 $E_\lambda=\{x:Mf(x)>\lambda\}$；其可测性由有理半径上确界（固定半径的区间平均关于中心连续）得到。对每个 $x\in E_\lambda$ 选平均值大于 $\lambda$ 的开中心区间；对任意非空紧集 $K\subset E_\lambda$ 取有限子覆盖。每次选择剩余区间中的最长者，删去所有与其相交的区间，所得选定区间两两不交。若长度 $\ell$ 的删除区间与长度 $L\ge\ell$ 的所选区间相交，则两中心距小于 $(L+\ell)/2$，故删除区间任一点距所选中心小于 $L/2+\ell\le3L/2$，从而被所选区间的同中心三倍扩张覆盖。于是 $|K|\le3\sum |I|\le3\lambda^{-1}\sum\int_I|f|\le3\lambda^{-1}\|f\|_1$；空紧集亦满足。对 $E_\lambda\cap[-R,R]$ 用内正则性再令 $R\to\infty$，得 $d_{Mf}(\lambda)\le3\|f\|_1/\lambda$。由 $\|Mf\|_\infty\le\|f\|_\infty$ 及次线性，应用132.3节（$p_0=1,M_0=3,M_\infty=1$）得 $\|Mf\|_p\le2(3p/(p-1))^{1/p}\|f\|_p$，其中 $1<p<\infty$。

</div>
<div data-mb-solution="ch132-ex05-answer" data-mb-for="ch132-ex05">

取 $f=1_{[0,1]}$，对 $x>1$ 选半径 $r=x$，区间 $(0,2x)$ 覆盖原支撑（端点差异不影响积分），故 $Mf(x)\ge1/(2x)$，从而 $\int_1^\infty Mf=\infty$，而 $\|f\|_1=1$。因此弱 $(1,1)$ 端点一般不能推出强 $(1,1)$。在132.2节的证明中，当 $p=p_0$ 时，低指数端点对应项的积分成为 $\int_0^{b/a}u^{-1}du$ 并发散；当 $p=p_1$ 时，高指数端点对应积分成为 $\int_{b/a}^\infty u^{-1}du$ 同样发散。故该插值证明仅建立严格中间指数的强型界，并不推出端点的强型有界性。

</div>

## 第一百三十三章

<div data-mb-solution="ch133-ex01-answer" data-mb-for="ch133-ex01">

给定 $f\in L^p$，先选取光滑紧支撑函数 $g$ 满足 $\|f-g\|_p<\epsilon$。$g$ 一致连续且充分小的平移的支撑均包含于某个固定紧集，因此 $\|\tau_hg-g\|_p\to0$。由 $\|\tau_hf-f\|_p\le2\|f-g\|_p+\|\tau_hg-g\|_p$，先令 $h\to0$ 再令 $\epsilon\to0$，即得平移连续。单个 $L^p$ 函数的空间尾趋于零是因为 $|f|^p$ 可积。若集合相对紧，对每个 $\epsilon>0$ 取有限 $\epsilon$ 网 $g_i$。对任意 $f$，存在网点 $g_i$ 使
$$
\|1_{\{|x|_\infty>R\}}f\|_p\le\epsilon+\|1_{\{|x|_\infty>R\}}g_i\|_p,\quad
\|\tau_hf-f\|_p\le2\epsilon+\|\tau_hg_i-g_i\|_p .
$$
由于网点有限，可使各网点的两个量一致趋于零，故集合上的两个上确界也趋零。

</div>
<div data-mb-solution="ch133-ex02-answer" data-mb-for="ch133-ex02">

每个网格单元 $Q$ 的均值 $\bar f_Q$ 满足 $|\bar f_Q|^p\le|Q|^{-1}\int_Q|f|^p$，两边乘以 $|Q|$ 并就所有网格单元求和，得 $\|P_\ell f\|_p\le\|f\|_p$。再由 Jensen 不等式得
$$
\int_Q|f(x)-\bar f_Q|^pdx\le\ell^{-d}\int_Q\int_Q|f(x)-f(y)|^p\,dy\,dx .
$$
求和后作变量代换 $h=y-x$；同一网格单元内 $|h|_\infty\le\ell$，舍去同一单元的限制，得 $\ell^{-d}\int_{[-\ell,\ell]^d}\|\tau_h f-f\|_p^pdh$。该积分至多为 $2^d\sup_{|h|_\infty\le\ell}\|\tau_h f-f\|_p^p$，取 $p$ 次方根得到常数 $2^{d/p}$。

</div>
<div data-mb-solution="ch133-ex03-answer" data-mb-for="ch133-ex03">

给定 $R,\ell>0$，取网格中与 $[-R,R]^d$ 相交的有限多个单元的并 $E$，定义 $P_{R,\ell}f=1_EP_\ell f$。其秩不超过所选单元的个数且范数不超过一。其余单元都在盒外，在各单元应用 Jensen 不等式得 $\|1_{E^c}P_\ell f\|_p^p\le\int_{E^c}|f|^p$。三角不等式与上一题给 $\|f-P_{R,\ell}f\|_p\le2^{d/p}\omega(\ell)+A(R)$，此估计关于函数族一致成立。若 $\omega,A$ 均趋于零，可使上界小于任意指定 $\epsilon/2$。同时投影值域有限维，投影像的范数不超过公共上界 $B$，故该有界集合具有有限 $\epsilon/2$ 网，原集合亦具有有限 $\epsilon$ 网。由 $L^p$ 完备性，原集合相对紧。必要性见第一题，故判据成立。

</div>
<div data-mb-solution="ch133-ex04-answer" data-mb-for="ch133-ex04">

先对光滑紧支撑函数使用 $f(x+h)-f(x)=\int_0^1\nabla f(x+th)\cdot h\,dt$。由 Minkowski 积分不等式、Cauchy–Schwarz 不等式与平移等距性，得 $\|\tau_h f-f\|_p\le\int_0^1|h|_2\|\nabla f(\cdot+th)\|_pdt=|h|_2\|\nabla f\|_p$。对于任意 $f\in W^{1,p}(\mathbb R^d)$ 且 $1\le p<\infty$，由全空间 Sobolev 光滑紧支撑函数稠密性取 $f_j\in C_c^\infty$ 使 $f_j\to f$ 及 $\nabla f_j\to\nabla f$ 于 $L^p$，由平移等距性可在上述不等式两端取极限。若函数与梯度范数一致有界，则 $B<\infty$ 且 $\omega(\delta)\le\sqrt d\,\delta\sup_{\mathcal F}\|\nabla f\|_p\to0$。若所有函数几乎处处支撑于共同有界盒内，则当 $R$ 充分大时 $A(R)=0$，故由 Kolmogorov–Riesz 判据得相对紧。

</div>
<div data-mb-solution="ch133-ex05-answer" data-mb-for="ch133-ex05">

取非零紧支撑 $g$，$f_j(x)=g(x-jLe_1)$，$L$ 大于支撑集的直径。范数恒定，各函数的平移差范数均与 $g$ 的平移差范数相同，所以平移模一致趋于零。但对任何 $R$ 存在 $j$ 使该函数的支撑位于盒外，$A(R)=\|g\|_p>0$，故此族不相对紧。再取一维 $f_n(x)=1_{(0,1)}(x)e^{2\pi i n x}$，有 $\|f_n\|_p=1$，空间尾在 $R\ge1$ 时为零。令 $h_n=1/(2n)$，在 $x\in(0,1-h_n)$ 上两函数均非零且 $f_n(x+h_n)=-f_n(x)$，所以 $\|\tau_{h_n} f_n-f_n\|_p^p\ge2^p(1-h_n)$。虽然 $h_n\to0$，该下界趋于 $2^p$，一致平移连续性不成立。两族分别不满足两个相应条件。

</div>

## 第一百三十四章

<div data-mb-solution="ch134-ex01-answer" data-mb-for="ch134-ex01">

对有限正测度 $E_j$，$L^1+L^\infty$ 中的函数在 $E_j$ 上可积，故平均值存在。算子线性，值域包含于有限个示性函数的张成空间，再次平均不改变分片常值，故该算子为有限秩投影。由 Jensen 不等式得 $\|Pf\|_p^p=\sum_j\nu(E_j)|\bar f_{E_j}|^p\le\sum_j\int_{E_j}|f|^p\le\|f\|_p^p$；$p=\infty$ 由各平均值的模至多 $\|f\|_\infty$。给定有限个 $g_i$，先取具有有限测度支撑的简单函数 $s_i$ 逼近，误差不超过 $\delta$。对其非零值集共同细分成不交有限测度集合，零测部分可忽略。于是 $Ps_i=s_i$，由压缩性 $\|g_i-Pg_i\|_1\le2\|g_i-s_i\|_1\le2\delta$，故同一个 $P$ 对各 $g_i$ 均满足所需误差界。

</div>
<div data-mb-solution="ch134-ex02-answer" data-mb-for="ch134-ex02">

相对紧集 $\mathcal C$ 对给定 $\epsilon>0$ 存在有限 $\epsilon/4$ 网 $g_i$。由第一题可构造同一个 $P$，使所有 $\|g_i-Pg_i\|_1\le\epsilon/2$。任意 $g$ 与某个网点的距离小于 $\epsilon/4$，又 $\|I-P\|_{1\to1}\le2$，所以 $\|g-Pg\|_1\le2\|g-g_i\|_1+\|g_i-Pg_i\|_1\le\epsilon$。若 $T$ 在 $L^1$ 紧，取 $\mathcal C=T(B_{L^1})$，得到 $\|(I-P)T\|_{1\to1}\le\epsilon$。$PT$ 有限秩且在该端点有界，因而 $T$ 为其算子范数极限。

</div>
<div data-mb-solution="ch134-ex03-answer" data-mb-for="ch134-ex03">

由第二题，对于任意 $\epsilon>0$，选 $P$ 使 $S=(I-P)T$ 的 $L^1$ 算子范数 $\le\epsilon$。第一题同时给出 $\|S\|_{\infty\to\infty}\le2M_\infty$，$M_\infty$ 为 $T$ 在无穷端点的算子范数。令 $\theta=1-1/p$，第131章的 K 泛函插值估计给出
$$
\|Sf\|_p\le\|Sf\|_{\theta,p;K}\le\epsilon^{1/p}(2M_\infty)^{1-1/p}\|f\|_{\theta,p;K}\le p'\epsilon^{1/p}(2M_\infty)^{1-1/p}\|f\|_p,\qquad p'=\frac p{p-1}.
$$
若 $M_\infty=0$，应用该插值估计时以任意正数替代此零上界，再令该数趋零，便得残差为零；同法适用于 $T$ 本身。一般地，因紧线性算子有界，$T$ 的两端点范数有限，由同一估计得中间有界性，且 $P$ 在 $L^p$ 中压缩，因此 $PT$ 有限秩且有界。令 $\epsilon\to0$，得 $T$ 为有限秩算子的算子范数极限，故紧。

</div>
<div data-mb-solution="ch134-ex04-answer" data-mb-for="ch134-ex04">

$Tf=1_B\int_Ak(x-y)f(y)dy$，直接积分给 $L^1$ 范数界 $|B|\|k\|_\infty\|f\|_1$，一致范数界 $|A|\|k\|_\infty\|f\|_\infty$。有限小立方体分割 $B$，忽略零测度单元 $B_j$ 后仍几乎处处覆盖 $B$，选 $x_j\in B_j$，近似 $T_\ell f=\sum1_{B_j}\int_Ak(x_j-y)f(y)dy$ 为有限秩。对于 $x\in B_j$，$|x-x_j|_2\le\sqrt d\,\ell$，核差不超过 $\omega_k(\sqrt d\,\ell)$，故几乎处处的点态残差 $\le1_B\omega_k(\sqrt d\,\ell)\|1_A f\|_1$。其 $L^1$ 算子范数不超过 $|B|\omega_k(\sqrt d\,\ell)\to0$，所以紧；由本章定理得中间亦紧。再用 Hölder $\|1_A f\|_1\le|A|^{1-1/p}\|f\|_p$，得到中间直接误差界 $|B|^{1/p}|A|^{1-1/p}\omega_k(\sqrt d\,\ell)\|f\|_p$。

</div>
<div data-mb-solution="ch134-ex05-answer" data-mb-for="ch134-ex05">

因核 $k$ 连续非零且紧支撑，可取支撑充分小的非负单位积分光滑核 $\phi$，使 $g=k*\phi$ 在某点非零（由连续性和近似恒等核）。该函数仍有紧支撑且不恒为零。取彼此距离大于 $g$ 支撑直径的平移向量 $h_n$，$f_n=\phi(\cdot-h_n)$ 的 $L^p$ 范数相同，卷积与平移交换，故 $Cf_n=g(\cdot-h_n)$。这些输出支撑两两不交，故任意两个不同输出的距离均为 $2^{1/p}\|g\|_p>0$，因而不存在 Cauchy 子列。上述结论对任意 $1\le p<\infty$成立，特别地， $L^1$ 端点不紧。虽然 Young 不等式给出两端有界性，却不符合紧插值定理要求的 $L^1$ 紧性，因此不矛盾。

</div>

## 第一百三十五章

<div data-mb-solution="ch135-ex01-answer" data-mb-for="ch135-ex01">

若有限个半径为 $r$ 的球覆盖 $A$，每球与 $A$ 的交集直径不超过 $2r$，所以 $\alpha(A)\le2\chi(A)$。若有限直径不超过 $\delta$ 的非空集合覆盖 $A$，从每个集合选取一点，即得有限个半径为 $\delta+\epsilon$ 的球覆盖，故 $\chi(A)\le\alpha(A)$。对闭包，有限开球覆盖可改用相同半径闭球覆盖 $\overline A$，再任意略微增大半径，得到开球覆盖；直径覆盖可逐个取闭包且不增直径。由反向包含关系得两个指标均具有闭包不变性。合并两个集合的有限覆盖得并集指标上界为两者最大，反向不等式由包含关系得到。若 $\chi(A)=0$，它对任意正半径均具有有限覆盖，因此全有界；闭包也全有界且在 Banach 空间闭而完备，所以紧。反之，紧集具有任意小半径有限覆盖，再由指标比较得两个指标为零均等价于相对紧。

</div>
<div data-mb-solution="ch135-ex02-answer" data-mb-for="ch135-ex02">

将 $A,C$ 分别有限覆盖，Minkowski 和可用各对覆盖集的 Minkowski 和覆盖。两个球的和包含于以半径之和为半径的球中，Minkowski 和的直径也不超过直径之和，故两种指标均次可加。对 $\chi$，若 $A$ 被有限个半径为 $r$ 的球覆盖，任意凸组合可将每个点替换为相应球心，误差仍小于 $r$；所有球心的凸包为紧集，用有限 $\epsilon$ 网覆盖后得凸包 $r+\epsilon$ 覆盖。由反向包含关系得到等号。对 $\alpha$，若 $A$ 被有限个子集 $A_i$ 覆盖且各直径 $\le\delta$ ，则 $\operatorname{conv}A_i$ 的直径仍 $\le\delta$，因为两个凸组合之差可写为点差的凸组合。凸包中的任一点均可表示为 $\sum_i\lambda_i v_i$，$v_i\in\operatorname{conv}A_i$，$\lambda$ 为概率单纯形向量。固定 $\lambda$ 时这样的集合直径 $\le\delta$，但 $\lambda$ 可能连续变化。取单纯形在 $\ell^1$ 范数下的有限 $\epsilon$ 网，若所有 $v_i$ 范数 $\le R$，替换权重所产生的误差至多 $R\epsilon$。于是有限多个固定权重集合的 $R\epsilon$ 邻域覆盖整个凸包，每个直径 $\le\delta+2R\epsilon$。令 $\epsilon\to0$ 再就 $\delta$ 取下确界，得等号；闭包由上一题处理。

</div>
<div data-mb-solution="ch135-ex03-answer" data-mb-for="ch135-ex03">

所有 $e_n$ 的范数为一，任意半径 $r>1$ 的原点开球覆盖 $A$，所以 $\chi(A)\le1$。对任意有限个球心 $z_j\in\ell^2$，因各 $z_j$ 的坐标趋于零，$\langle e_n,z_j\rangle\to0$，故 $\|e_n-z_j\|^2=1+\|z_j\|^2-2\operatorname{Re}\langle e_n,z_j\rangle\to1+\|z_j\|^2\ge1$。若半径 $r<1$，由球心个数有限，当 $n$ 充分大时，所有这些距离均大于 $r$，有限开球不能覆盖，故 $\chi(A)\ge1$。另一方面相异的 $e_n,e_m$ 的距离等于 $\sqrt2$，所以 $A$ 本身直径为 $\sqrt2$，$\alpha(A)\le\sqrt2$；任何直径小于 $\sqrt2$ 的集合至多包含一个 $e_n$，有限覆盖不可能，故 $\alpha(A)=\sqrt2$。

</div>
<div data-mb-solution="ch135-ex04-answer" data-mb-for="ch135-ex04">

若 $A$ 有有限个半径为 $r$ 的球覆盖，取球心张成的线性空间 $F$ 得 $\sup_{x\in A}\operatorname{dist}(x,F)\le r$，故距离公式右边不大于 $\chi(A)$。反向，若该上确界为 $r$，对每个 $x$ 取 $v_x\in F$ 距离小于 $r+\epsilon$，这些 $v_x$ 因 $A$ 有界而有界。有限维 $F$ 的有界集合全有界，以有限个半径为 $\epsilon$ 的球覆盖，再结合三角不等式可知 $A$ 有有限个半径为 $r+2\epsilon$ 的球构成的覆盖。取下确界得距离公式。对 $A=TB_X\subset H$，由正交投影 $P_F$ 的最佳逼近性质得 $\sup_{x\in A}\operatorname{dist}(x,F)=\|T-P_FT\|$。有限秩 $P_FT$ 为紧算子，所以 $\|T\|_{\rm ess}\le\chi(TB_X)$。对任意紧算子 $K$，$TB_X\subset KB_X+(T-K)B_X$，故 $\chi(TB_X)\le0+\|T-K\|$，对所有紧算子取下确界得到反向等号。

</div>
<div data-mb-solution="ch135-ex05-answer" data-mb-for="ch135-ex05">

偶数指标子列 $|c_{2j}|=1/j\to0$，奇数指标子列 $|c_{2j-1}|=1/2+1/j\to1/2$，所以 $\limsup_n |c_n|=1/2$。保留前 $N$ 个对角元得到有限秩算子 $T_N$，由 $\|(T-T_N)x\|^2=\sum_{n>N}|c_nx_n|^2$ 并取各标准基向量作测试，得误差范数 $\sup_{n>N}|c_n|$，因此本质范数不超过 $1/2$。反之，任一紧线性算子 $K$ 满足 $\|Ke_n\|\to0$：若不趋零，有范数下界为正的子列，紧性给进一步范数收敛子列，弱连续性与 $e_n\rightharpoonup0$ 迫使极限为零，矛盾。由 $\|T-K\|\ge\limsup_n(|c_n|-\|Ke_n\|)=1/2$，取所有紧线性算子的下确界得本质范数等于 $1/2$，为正，故 $T$ 不紧且 $\chi(TB_H)=1/2$。

</div>

## 第一百三十六章

<div data-mb-solution="ch136-ex01-answer" data-mb-for="ch136-ex01">

从每个非空 $C_n$ 取 $x_n$。对任意 $\epsilon>0$，由 $\chi(C_n)\le\beta(C_n)\to0$，某个 $C_N$ 可由有限个半径为 $\epsilon$ 的球覆盖；所有 $x_n$（$n\ge N$）包含在其中，其余有限个点亦可分别覆盖。因此 $\{x_n\}$ 全有界，存在 Cauchy 子列。由 Banach 空间完备性，此子列范数收敛于某个 $x\in X$。对每个固定 $N$，子列的充分后面的项均属于闭集 $C_N$，故 $x\in C_N$。由此交集非空且闭，单调性给其指标不超过任意 $\beta(C_N)$，故为零，且交集在完备空间中闭且全有界，因此紧。若各集合凸，交集仍凸。完备性不可省略：取实赋范空间 $c_{00}$（有限支撑序列，赋以 $\ell^2$ 范数），令 $s_n=\sum_{j=1}^n2^{-j}e_j$，$C_n=\{s_m:m\ge n\}$。每个集合非空，且相对于 $c_{00}$ 闭，因为序列在 $\ell^2$ 中唯一可能的新聚点为无限支撑的 $s=\sum_{j\ge1}2^{-j}e_j\notin c_{00}$。各集合递减，直径趋零，故两指标趋零，但交集为空。

</div>
<div data-mb-solution="ch136-ex02-answer" data-mb-for="ch136-ex02">

令 $C_0=C$，$C_{n+1}=\overline{\operatorname{conv}}T(C_n)$。由于映射保持 $C$ 且 $C$ 闭凸，$C_1\subset C_0$；映射 $T$ 和取闭凸包均保持包含关系，故递推所得集合相互嵌套、非空、有界、闭且凸。由闭凸包不变性及假设递推得 $\beta(C_n)\le q^n\beta(C_0)\to0$。由上一题得到非空紧凸交集 $D$；若 $x\in D$ 则 $Tx\in T(C_n)\subset C_{n+1}$ 对所有 $n$，所以 $Tx\in D$。由 Schauder 定理知 $D$ 中存在不动点。反例取 $C=[0,1]$、$T$ 恒等，由有限维有界集的两种指标均为零，收缩条件对任意 $q<1$ 成立，但所有点都是不动点，因此不保证唯一性。

</div>
<div data-mb-solution="ch136-ex03-answer" data-mb-for="ch136-ex03">

取 $x_0\in C$，令 $\mathcal D$ 为包含 $x_0$、闭凸且满足 $T(D)\subset D$ 的 $D\subset C$ 的全体。由于 $C$ 属于该集合族，故该族非空，交集 $D_*$ 包含 $x_0$，仍为闭凸不变集，是其中依包含关系的最小成员。令 $D'=\overline{\operatorname{conv}}(\{x_0\}\cup T(D_*))$。因 $D_*$ 闭凸不变，有 $D'\subset D_*$。又 $T(D')\subset T(D_*)\subset D'$，所以 $D'$ 也属于该集合族，从而 $D'=D_*$。取指标，闭凸包和有限并性质给 $\beta(D_*)=\max(0,\beta(T(D_*)))=\beta(T(D_*))$。若该指标为正，凝聚条件与等式矛盾。因此 $\beta(D_*)=0$，$D_*$ 为非空紧凸不变集，对此连续自映射应用 Schauder 定理，得到不动点。

</div>
<div data-mb-solution="ch136-ex04-answer" data-mb-for="ch136-ex04">

对任意非空 $A\subset C$，$T(A)\subset P(A)+Q(A)$。Kuratowski 指标的次可加性给出 $\alpha(T(A))\le\alpha(P(A))+\alpha(Q(A))$。因 $P$ 在 $C$ 上 $q$-Lipschitz，每个直径 $\delta$ 的覆盖子集的像的直径 $\le q\delta$，从而 $\alpha(P(A))\le q\alpha(A)$。$Q(C)$ 相对紧，故 $\alpha(Q(A))=0$。因此满足 Darbo 条件。此论证仅要求 $P,Q$ 在 $C$ 上定义、$T=P+Q$ 连续且 $T(C)\subset C$；不需要 $P(C)\subset C$ 或 $Q(C)\subset C$，因为不变集的构造仅涉及 $T$。

</div>
<div data-mb-solution="ch136-ex05-answer" data-mb-for="ch136-ex05">

取 $C=\{u\in C([0,1]):\|u\|_\infty\le1\}$，$P(u)=u/2$，$Q(u)(t)=t/4+\int_0^1(ts/4)\sqrt{|u(s)|}ds$。对 $u\in C$，$\|a\|_\infty=1/2$、$\|h\|_\infty=1/4$、$K_\infty=1/4$、$M_1=1$，所以 $\|Tu\|_\infty\le1/2+1/4+1/4=1$，$T(C)\subset C$。$P$ 的 Lipschitz 常数 $1/2$。$Q(u)$ 均为 $t$ 的一次函数，系数介于 $1/4$ 与 $1/4+(1/4)\int_0^1s\,ds=3/8$，故其像相对紧（亦可由一致有界性及共同 Lipschitz 常数应用 Arzelà–Ascoli 定理）。平方根在紧区间 $[0,1]$ 上一致连续，所以 $Q$ 关于 $u$ 的一致范数连续。由上一题知存在不动点，即原方程存在连续解；尽管 $\sqrt{|v|}$ 在零处并不 Lipschitz，上述方法不要求此非线性函数满足 Lipschitz 条件。

</div>

## 第一百三十七章

<div data-mb-solution="ch137-ex01-answer" data-mb-for="ch137-ex01">

$T$ Lipschitz 连续且 $C$ 闭，所以不动点序列的范数极限仍为不动点。若 $p,q\in F$，$z=(1-\lambda)p+\lambda q$，由非扩张性得 $\|Tz-p\|\le\lambda\|p-q\|$、$\|Tz-q\|\le(1-\lambda)\|p-q\|$。由凸组合的平方恒等式得
$$
\|Tz-z\|^2+\lambda(1-\lambda)\|p-q\|^2
=(1-\lambda)\|Tz-p\|^2+\lambda\|Tz-q\|^2
\le\lambda(1-\lambda)\|p-q\|^2.
$$
故 $z=Tz$，$F$ 为凸集。若 $F$ 非空，由 Hilbert 空间闭凸集投影定理得唯一最近点 $p=P_Fa$。沿任意 $q\in F$ 与 $p$ 的连线，函数 $\|a-(p+t(q-p))\|^2$ 在起点的右导数非负，得到 $\langle a-p,q-p\rangle\le0$。下述隐式近似的极限由该投影变分不等式确定。

</div>
<div data-mb-solution="ch137-ex02-answer" data-mb-for="ch137-ex02">

$x_n\rightharpoonup x$，由闭凸集的弱闭性得 $x\in C$，因此 $Tx$ 有定义；弱收敛列范数有界。记 $\epsilon_n=\|x_n-Tx_n\|\to0$，由非扩张性 $\|x_n-Tx\|\le\epsilon_n+\|Tx_n-Tx\|\le\epsilon_n+\|x_n-x\|$。不等式两端平方并相减后左边为 $\|x-Tx\|^2+2\langle x_n-x,x-Tx\rangle$，右端不超过 $2\epsilon_n\|x_n-x\|+\epsilon_n^2$ 。弱收敛使内积趋于零，有界性使右端趋于零，故 $\|x-Tx\|^2\le0$，即 $Tx=x$。证明中不需要 $T$ 关于弱拓扑连续。

</div>
<div data-mb-solution="ch137-ex03-answer" data-mb-for="ch137-ex03">

任选 $a\in C$，$0<t<1$。$x\mapsto ta+(1-t)Tx$ 由凸性在 $C$ 中取值且 Lipschitz 常数不超过 $1-t$；$C$ 闭而完备，由 Banach 压缩映射原理得唯一不动点 $x_t$。其原映射的残差 $x_t-Tx_t=t(a-Tx_t)$，因 $a,Tx_t\in C$ 且 $C$ 有界，范数至多 $t\operatorname{diam}C$。选择 $t_n\downarrow0$，$x_{t_n}$ 有界，Hilbert 空间可提取弱收敛子列；其残差趋零，由上一题的半闭性可知弱极限属于 $\operatorname{Fix}(T)$，故不动点存在。

</div>
<div data-mb-solution="ch137-ex04-answer" data-mb-for="ch137-ex04">

即使 $C$ 无界，压缩自映射 $x\mapsto ta+(1-t)Tx$ 仍具有唯一不动点 $x_t$。固定 $p_0\in F$，有 $\|x_t-p_0\|\le t\|a-p_0\|+(1-t)\|x_t-p_0\|$，因此 $\|x_t-p_0\|\le\|a-p_0\|$，而 $\|x_t-Tx_t\|=t\|a-Tx_t\|\le2t\|a-p_0\|$。故参数趋于零时的任一弱子列极限属于 $F$。取 $p=P_Fa$，将隐式方程两端减去 $p$，再与 $x_t-p$ 取内积，利用 $\|Tx_t-p\|\le\|x_t-p\|$ 得 $\|x_t-p\|^2\le\langle a-p,x_t-p\rangle$。若隐式近似不在范数下收敛于该投影点，存在 $t_n\downarrow0$ 使相应距离至少为 $\epsilon>0$；提取弱收敛子列，其极限为 $q\in F$，右端收敛于 $\langle a-p,q-p\rangle\le0$（投影性质），左端至少 $\epsilon^2$，矛盾。因此隐式近似强收敛于 $p$。

</div>
<div data-mb-solution="ch137-ex05-answer" data-mb-for="ch137-ex05">

正交投影 $P_M$ 的不动点集是 $M$，写 $a=a_M+a_\perp$、$x_t=x_M+x_\perp$ 按 $M\oplus M^\perp$ 分解。隐式方程 $x_t=t a+(1-t)P_Mx_t$ 等价于 $x_M=t a_M+(1-t)x_M$ 及 $x_\perp=t a_\perp$，故 $x_t=a_M+t a_\perp$。最近不动点是 $P_Ma=a_M$，距离 $\|x_t-a_M\|=t\|a_\perp\|$，且残差 $x_t-P_Mx_t=t a_\perp$。本例的误差恰与参数成正比，但一般非扩张映射的强极限证明并不提供相同的收敛率。

</div>

## 第一百三十八章

<div data-mb-solution="ch138-ex01-answer" data-mb-for="ch138-ex01">

对任意 $p\in F$，凸组合平方恒等式和非扩张性得 $\|x_{k+1}-p\|^2\le\|x_k-p\|^2-\lambda_k(1-\lambda_k)d_k^2$，其中 $d_k=\|x_k-Tx_k\|$。利用 $x_{k+1}-Tx_k=(1-\lambda_k)(x_k-Tx_k)$ 及 $\|Tx_k-Tx_{k+1}\|\le\|x_k-x_{k+1}\|=\lambda_k d_k$，由三角不等式得 $d_{k+1}\le d_k$。求和并用 $d_k\ge d_N$（$k<N$），得 $d_N^2\sum_{k<N}\lambda_k(1-\lambda_k)\le\|x_0-p\|^2$。当分母所对应的和为正时，对 $p$ 取下确界、开方，得到 $d_N\le\operatorname{dist}(x_0,F)/\sqrt{\sum_{k<N}\lambda_k(1-\lambda_k)}$。固定 $\lambda\in(0,1)$ 时分母为 $\sqrt{N\lambda(1-\lambda)}$，故残差为 $O(N^{-1/2})$；若和为零则不得除以该和，此时仍有 $d_N\le d_0$。

</div>
<div data-mb-solution="ch138-ex02-answer" data-mb-for="ch138-ex02">

Fejér 性质保证序列有界、到每个固定不动点的距离均有极限。加权步长和发散时由上一题得 $d_k\to0$，故任意弱子列极限依半闭性原则属于 $F$。若存在两个这样的极限 $p,q$，距离平方之差的全列极限存在，因为两组距离都单调非增。将差写为 $2\langle x_k,q-p\rangle+\|p\|^2-\|q\|^2$，沿弱收敛于 $p$ 的子列收敛于 $-\|p-q\|^2$，沿弱收敛于 $q$ 的子列收敛于 $+\|p-q\|^2$，必相等，故 $p=q$。由 Hilbert 空间有界序列的弱子列紧性，存在弱子列极限。若整个序列不弱收敛于唯一极限 $p$，存在连续线性泛函及一个子列，使该子列的泛函值与其在 $p$ 处的值保持正距离；它又有弱收敛子列且只能弱收敛于 $p$，与泛函值条件矛盾。因此整个序列弱收敛。

</div>
<div data-mb-solution="ch138-ex03-answer" data-mb-for="ch138-ex03">

固定参数时 $x_{k+1}=(1-\lambda)x_k+\lambda(-x_k)=(1-2\lambda)x_k$，故 $x_k=(1-2\lambda)^kx_0$（在 $k=0$ 时直接取初值）。当 $\lambda=1$ 且 $x_0\ne0$，迭代在两点之间交替而不收敛；若 $x_0=0$ 则恒为零。当 $\lambda=1/2$，第一步即为零；当 $0<\lambda<1$ 且 $\lambda\ne1/2$，由 $|1-2\lambda|<1$ 知以几何速率收敛于零。各 $k\ge1$ 的残差恰为 $2|1-2\lambda|^k|x_0|$，初始残差为 $2|x_0|$。$\lambda=0$ 时迭代恒等于初值。

</div>
<div data-mb-solution="ch138-ex04-answer" data-mb-for="ch138-ex04">

固定任一 $p\in F$，由非扩张性得 $\|x_{k+1}-p\|\le\alpha_k\|a-p\|+(1-\alpha_k)\|x_k-p\|$，故整个序列有界，并有 $\|a-Tx_k\|\le B$。将相邻两个迭代式相减，记 $e_k=\|x_k-x_{k-1}\|$，得
$$
e_{k+1}\le(1-\alpha_k)e_k+B|\alpha_k-\alpha_{k-1}|
=\frac{k+1}{k+2}e_k+\frac{B}{(k+1)(k+2)} .
$$
两边乘以 $k+2$ 后求和，$(N+1)e_N\le2e_1+B\sum_{k=1}^{N-1}1/(k+1)$，即 $e_N=O((1+\log N)/N)$。由迭代式 $\|x_{k+1}-Tx_k\|=\alpha_k\|a-Tx_k\|\le B\alpha_k$，故 $\|x_k-Tx_k\|\le e_{k+1}+B\alpha_k\to0$。

</div>
<div data-mb-solution="ch138-ex05-answer" data-mb-for="ch138-ex05">

记 $p=P_Fa$，复 Hilbert 空间仍采用实内积约定。由上一题的有界性、残差趋零及半闭性，任一弱子列极限 $q\in F$，且由投影不等式 $\langle a-p,q-p\rangle\le0$。由于内积序列有界，若其上极限为正，可选内积趋于该值的相应迭代点子列，再提取弱收敛子列，由弱极限的投影不等式得矛盾。因此 $\limsup_k\langle a-p,x_{k+1}-p\rangle\le0$。设 $A_k=\|x_k-p\|^2$、$b_k=2\langle a-p,x_{k+1}-p\rangle$。令 $b=(1-\alpha_k)(Tx_k-p)$、$c=\alpha_k(a-p)$，则 $x_{k+1}-p=b+c$。由平方恒等式 $\|b+c\|^2=\|b\|^2+2\langle c,b+c\rangle-\|c\|^2$ 及非扩张性，得 $A_{k+1}\le(1-\alpha_k)^2A_k+\alpha_k b_k\le(1-\alpha_k)A_k+\alpha_k b_k$。任取 $\epsilon>0$，存在 $K$ 使所有 $k\ge K$ 有 $b_k\le\epsilon$，故 $A_{k+1}-\epsilon\le(1-\alpha_k)(A_k-\epsilon)$；递推得
$$
A_N\le\epsilon+(A_K-\epsilon)^+\prod_{k=K}^{N-1}(1-\alpha_k).
$$
因 $\alpha_k=1/(k+2)$，有 $\prod_{k=K}^{N-1}(1-\alpha_k)=(K+1)/(N+1)\to0$。因此 $\limsup_{N\to\infty}A_N\le\epsilon$，令 $\epsilon\downarrow0$，由 $A_N\ge0$ 得 $A_N\to0$，即强收敛到 $p$。

</div>

## 第一百三十九章

<div data-mb-solution="ch139-ex01-answer" data-mb-for="ch139-ex01">

对两个图点 $(x_i,a_i)$，令 $u_i=x_i+\lambda a_i$、$v_i=x_i-\lambda a_i$，将两个平方范数相减得
$$
\|u_1-u_2\|^2-\|v_1-v_2\|^2=4\lambda\langle x_1-x_2,a_1-a_2\rangle.
$$
因此原图单调当且仅当对应坐标图满足 $\|v_1-v_2\|\le\|u_1-u_2\|$。特别地，两个 $u$ 相同时 $v$ 相同，故新图为定义在 $D=\operatorname{ran}(I+\lambda A)$ 上的单值非扩张映射。坐标逆变换为 $x=(u+v)/2,a=(u-v)/(2\lambda)$，所以任何该形式的非扩张映射的图经逆变换均得到单调关系。

</div>

<div data-mb-solution="ch139-ex02-answer" data-mb-for="ch139-ex02">

给定有限多个 $u_i$，写 $v_i=F(u_i),r_i=\|u_i-u_0\|$。在有限维线性张成空间中极小化 $\Phi(v)=\max_i(\|v-v_i\|^2-r_i^2)$，到该空间的正交投影不增大目标值，且目标在范数趋于无穷时趋于正无穷，故存在极小点 $v_*$。若 $v_*$ 不属于活动点凸包，取其在该凸包上的度量投影 $w$；由投影变分不等式得
$$
\langle v_*-v_i,v_*-w\rangle\ge\|v_*-w\|^2>0
$$
对活动 $i$ 成立。向 $w$ 走小步使所有活动项下降；非活动项有限且有严格间隙，连续性使它们仍严格低于原最大值，故全部有限项的最大值严格下降，矛盾。故有活动权 $\alpha_i\ge0$、和为一，$v_*=\sum_i\alpha_iv_i$。

令 $\bar u=\sum_i\alpha_i u_i$，由加权平方距离恒等式得，
$$
\Phi(v_*)=\tfrac12\sum_{i,j}\alpha_i\alpha_j(\|v_i-v_j\|^2-\|u_i-u_j\|^2)-\|u_0-\bar u\|^2\le0 .
$$
上述估计使用了各活动项相等与非扩张性。故任意有限个闭球的交均非空。固定一个球，此球为弱紧集，其余各闭球均为弱闭集，由有限交性质得所有闭球的公共点 $v_0$。令 $F(u_0)=v_0$ 即可保持非扩张性，所求单点延拓成立。

</div>

<div data-mb-solution="ch139-ex03-answer" data-mb-for="ch139-ex03">

若 $A$ 极大单调，其 Cayley 图对应定义于 $D=\operatorname{ran}(I+\lambda A)$ 的非扩张映射。若 $D\ne H$，取 $u_0\notin D$，由上一题非扩张地延拓 $F$ 到此点。将新坐标图作逆变换即得保持单调的严格图扩张，与极大性矛盾，故满射。

反之，若具有满射性而 $(x,a)$ 与所有原图点满足单调相容条件，存在 $(y,b)\in\operatorname{gra}A$ 使 $y+\lambda b=x+\lambda a$，因此
$$
0\le\langle x-y,a-b\rangle=-\|x-y\|^2/\lambda .
$$
故 $x=y,a=b$，所以 $(x,a)$ 属于原图。所有与原图单调相容的点均属于原图，故 $A$ 极大单调。只需对某个 $\lambda>0$ 具有满射性即得极大性，由必要性可推出所有 $\lambda>0$ 满射。

</div>

<div data-mb-solution="ch139-ex04-answer" data-mb-for="ch139-ex04">

由满射性知，对每个 $u$ 至少存在一个 $p$ 使 $(u-p)/\lambda\in Ap$。若有两个，则应用两个图点的单调性，得到 $0\le-\|p-q\|^2/\lambda$，故该解唯一。令 $p=Ju,q=Jv$，由单调性得
$$
\|p-q\|^2\le\langle p-q,u-v\rangle.
$$
设 $e=u-v,d=p-q$，则 $\|d\|^2+\|e-d\|^2\le\|e\|^2$ 等价于 $\|d\|^2\le\langle d,e\rangle$。该平方范数和关于 $d$ 与 $e-d$ 对称，故 $J$ 及 $I-J$ 均为坚定非扩张映射。

反之，给定全空间上的坚定非扩张映射 $J$，定义图点 $(Ju,(u-Ju)/\lambda)$。上述配对不等式保证所构造的图单调；每个 $u=Ju+\lambda[(u-Ju)/\lambda]$，故 $I+\lambda A$ 满射。由 Minty 定理知 $A$ 极大单调；由图的定义，$J$ 是其预解，且预解的单值性保证该对应关系唯一。

</div>

<div data-mb-solution="ch139-ex05-answer" data-mb-for="ch139-ex05">

有界自伴算子 $B\succeq0$ 单调。令 $T=I+\lambda B$，由 $\langle Tx,x\rangle\ge\|x\|^2$ 可得 $\|Tx\|\ge\|x\|$。因此 $T$ 单射且值域闭：若 $Tx_n$ 收敛，则 $x_n$ 为 Cauchy 列且收敛，由算子连续性知原像序列的极限映为该值域极限。因 $T$ 自伴，值域正交补等于 $\ker T=\{0\}$，故值域亦稠密，从而为全空间，由 Minty 定理得极大单调性，预解是有界线性逆 $(I+\lambda B)^{-1}$。

对 $N_C$，取 $a\in N_C(x),b\in N_C(y)$。由 $\langle a,y-x\rangle\le0,\langle b,x-y\rangle\le0$ 得 $\langle a-b,x-y\rangle\ge0$，故单调。任意 $u\in H$ 的度量投影 $p=P_Cu$ 满足 $\langle u-p,y-p\rangle\le0$ 对所有 $y\in C$，故 $(u-p)/\lambda\in N_C(p)$；故 $I+\lambda N_C$ 满射，因而法锥关系极大单调，其预解为 $P_C$。

</div>

## 第一百四十章

<div data-mb-solution="ch140-ex01-answer" data-mb-for="ch140-ex01">

令 $A_\lambda=\lambda^{-1}(I-J_\lambda)$。由预解的定义 $x\in J_\lambda x+\lambda A(J_\lambda x)$，故 $A_\lambda x\in A(J_\lambda x)$。由 $I-J_\lambda$ 的坚定非扩张性得
$$
\lambda^2\|A_\lambda x-A_\lambda y\|^2\le\lambda\langle A_\lambda x-A_\lambda y,x-y\rangle.
$$
除以 $\lambda>0$ 得余强制性，因而该映射单调；若差非零，应用 Cauchy–Schwarz 不等式 再除以 $\lambda\|A_\lambda x-A_\lambda y\|$，得 Lipschitz 常数不超过 $1/\lambda$，若差为零则直接成立。

取 $x\in\operatorname{dom}A,a\in Ax$，对该点及图点 $(J_\lambda x,A_\lambda x)$ 应用单调性，由 $J_\lambda x-x=-\lambda A_\lambda x$，
$$
\|A_\lambda x\|^2\le\langle A_\lambda x,a\rangle\le\|A_\lambda x\|\|a\|.
$$
故 $\|A_\lambda x\|\le\|a\|$，特别地，取最小范数元 $A^0x$ 得所求上界。

</div>

<div data-mb-solution="ch140-ex02-answer" data-mb-for="ch140-ex02">

若 $x_n\to x,a_n\rightharpoonup a$，且有 $a_n\in Ax_n$，则对所有图点 $(y,b)$ 有 $\langle x_n-y,a_n-b\rangle\ge0$。由于 $a_n$ 有界，内积中的强收敛误差项趋零，固定向量 $x-y$ 与弱收敛列的内积可取极限，得与全图单调相容的 $(x,a)$。由极大性知 $a\in Ax$。交换强弱变量，利用 $x_n$ 的有界性，同理得到弱强闭性。

对 $x\in\operatorname{dom}A$，先由极大性知 $Ax$ 等于半空间交，故非空闭凸，存在唯一最小范数元 $A^0x$。由第一题，$\|A_\lambda x\|\le\|A^0x\|$，且 $J_\lambda x=x-\lambda A_\lambda x\to x$。给定任意正参数序列 $\lambda_n\to0$，抽取弱收敛子列 $A_{\lambda_{n_j}}x\rightharpoonup a$。因 $A_{\lambda_{n_j}}x\in A(J_{\lambda_{n_j}}x)$，强弱图闭性给 $a\in Ax$，并由范数弱下半连续性有 $\|a\|\le\liminf_j\|A_{\lambda_{n_j}}x\|\le\|A^0x\|$，故 $a=A^0x$。再由同一上界和下半连续性知该子列的范数收敛于 $\|A^0x\|$；Hilbert 范数平方展开给强收敛。若近似族不强收敛于 $A^0x$，可选与其距离有正下界的趋零参数序列，与上述强收敛子列性质矛盾。

若定义域外的近似范数不趋于正无穷，存在趋零参数序列使 $A_{\lambda_n}x$ 有界。于是 $J_{\lambda_n}x\to x$，取弱收敛子列及强弱图闭性即得 $Ax\ne\varnothing$，矛盾。故范数趋于正无穷。

</div>

<div data-mb-solution="ch140-ex03-answer" data-mb-for="ch140-ex03">

对零点 $z$，$J_{\lambda_k}z=z$，由坚定非扩张性的平方和不等式得
$$
\|x_{k+1}-z\|^2+\|x_{k+1}-x_k\|^2\le\|x_k-z\|^2 .
$$
求和得 $\sum_k\|x_{k+1}-x_k\|^2\le\|x_0-z\|^2$，故相邻迭代点距离趋于零，迭代序列有界，到任意零点的距离均具有极限。在 $\lambda_k\ge\lambda_*>0$ 下，$a_{k+1}=(x_k-x_{k+1})/\lambda_k\in Ax_{k+1}$ 在范数下趋于零。对任意弱收敛于 $w$ 的子列 $x_{k_j}$，相应的后继点 $x_{k_j+1}$ 同样弱收敛于 $w$；由弱强图闭性得 $0\in Aw$。

若 $w,v$ 是两个弱子列极限，且均为零点，则距离平方差有极限；由
$$
\|x_k-w\|^2-\|x_k-v\|^2=2\langle x_k,v-w\rangle+\|w\|^2-\|v\|^2
$$
沿两个子列分别取极限，得 $-\|w-v\|^2$ 与 $\|w-v\|^2$，故 $w=v$。Hilbert 有界列具有弱收敛子列，如整个序列不弱收敛于该唯一极限，则可在其某一弱邻域外取子列并再取弱收敛子列，矛盾，故整个序列弱收敛。

</div>

<div data-mb-solution="ch140-ex04-answer" data-mb-for="ch140-ex04">

由位移平方和估计与 $\lambda_*>0$，
$$
\sum_{k=0}^\infty\|a_{k+1}\|^2\le\lambda_*^{-2}\|x_0-z\|^2.
$$
利用前 $N$ 项平方残差的平均值得最小残差不超过 $\|x_0-z\|/(\lambda_*\sqrt N)$。固定 $\lambda$ 时，由预解非扩张性
$$
\|x_{k+2}-x_{k+1}\|=\|J_\lambda x_{k+1}-J_\lambda x_k\|\le\|x_{k+1}-x_k\|.
$$
故 $b_k=\|a_k\|^2$ 非递增，相同上界也适用于末项残差。又对 $N\ge2$，
$$
(N-\lfloor N/2\rfloor)b_N\le\sum_{j=\lfloor N/2\rfloor+1}^N b_j\to0 .
$$
由于 $b$ 为可和序列，故 $Nb_N\to0$，即 $\|a_N\|=o(N^{-1/2})$。

</div>

<div data-mb-solution="ch140-ex05-answer" data-mb-for="ch140-ex05">

若 $A$ 是 $\mu$-强单调，对 $p=J_\lambda u,q=J_\lambda v$，
$$
\left\langle p-q,\frac{u-p-v+q}{\lambda}\right\rangle
\ge\mu\|p-q\|^2 .
$$
故 $\langle p-q,u-v\rangle\ge(1+\lambda\mu)\|p-q\|^2$。若 $p=q$，压缩估计平凡成立；否则由 Cauchy–Schwarz 不等式并除以 $\|p-q\|$，得 $\|J_\lambda u-J_\lambda v\|\le(1+\lambda\mu)^{-1}\|u-v\|$，其中压缩常数小于一。因为极大单调性保证 $J_\lambda$ 在完备 $H$ 上处处定义，由 Banach 压缩映射原理有唯一不动点 $z_*$，即唯一零点。逐步应用压缩估计得
$$
\|x_N-z_*\|\le\|x_0-z_*\|\prod_{k=0}^{N-1}(1+\mu\lambda_k)^{-1}.
$$
若 $\lambda_k\ge\lambda_*>0$，右端乘积至多 $(1+\mu\lambda_*)^{-N}$，给出几何收敛率。一般地，当 $\sum_k\lambda_k=+\infty$ 时，由 $\log(1+\mu\lambda_k)\ge\log2$ 在 $\mu\lambda_k\ge1$ 时成立、否则 $\log(1+\mu\lambda_k)\ge\mu\lambda_k/2$，知对数级数发散，故乘积趋零。仅要求步长为正不足以保证这一点；例如 $A=\mu I$、$x_0\ne0$ 及 $\sum_k\lambda_k<\infty$ 时，上述乘积取等号且有正极限，不能推出收敛到零点。

对绝对值关系，方程 $y=x+\lambda a$ 按 $y>\lambda$、$y<-\lambda$ 与 $|y|\le\lambda$ 三种情形分别得 $x=y-\lambda,y+\lambda,0$，分别对应 $a=1,-1,y/\lambda$，均满足原关系及隐式方程。因此 $A_\lambda y=\operatorname{sgn}(y)\min(|y|/\lambda,1)$，且 $J_\lambda y=\operatorname{sgn}(y)\max(|y|-\lambda,0)$。迭代点的绝对值为 $\max(|x_0|-N\lambda,0)$，故达到零所需的最小非负迭代次数为 $\lceil |x_0|/\lambda\rceil$。

</div>

## 第一百四十一章

<div data-mb-solution="ch141-ex01-answer" data-mb-for="ch141-ex01">

取 $x_0\in\operatorname{dom}f$、$z_0=(x_0,f(x_0)-1)$，该点不属于闭凸上图集。令 $w$ 为 $z_0$ 在上图集上的度量投影，以 $(a,b)=z_0-w$ 为分离向量，由投影变分不等式得
$$
\langle a,x\rangle+bt\le c:=\langle z_0-w,w\rangle
<\langle z_0-w,z_0\rangle
$$
对所有上图点 $(x,t)$ 成立，后一严格不等式由 $\|z_0-w\|^2>0$。上图集包含从任一上图点沿纵坐标正向的整条射线，故 $b\le0$；若 $b=0$，代入 $(x_0,f(x_0))$ 即得矛盾，所以 $b<0$。对有效定义域中的点令 $t=f(x)$ 得 $f(x)\ge(c-\langle a,x\rangle)/b$。

由仿射下界得 $F_u(y)=f(y)+\|y-u\|^2/(2\lambda)$ 有有限下界且具有强制性：平方项在 $\|y\|\to\infty$ 时为二次增长，仿射下界的负部至多线性增长。又存在 $f(y)<\infty$ 的点，故下确界为有限实数，取有限函数值的极小化序列，它有界，故由反身性及弱序列紧性取得弱收敛子列。$F_u$ 凸且范数下半连续，上图集为范数闭凸集，由 Hahn–Banach 分离亦为弱闭集，因此 $F_u$ 弱下半连续，弱极限达到下确界。因平方距离严格凸、$f$ 凸，若存在两个不同极小点，则其中点的目标值严格小于下确界，矛盾，故极小点唯一。

</div>

<div data-mb-solution="ch141-ex02-answer" data-mb-for="ch141-ex02">

若 $p=P_\lambda u$，取 $p+t(y-p)$ 为目标函数的比较点，对 $f(y)<\infty$ 及 $t\in(0,1]$，
$$
0\le F_u(p+t(y-p))-F_u(p)
\le t(f(y)-f(p))+\frac t\lambda\langle p-u,y-p\rangle+\frac{t^2}{2\lambda}\|y-p\|^2 .
$$
两端除以 $t$ 并令其趋零，得 $f(y)\ge f(p)+\langle(u-p)/\lambda,y-p\rangle$，有效定义域之外的 $y$ 的不等式亦成立，故 $(u-p)/\lambda\in\partial f(p)$。反之，若次梯度关系成立，展开平方并结合次梯度不等式，
$$
F_u(y)-F_u(p)\ge\frac1{2\lambda}\|y-p\|^2\ge0,
$$
所以 $p$ 为唯一极小点。这证明 $P_\lambda=(I+\lambda\partial f)^{-1}$。将两个次梯度不等式相加得单调性；每个 $u$ 的近端点存在保证 $I+\lambda\partial f$ 在全空间满射，由第139章 Minty 定理即得极大单调。

</div>

<div data-mb-solution="ch141-ex03-answer" data-mb-for="ch141-ex03">

令 $p=P_\lambda u,q=P_\lambda v$，对 $\theta u+(1-\theta)v$ 处的包络极小化问题，用 $\theta p+(1-\theta)q$ 作为比较点。$f$ 的凸性及平方范数的凸性给出
$$
f_\lambda(\theta u+(1-\theta)v)\le\theta f_\lambda(u)+(1-\theta)f_\lambda(v),
$$
故包络为凸函数。令 $v=u+h$、$a=(u-p)/\lambda,b=(u+h-q)/\lambda$。在 $v$ 处以 $p$ 为比较点，得到 $f_\lambda(v)-f_\lambda(u)\le\langle a,h\rangle+\|h\|^2/(2\lambda)$；在 $u$ 处以 $q$ 为比较点，得到 $f_\lambda(v)-f_\lambda(u)\ge\langle b,h\rangle-\|h\|^2/(2\lambda)$。因 $A_\lambda=\lambda^{-1}(I-P_\lambda)$ 单调，$\langle b-a,h\rangle\ge0$，因此
$$
-\tfrac1{2\lambda}\|h\|^2\le f_\lambda(u+h)-f_\lambda(u)-\langle a,h\rangle
\le\tfrac1{2\lambda}\|h\|^2.
$$
这里下界使用了 Yosida 近似的单调性 $\langle b-a,h\rangle\ge0$，而非仅用 Lipschitz 性。上下界均为 $o(\|h\|)$，故 Fréchet 导数为 $h\mapsto\langle a,h\rangle$，其 Riesz 表示向量即梯度 $(u-P_\lambda u)/\lambda$。该梯度的 $1/\lambda$-Lipschitz 性由预解补映射的非扩张性得到。

</div>

<div data-mb-solution="ch141-ex04-answer" data-mb-for="ch141-ex04">

由 $f^*(a)=\sup_y(\langle a,y\rangle-f(y))$，得到 $f(x)+f^*(a)\ge\langle a,x\rangle$；因内积为有限实数，等号要求 $f(x),f^*(a)$ 均有限。对有效定义域中的 $x$，等号成立当且仅当任意 $y$ 有 $\langle a,y\rangle-f(y)\le\langle a,x\rangle-f(x)$，即 $a\in\partial f(x)$。反过来此条件本身保证共轭在 $a$ 处有限并取相应上确界。因此在等号成立时对所有 $b$，
$$
f^*(b)\ge\langle b,x\rangle-f(x)=f^*(a)+\langle b-a,x\rangle,
$$
故 $x\in\partial f^*(a)$。

取 $p=P_\lambda u$、$a=(u-p)/\lambda\in\partial f(p)$，由上式得 $p\in\partial f^*(a)$。因为 $p=(u/\lambda-a)/(1/\lambda)$，由近端最优性条件得 $a=\operatorname{prox}_{(1/\lambda)f^*}(u/\lambda)$。代入 $p+\lambda a=u$ 即得 Moreau 分解。共轭函数适用近端最优性条件：它凸下半连续且原函数仿射下界保证共轭某点有限，并且其从不取负无穷，故为正常凸函数。

</div>

<div data-mb-solution="ch141-ex05-answer" data-mb-for="ch141-ex05">

$f^*(a)=\sup_x(ax-|x|)$。若 $|a|\le1$，取上确界的表达式不超过零且 $x=0$ 取得零值；若 $a>1$ 取 $x\to+\infty$，若 $a<-1$ 取 $x\to-\infty$，对应的表达式趋于正无穷。故共轭为 $[-1,1]$ 的示性函数（在区间内为零，在区间外为正无穷）。其近端为区间投影，由 Moreau 分解得
$$
P_\lambda u=u-\lambda P_{[-1,1]}(u/\lambda)=\operatorname{sgn}(u)(|u|-\lambda)_+.
$$
若 $|u|\le\lambda$，近端点为零，因此包络为 $u^2/(2\lambda)$；若 $|u|>\lambda$，近端点的绝对值为 $|u|-\lambda$，距离为 $\lambda$，故包络为 $|u|-\lambda/2$。包络梯度在中间区间为 $u/\lambda$，区间之外为 $\operatorname{sgn}(u)$，在 $u=\lambda$ 两侧同为一，在 $u=-\lambda$ 两侧同为负一，因此连续，也与 $(u-P_\lambda u)/\lambda$ 完全一致。

</div>

## 第一百四十二章

<div data-mb-solution="ch142-ex01-answer" data-mb-for="ch142-ex01">

和关系 $A+B$ 单调，因为任意两个图点可分解为 $A$ 的图点及 $B$ 的映射值，配对内积的两项均非负。取 $\lambda>0$ 使 $\lambda L<1$（当 $L=0$ 时任取 $\lambda>0$）；固定任意 $u\in H$，定义 $\Phi(x)=J_{\lambda A}(u-\lambda Bx)$。由极大单调性，$J_{\lambda A}$ 在全空间有定义且非扩张，故
$$
\|\Phi(x)-\Phi(y)\|\le\lambda L\|x-y\|,
$$
故由压缩映射原理得不动点 $p$。关系 $p=J_{\lambda A}(u-\lambda Bp)$ 等价于 $u-\lambda Bp\in p+\lambda Ap$，即 $u\in p+\lambda(A+B)p$。故对于该 $\lambda$ 全空间满射，由 Minty 得 $A+B$ 极大单调。选取充分小的参数仅为应用压缩映射原理证明某个正 $\lambda$ 的满射性；由已证极大性，Minty 定理保证任意正参数所对应的预解存在。

</div>

<div data-mb-solution="ch142-ex02-answer" data-mb-for="ch142-ex02">

余强制不等式 $\beta\|Bx-By\|^2\le\langle Bx-By,x-y\rangle$ 结合 Cauchy–Schwarz 不等式，若 $Bx\ne By$，两边同除以 $\|Bx-By\|>0$，得到 $\|Bx-By\|\le\|x-y\|/\beta$；否则亦成立。展开范数，
$$
\|(I-\gamma B)x-(I-\gamma B)y\|^2
=\|x-y\|^2-2\gamma\langle Bx-By,x-y\rangle+\gamma^2\|Bx-By\|^2
\le\|x-y\|^2-\gamma(2\beta-\gamma)\|Bx-By\|^2.
$$
当 $0<\gamma<2\beta$ 时，残差平方项的系数为正。边界 $\gamma=2\beta$ 仍保证非扩张，但迭代可能不收敛：令 $B=\beta^{-1}I$ 以及 $A=0$，则边界迭代为 $x_{k+1}=-x_k$，非零初值时不收敛。另一方面，取 $\mathbb R^2$ 上的 $Bx=(-x_2,x_1)$，则 $\|Bx-By\|=\|x-y\|$，且 $\langle Bx-By,x-y\rangle=0$，故 $B$ 单调且 $1$-Lipschitz。若 $x\ne y$，则 $\|Bx-By\|^2>0$，所以不满足任何正余强制系数。

</div>

<div data-mb-solution="ch142-ex03-answer" data-mb-for="ch142-ex03">

由预解定义，$z=J_{\gamma A}(z-\gamma Bz)$ 等价于 $-\!Bz\in Az$，故不动点集即为和关系的零点集。对 $p=J_{\gamma A}(x-\gamma Bx)$ 及该 $z$，由坚定非扩张性的平方和不等式得
$$
\|p-z\|^2+\|(x-p)-\gamma(Bx-Bz)\|^2
\le\|(x-z)-\gamma(Bx-Bz)\|^2.
$$
在右端应用上一题的前向映射估计，得到
$$
\|p-z\|^2+\|(x-p)-\gamma(Bx-Bz)\|^2
+\gamma(2\beta-\gamma)\|Bx-Bz\|^2\le\|x-z\|^2 .
$$
这里第一残差项是预解互补部分的差，第二残差项来自显式单值部分；后续收敛证明依赖两项平方范数的正系数。

</div>

<div data-mb-solution="ch142-ex04-answer" data-mb-for="ch142-ex04">

记 $r_k=x_k-x_{k+1},d_k=Bx_k-Bz$，$z$ 为任一零点。由第三题可知距离非递增、迭代序列有界；再求和得
$$
\sum_k\|r_k-\gamma_kd_k\|^2+\sum_k\gamma_k(2\beta-\gamma_k)\|d_k\|^2\le\|x_0-z\|^2 .
$$
由于 $\gamma_k(2\beta-\gamma_k)\ge\gamma_*(2\beta-\gamma^*)>0$，得到 $d_k\to0$、$r_k-\gamma_kd_k\to0$，由 $\gamma_k$ 的上界得 $r_k\to0$。由预解方程得 $a_{k+1}=r_k/\gamma_k-Bx_k\in Ax_{k+1}$。故 $b_{k+1}=a_{k+1}+Bx_{k+1}\in(A+B)x_{k+1}$，且
$$
\|b_{k+1}\|\le (\gamma_*^{-1}+\beta^{-1})\|r_k\|\to0 .
$$
任取弱收敛子列 $x_{k_j}\rightharpoonup w$，由 $r_{k_j}\to0$ 强知 $x_{k_j+1}\rightharpoonup w$。第一题给 $A+B$ 极大单调，且 $b_{k_j+1}\in(A+B)x_{k_j+1}$ 强趋零，故由弱强图闭性知 $0\in(A+B)w$。若有两个弱子列极限 $w,v$，均属于 $Z$，则上述下降保证两距离平方均有全列极限，其差由展开内积可知沿两个子列分别趋于 $-\|w-v\|^2$、$\|w-v\|^2$，故 $w=v$。Hilbert 有界序列必有弱收敛子列；若全序列不弱收敛于该唯一极限，可在某一弱邻域外取子列再抽弱收敛子列，矛盾。故全序列弱收敛于 $Z$ 中某点。

</div>

<div data-mb-solution="ch142-ex05-answer" data-mb-for="ch142-ex05">

令 $c=\gamma_*(2\beta-\gamma^*)>0$，由 $\|r_k\|^2\le2\|r_k-\gamma_kd_k\|^2+2(\gamma^*)^2\|d_k\|^2$ 及前题的平方和估计，
$$
\sum_k\|r_k\|^2\le2\max(1,(\gamma^*)^2/c)\|x_0-z\|^2 .
$$
对前 $N$ 项取平均给最好残差不超过 $\sqrt{2\max(1,(\gamma^*)^2/c)}\|x_0-z\|/\sqrt N$。固定 $\gamma$ 时，$T_\gamma$ 非扩张，故 $\|r_{k+1}\|=\|T_\gamma x_k-T_\gamma x_{k+1}\|\le\|r_k\|$；前 $N$ 项的最好残差界即 $\|r_{N-1}\|$ 的末项界；后继 $\|r_N\|$ 也不超过它。再由非增平方项可和知 $N\|r_N\|^2\to0$（后半段的尾和控制 $N$ 倍末项），故末项 $o(N^{-1/2})$。

取 $A=0$、$Bx=(-x_2,x_1)$，则 $J_{\gamma A}=I$，$x_{k+1}=(I-\gamma B)x_k$。由 $B$ 等距且 $\langle x,Bx\rangle=0$ 得 $\|x_{k+1}\|^2=(1+\gamma^2)\|x_k\|^2$，因此固定 $\gamma>0$ 下 $\|x_N\|=(1+\gamma^2)^{N/2}\|x_0\|$，非零初值的范数趋于正无穷。该算子单调且 Lipschitz，但非余强制。另一方面因 $B^2=-I$，$(I+\gamma B)^{-1}=(I-\gamma B)/(1+\gamma^2)$，故相应隐式近端点迭代将范数逐步乘以 $(1+\gamma^2)^{-1/2}$，收敛于唯一零点零。这说明显式与隐式步骤的收敛条件不同。

</div>

## 第一百四十三章

<div data-mb-solution="ch143-ex01-answer" data-mb-for="ch143-ex01">

若 $J$ 为坚定非扩张映射，令 $r=Jx-Jy,h=x-y$，则 $\|r\|^2\le\langle r,h\rangle$。故反射映射值之差的平方范数 $\|2r-h\|^2=\|h\|^2+4\|r\|^2-4\langle r,h\rangle\le\|h\|^2$。两个非扩张反射映射的复合 $S$ 仍非扩张，取 $T=(I+S)/2$，凸组合的平方和恒等式
$$
\|Tx-Ty\|^2+\|(I-T)x-(I-T)y\|^2
=\tfrac12(\|x-y\|^2+\|Sx-Sy\|^2)\le\|x-y\|^2
$$
等价于坚定非扩张。对 $p=J_Az,q=J_B(2p-z)$，展开 $S=R_BR_A$ 得 $Sz=2q-2p+z$，所以 $Tz=z+q-p$。令 $a=(z-p)/\gamma,b=(2p-z-q)/\gamma$，由预解定义得 $a\in Ap,b\in Bq$。不动点条件等价于 $p=q$，此时 $b=-a$，$p$ 为原包含式的解且 $z=p+\gamma a$。反之，若 $a\in Ap,-a\in Bp$，则 $z=p+\gamma a$ 满足 $J_Az=p,J_B(2p-z)=J_B(p-\gamma a)=p$，为不动点。任一不动点唯一决定 $(p,a)$，指定原解与关系值对也唯一确定不动点；此对应为不动点与带关系值分解的原解之间的双射，而非与原解集的双射。

</div>

<div data-mb-solution="ch143-ex02-answer" data-mb-for="ch143-ex02">

记 $U=(1-\lambda/2)I+(\lambda/2)S$，$0<\lambda/2<1$，所以 $U$ 非扩张且具有与 $S$ 同样的固定点。对任意固定点 $\bar z$，展开凸组合平方范数得：
$$
\|Uz-\bar z\|^2=(1-\lambda/2)\|z-\bar z\|^2+
(\lambda/2)\|Sz-\bar z\|^2-(\lambda/2)(1-\lambda/2)\|z-Sz\|^2.
$$
由 $S$ 的非扩张性和 $z-Sz=2(p-q)$，即得
$$
\|z_{k+1}-\bar z\|^2+\lambda(2-\lambda)\|p_k-q_k\|^2\le\|z_k-\bar z\|^2.
$$
对指标零至 $N-1$ 求和，利用望远镜求和并舍去非负的末项距离平方，得 $\lambda(2-\lambda)\sum_{k<N}\|p_k-q_k\|^2\le\|z_0-\bar z\|^2$。令 $N$ 趋于无穷，得残差平方可和，故残差趋于零；由距离单调非增知 $z_k$ 有界。又 $z_{k+1}=Uz_k$ 及 $U$ 的非扩张性得 $\|z_{k+2}-z_{k+1}\|\le\|z_{k+1}-z_k\|$，两端除以正参数 $\lambda$ 得 $\|p_k-q_k\|$ 不增。所以 $N\|p_{N-1}-q_{N-1}\|^2\le\sum_{k<N}\|p_k-q_k\|^2$，取平方根得 $\|p_{N-1}-q_{N-1}\|\le\|z_0-\bar z\|/\sqrt{\lambda(2-\lambda)N}$。

</div>

<div data-mb-solution="ch143-ex03-answer" data-mb-for="ch143-ex03">

序列有界，任意弱收敛子列 $z_{k_j}\rightharpoonup u$ 满足 $z_{k_j}-Sz_{k_j}=2(p_{k_j}-q_{k_j})\to0$。由有界性，
$$
\|z_{k_j}-Su\|^2=\|Sz_{k_j}-Su\|^2+o(1)\le\|z_{k_j}-u\|^2+o(1).
$$
展开两端范数平方并相减得 $\|u-Su\|^2+2\langle z_{k_j}-u,u-Su\rangle$，混合项由弱收敛性趋于零，所以 $Su=u$。由此所有弱子列极限都是固定点。若有两个 $u,v$，由 Fejér 单调性，距离平方差 $\|z_k-u\|^2-\|z_k-v\|^2$ 有实数极限。展开为 $2\langle z_k,v-u\rangle+\|u\|^2-\|v\|^2$，沿弱收敛于 $u$ 的子列，极限为 $-\|u-v\|^2$，沿弱收敛于 $v$ 的子列，极限为 $+\|u-v\|^2$，两个子列极限相等，故 $u=v$。有界序列至少有一个弱收敛子列。若全序列不弱收敛到唯一弱子列极限 $u$，存在一个连续线性泛函及正的偏差下界，使某子列的泛函值与在 $u$ 处的值始终相差至少该正数。再取弱收敛子列，其弱极限必为 $u$，矛盾。因此 $z_k\rightharpoonup z_*$，且 $z_*$ 为固定点。

</div>

<div data-mb-solution="ch143-ex04-answer" data-mb-for="ch143-ex04">

若极大单调关系 $C$ 的图点 $(u_j,v_j)$ 弱收敛到 $(u,v)$ 且 $\limsup\langle u_j,v_j\rangle\le\langle u,v\rangle$，取任一 $(s,t)\in\operatorname{gra}C$，由单调性得
$$
0\le\langle u_j-s,v_j-t\rangle
=\langle u_j,v_j\rangle-\langle u_j,t\rangle-\langle s,v_j\rangle+\langle s,t\rangle .
$$
对右端取上极限，剩余内积项由弱收敛性具有相应极限，故结合假设得 $0\le\langle u-s,v-t\rangle$。由极大性 $(u,v)\in\operatorname{gra}C$。取积空间 $H^2$ 的通常积内积，$A\times B$ 由各分量单调性相加为单调关系；对任意 $(u,v)\in H^2$，分别取 $x=J_Au,y=J_Bv$，即有 $(u,v)\in(x,y)+\gamma(A\times B)(x,y)$，故满射并由 Minty 定理知极大单调。

取对应任意弱子列极限的子列 $p_{k_j}\rightharpoonup p$（由预解非扩张性知有界），由残差强收敛于零及 $z_k\rightharpoonup z_*$，有 $q_{k_j}\rightharpoonup p,a_{k_j}\rightharpoonup a=(z_*-p)/\gamma,b_{k_j}\rightharpoonup-a$。图点在积关系中，且
$$
\langle p_k,a_k\rangle+\langle q_k,b_k\rangle
=\langle p_k-q_k,a_k\rangle+\langle q_k,a_k+b_k\rangle\to0
$$
（两类残差强收敛于零，其余有界），等于弱极限的配对和 $\langle p,a\rangle+\langle p,-a\rangle=0$。故上述图闭性准则推出 $a\in Ap,-a\in Bp$。由 $z_*=p+\gamma a$ 得 $p=J_Az_*$。有界序列 $p_k$ 的弱子列极限因而唯一，故整个序列弱收敛于 $p_*$，$q_k-p_k\to0$ 保证第二影子序列具有相同的弱极限。

</div>

<div data-mb-solution="ch143-ex05-answer" data-mb-for="ch143-ex05">

若 $A$ 为 $\mu$-强单调，原包含式的两个解 $p,p'$ 的相应关系值分解 $(a,-a),(a',-a')$ 满足 $0=\langle p-p',a-a'\rangle+\langle p-p',-a+a'\rangle\ge\mu\|p-p'\|^2$，故原包含式的解唯一。取不动点 $z_*$ 对应 $(p_*,a_*,-a_*)$，则
$$
\mu\|p_k-p_*\|^2
\le\langle p_k-p_*,a_k-a_*\rangle+\langle q_k-p_*,b_k+a_*\rangle
=\langle p_k-q_k,a_k-a_*\rangle+\langle q_k-p_*,a_k+b_k\rangle .
$$
右端由残差趋零及其余因子有界而趋于零，于是 $p_k\to p_*$。$q_k-p_k\to0$ 又得 $q_k\to p_*$。若 $B$ 强单调，则同一右端控制 $\mu\|q_k-p_*\|^2$，先得到 $q_k$ 强收敛再得 $p_k$。由于 $z_k=p_k+\gamma a_k$，影子强收敛只确定对应原变量的分量，关系值 $a_k$ 仅已知弱收敛，不能由这一步断言主变量强收敛。

</div>

## 第一百四十四章

<div data-mb-solution="ch144-ex01-answer" data-mb-for="ch144-ex01">

在 $\mathcal H=H^m$ 定义加权内积，$X=(x_i)$ 的加权平均 $z=\sum_i\omega_i x_i$，对任意 $(u,\ldots,u)\in D$ 有
$$
\left\langle X-(z,\ldots,z),(u,\ldots,u)\right\rangle_\omega
=\left\langle\sum_i\omega_ix_i-z,u\right\rangle=0 .
$$
由正交性得 $P_DX=(z,\ldots,z)$，并有 $D^\perp_\omega=\{Y:\sum_i\omega_i y_i=0\}$。因 $D$ 为闭线性子空间，在 $X\in D$ 时对任意 $W\in D$ 代入法锥不等式的 $X\pm W$ 可知 $N_D(X)=D^\perp_\omega$；域外为空。任意两个图点的单调性配对为零，故单调；对任意 $X$，有 $X=P_DX+\gamma[(X-P_DX)/\gamma]$ 且括号内向量属于 $N_D(P_DX)$，故 $I+\gamma N_D$ 满射、$J_{\gamma N_D}=P_D$，由 Minty 定理得极大单调性。对 $\mathcal A=(\omega_i^{-1}A_i)_i$，取 $a_i\in A_ix_i,b_i\in A_iy_i$，图点的加权配对为 $\sum_i\omega_i\langle x_i-y_i,(a_i-b_i)/\omega_i\rangle=\sum_i\langle x_i-y_i,a_i-b_i\rangle\ge0$。对任意输入 $U=(u_i)_i$，取 $x_i=J_{(\gamma/\omega_i)A_i}u_i$ 即有 $U\in X+\gamma\mathcal A(X)$，故积关系满足 Minty 满射判据，且预解逐坐标为 $J_{(\gamma/\omega_i)A_i}$。

</div>

<div data-mb-solution="ch144-ex02-answer" data-mb-for="ch144-ex02">

若积空间包含式 $0\in N_D(X)+\mathcal A(X)$ 成立，必有 $X=(u,\ldots,u)$ 且存在 $b_i\in\omega_i^{-1}A_i u$、$(-b_i)_i\in D^\perp_\omega$。取 $a_i=\omega_i b_i\in A_i u$，正交条件是 $\sum_i a_i=0$，故原包含成立。反之，若原包含有分解 $a_i\in A_i u,\sum_i a_i=0$，则 $(a_i/\omega_i)_i\in\mathcal A(X)$，其相反向量正交于 $D$，因此积问题成立。若省去 $\omega_i^{-1}$，则原来积关系的 $b_i$ 为 $A_i u$ 的元素，而正交条件仍为 $\sum_i\omega_i b_i=0$，等价于 $0\in\sum_i\omega_i A_i u$。不等权重时一般改变问题；等权时总和整体乘同一正常数，因而保持解集不变。

</div>

<div data-mb-solution="ch144-ex03-answer" data-mb-for="ch144-ex03">

由第143章的分裂公式，第一预解为 $P_DX_k=(z_k,\ldots,z_k)$，其中 $z_k=\sum_i\omega_i x_{i,k}$；第二预解的各坐标为 $q_{i,k}=J_{(\gamma/\omega_i)A_i}(2z_k-x_{i,k})$，松弛迭代为 $x_{i,k+1}=x_{i,k}+\lambda(q_{i,k}-z_k)$。由预解定义
$$
a_{i,k}=(\omega_i/\gamma)(2z_k-x_{i,k}-q_{i,k})\in A_iq_{i,k}.
$$
加权平均关系得 $\sum_i a_{i,k}=(z_k-\sum_i\omega_i q_{i,k})/\gamma$。记 $\rho_k^2=\sum_i\omega_i\|q_{i,k}-z_k\|^2$，则由加权 Cauchy–Schwarz 不等式得 $\|\sum_i a_{i,k}\|\le\rho_k/\gamma$，由各平方项的非负性得 $\|q_{i,k}-z_k\|\le\rho_k/\sqrt{\omega_i}$。第143章在加权 Hilbert 范数下末项残差界为 $\rho_{N-1}\le\|X_0-X_*\|_\omega/\sqrt{\lambda(2-\lambda)N}$。

固定点满足 $q_i=z=u_*$，故 $a_i=(\omega_i/\gamma)(u_*-x_{i,*})\in A_i u_*$ 且 $\sum_i a_i=0$。若给定任一可行分解，则 $x_{i,*}=u_*-\gamma a_i/\omega_i$ 的平均为 $u_*$，由预解定义其第二影子的各坐标均为 $u_*$，故得到固定点。有限迭代步所得到的分解由各 $q_{i,k}$ 处的关系值组成；一般不能将其视为公共点 $z_k$ 的关系值。

</div>

<div data-mb-solution="ch144-ex04-answer" data-mb-for="ch144-ex04">

若 $A_j$ 为 $\mu$-强单调，任意两个原包含式的解及其分解 $(u,a_i)$、$(v,b_i)$ 满足
$$
\mu\|u-v\|^2\le\sum_i\langle u-v,a_i-b_i\rangle
=\langle u-v,\sum_i(a_i-b_i)\rangle=0,
$$
故解唯一。记不动点对应的 $u_*,a_i^*$，将第 $j$ 个强单调不等式及其余单调不等式相加：
$$
\mu\|q_{j,k}-u_*\|^2
\le\sum_i\langle q_{i,k}-u_*,a_{i,k}-a_i^*\rangle
=\sum_i\langle q_{i,k}-z_k,a_{i,k}-a_i^*\rangle+
\left\langle z_k-u_*,\sum_i a_{i,k}\right\rangle .
$$
因 $\sum_i a_i^*=0$ 得到后一等式。迭代变量有界（非扩张预解作用于有界主变量），关系值也由其公式有界；第三题的两类残差趋零，右端趋于零，故 $q_{j,k}\to u_*$。而所有 $\|q_{i,k}-z_k\|\to0$，先得到 $z_k\to u_*$，再有每个 $q_{i,k}\to u_*$。此论证仅要求一个分量强单调，积关系沿其他分量方向的单调配对可能为零，并不必强单调；利用一致性残差可从一分量的强收敛性推出公共变量的强收敛性。

</div>

<div data-mb-solution="ch144-ex05-answer" data-mb-for="ch144-ex05">

由 $A_1u=u$、$A_2u=2(u-3)$，原包含式等价于 $3u-6=0$，故 $u_*=2$，相应关系值为 $a_1=2,a_2=-2$，且和为零。由不动点公式（$\gamma=1$），$x_{1,*}=2-2/(1/3)=-4$，$x_{2,*}=2-(-2)/(2/3)=5$，加权平均 $z_*=(-4)/3+10/3=2$。两个预解参数分别为 $3,3/2$。解 $r=x+3A_1x=4x$ 及 $r=x+(3/2)A_2x=4x-9$，得 $J_{3A_1}r=r/4$、$J_{(3/2)A_2}r=(r+9)/4$。对应输入 $2z_*-x_{1,*}=8$、$2z_*-x_{2,*}=-1$，两输出均为2，故任意固定松弛参数 $0<\lambda<2$ 下均不更新。若省略缩放，所得包含式为 $(1/3)u+(4/3)(u-3)=0$，唯一解为 $12/5\ne2$；对应优化目标 $(1/3)f_1+(2/3)f_2$ 并非原目标 $f_1+f_2$ 的共同正常数倍，故原问题被改变。

</div>

## 第一百四十五章

<div data-mb-solution="ch145-ex01-answer" data-mb-for="ch145-ex01">

设对参数 $\lambda_0>0$ 满足强预解收敛。对任意 $(p,a)\in\operatorname{gra}A$，令 $z=p+\lambda_0a$，则 $p=J_{\lambda_0}z$。取 $p_j=J_{j,\lambda_0}z$、$a_j=(z-p_j)/\lambda_0$，由预解定义 $a_j\in A_jp_j$，且 $p_j\to p$、$a_j\to a$ 强收敛，故图点具有强恢复性质。反之，设图点强恢复，对任意固定 $\lambda>0,z$ 取 $p=J_\lambda z,a=(z-p)/\lambda$。由恢复点得 $z_j=p_j+\lambda a_j\to z$ 且 $J_{j,\lambda}z_j=p_j$。由非扩张性，
$$
\|J_{j,\lambda}z-J_\lambda z\|\le\|z-z_j\|+\|p_j-p\|\to0 .
$$
故对所有正参数均有强预解收敛，显然蕴涵某个正参数上的收敛，三条件等价。若输入随指标 $j$ 强收敛，即 $v_j\to v$，由同一非扩张估计得 $\|J_{j,\lambda}v_j-J_\lambda v\|\le\|v_j-v\|+\|J_{j,\lambda}v-J_\lambda v\|\to0$。对固定参数 Yosida 近似因 $A_{j,\lambda}v_j=(v_j-J_{j,\lambda}v_j)/\lambda$ 亦强收敛于相应极限值。

</div>

<div data-mb-solution="ch145-ex02-answer" data-mb-for="ch145-ex02">

设 $(x_j,y_j)\in\operatorname{gra}A_j$ 两个分量分别弱收敛于 $(x,y)$，且 $\limsup\langle x_j,y_j\rangle\le\langle x,y\rangle$。对任一 $(p,a)\in\operatorname{gra}A$，由第一题取强恢复点 $(p_j,a_j)$。由单调性得
$$
0\le\langle x_j-p_j,y_j-a_j\rangle
=\langle x_j,y_j\rangle-\langle x_j,a_j\rangle-\langle p_j,y_j\rangle+\langle p_j,a_j\rangle .
$$
后三项收敛，因为强收敛的图恢复点与有界弱收敛序列的强弱内积配对收敛。两端取上极限并利用配对假设，得 $\langle x-p,y-a\rangle\ge0$。对任意图点均成立，由极大单调性得 $(x,y)\in\operatorname{gra}A$。例如若 $x_j\to x$ 强而 $y_j\rightharpoonup y$，则 $\langle x_j,y_j\rangle=\langle x,y_j\rangle+\langle x_j-x,y_j\rangle\to\langle x,y\rangle$（$y_j$ 有界），故配对条件成立；另一分量强收敛的情形同理。两个分量均弱收敛时内积一般不收敛。

</div>

<div data-mb-solution="ch145-ex03-answer" data-mb-for="ch145-ex03">

在 $\ell^2$ 中 $f(x)=\|x\|^4/4$ 是连续凸函数，由范数平方的微分可得 Fréchet 梯度 $\nabla f(x)=\|x\|^2x$，所以 $\partial f(x)=\{\|x\|^2x\}$，由第141章知该次微分为极大单调关系。令 $j\ge2$、$x_j=e_1+e_j$。标准基 $e_j\rightharpoonup0$，故 $x_j\rightharpoonup e_1$；又 $\|x_j\|^2=2$，所以 $y_j=Ax_j=2e_1+2e_j\rightharpoonup2e_1$。而 $A(e_1)=e_1$，极限点不属于原图。内积 $\langle x_j,y_j\rangle=4$，弱极限配对 $\langle e_1,2e_1\rangle=2$，不满足 $\limsup\langle x_j,y_j\rangle\le\langle x,y\rangle$。固定关系的强预解收敛成立，所以不满足的是两分量弱收敛情形的附加内积上极限条件，而非极大单调性。

</div>

<div data-mb-solution="ch145-ex04-answer" data-mb-for="ch145-ex04">

令 $z_j^{k+1}=J_{j,\lambda}z_j^k,z^{k+1}=J_\lambda z^k$，固定 $\lambda>0$。由非扩张性，
$$
\|z_j^{k+1}-z^{k+1}\|
\le\|J_{j,\lambda}z_j^k-J_{j,\lambda}z^k\|+\|J_{j,\lambda}z^k-J_\lambda z^k\|
\le\|z_j^k-z^k\|+\|J_{j,\lambda}z^k-J_\lambda z^k\|.
$$
递推得 $\|z_j^k-z^k\|\le\|z_j^0-z^0\|+\sum_{i=0}^{k-1}\|J_{j,\lambda}z^i-J_\lambda z^i\|$，对固定 $i$ 每项趋于零，且初始误差趋于零，故对固定有限的 $k$ 强收敛。若步数 $k=k(j)\to\infty$，求和项数随 $j$ 增加，不能仅由逐点收敛断言求和误差趋于零。例如：在实线取 $A_j u=1/j$ 的常值单调关系、$A=0$，预解 $J_{j,\lambda}z=z-\lambda/j$ 强收敛于恒等映射。取初值为零，则固定步误差 $k\lambda/j\to0$，但取 $k=j$ 时近似迭代为 $-\lambda$，而原迭代仍为零。因此固定步的结论不能无条件推广至步数与指标同时趋于无穷的联合极限。

</div>

<div data-mb-solution="ch145-ex05-answer" data-mb-for="ch145-ex05">

令 $p=J_{j,\lambda}z,q=J_{j,\lambda}w$，相应关系值为 $a=(z-p)/\lambda,b=(w-q)/\lambda$。由 $\mu$-强单调性，
$$
\langle p-q,z-w\rangle=\|p-q\|^2+\lambda\langle p-q,a-b\rangle
\ge(1+\lambda\mu)\|p-q\|^2.
$$
由 Cauchy–Schwarz，$(1+\lambda\mu)\|p-q\|^2\le\|p-q\|\|z-w\|$；当 $p\ne q$ 时除以 $\|p-q\|$ 得 $\|p-q\|\le q_\lambda\|z-w\|$，当 $p=q$ 时估计亦成立，其中 $q_\lambda=(1+\lambda\mu)^{-1}<1$。因各预解定义在完备 Hilbert 空间上，Banach 压缩映射原理保证每个预解有唯一不动点 $u_j$，即原关系的唯一零点。对任意极限图点 $(p,a),(q,b)$，选取各自强恢复图点并传递强单调不等式，可知 $A$ 也为 $\mu$-强单调；或者直接对固定输入 $z,w$ 的距离估计取极限，得到原预解 $J_\lambda$ 同样具有压缩常数 $q_\lambda$。故原关系有唯一零点 $u$。比较两个不动点得
$$
\|u_j-u\|\le q_\lambda\|u_j-u\|+\|J_{j,\lambda}u-J_\lambda u\|,
$$
除以 $1-q_\lambda>0$ 得定量收敛估计。反例 $A_jx=x/j-1/\sqrt j$ 的预解为 $(z+\lambda/\sqrt j)/(1+\lambda/j)$，逐点收敛于 $z$，故极限关系为 $A=0$；而 $A_j$ 的唯一零点满足 $x/j=1/\sqrt j$，即 $\sqrt j$。该零点序列发散，且强单调常数为 $1/j\downarrow0$，不满足一致强单调假设。虽极限关系的每一点均为零点，近似关系的零点仍可趋于无穷。

</div>

## 第一百四十六章

<div data-mb-solution="ch146-ex01-answer" data-mb-for="ch146-ex01">

固定 $z\in H$、$\lambda>0$，令 $F_j(x)=f_j(x)+\|x-z\|^2/(2\lambda)$，近端点为其极小点 $p_j$。由 $f$ 适当，存在 $y$ 使 $f(y)<\infty$；Mosco 强恢复给 $y_j\to y$ 且 $f_j(y_j)\to f(y)$，所以 $F_j(p_j)\le F_j(y_j)\le M$ 对充分大 $j$。若 $p_j$ 不有界，沿子列有 $\|p_j\|\to\infty$，从而
$$
f_j(p_j)\le M-\|p_j-z\|^2/(2\lambda).
$$
在该子列上令 $t_j=1/\|p_j-y_j\|$（当指标 $j$ 充分大时介于零与一之间），$q_j=(1-t_j)y_j+t_jp_j$，则 $\|q_j-y_j\|=1$，故 $q_j$ 有界。由凸性得
$$
f_j(q_j)\le (1-t_j)f_j(y_j)+t_j M-
\frac{\|p_j-z\|^2}{2\lambda\|p_j-y_j\|}\to-\infty.
$$
因为 $y_j,z$ 有界，末项商的数量级为 $\|p_j\|$。提取 $q_j$ 的弱收敛子列，其极限为 $q$，由 Mosco 子列弱下界条件得 $f(q)\le\liminf f_j(q_j)=-\infty$，与正常性矛盾。故近端点有界。证明仅使用单点恢复序列、二次惩罚项及凸性，无须要求 $f_j$ 共享统一仿射下界。

</div>

<div data-mb-solution="ch146-ex02-answer" data-mb-for="ch146-ex02">

设 $F=f+\|\cdot-z\|^2/(2\lambda)$、$p=\arg\min F$。对 $p$ 取强恢复序列 $v_j$，则 $F_j(v_j)\to F(p)$，由极小性得 $\limsup_jF_j(p_j)\le F(p)<+\infty$。由第一题知 $p_j$ 有界；设 $L=\liminf_jF_j(p_j)$，取使极小值趋于 $L$ 的子列，再提取 $p_j\rightharpoonup q$ 的子列。由 Mosco 弱下界，沿该子列 $\liminf f_j(p_j)\ge f(q)>-\infty$，且二次项非负弱下半连续，故其下极限可与前者相加，从而
$$
F(p)\le F(q)\le L=\liminf_jF_j(p_j)\le\limsup_jF_j(p_j)\le F(p).
$$
故极小值收敛于 $F(p)$，极小点由严格凸性唯一确定。进一步，，$F_j$ 为 $1/\lambda$ 强凸且 $p_j$ 为极小点，故 $F_j(v_j)\ge F_j(p_j)+\|v_j-p_j\|^2/(2\lambda)$。此式可对两点 $(p_j,v_j)$ 应用强凸性与极小性，除以线段参数再令参数趋零得到。两端的函数值均趋于 $F(p)$，故 $\|v_j-p_j\|\to0$，结合 $v_j\to p$ 得 $p_j\to p$ 强收敛。最后 $f_j(p_j)=F_j(p_j)-\|p_j-z\|^2/(2\lambda)\to F(p)-\|p-z\|^2/(2\lambda)=f(p)$。极小值正是包络值，故同时得到包络值收敛。

</div>

<div data-mb-solution="ch146-ex03-answer" data-mb-for="ch146-ex03">

令 $G_j=e_{\lambda_0}f_j,G=e_{\lambda_0}f$。由强近端收敛得 $\nabla G_j(z)=(z-P_{\lambda_0}f_j(z))/\lambda_0\to\nabla G(z)$ 强收敛，且梯度 Lipschitz 常数统一不超过 $1/\lambda_0$。于是对固定线段 $z_0+t(z-z_0)$，有 $\|\nabla G_j(z_0+t(z-z_0))\|\le\|\nabla G_j(z_0)\|+\|z-z_0\|/\lambda_0$，右侧一致有界。由沿线段的积分公式及支配收敛定理得
$$
G_j(z)-G_j(z_0)\to\int_0^1\langle\nabla G(z_0+t(z-z_0)),z-z_0\rangle dt=G(z)-G(z_0).
$$
结合 $G_j(z_0)\to G(z_0)$，得到包络在任意点的函数值收敛性。

对任一 $(p,a)\in\operatorname{gra}\partial f$，令 $z=p+\lambda_0a$，则 $p=P_{\lambda_0}f(z)$。取 $p_j=P_{\lambda_0}f_j(z),a_j=(z-p_j)/\lambda_0$，由近端最优性条件得 $a_j\in\partial f_j(p_j)$ 且 $p_j\to p,a_j\to a$ 均于范数收敛。又
$$
f_j(p_j)=G_j(z)-\|p_j-z\|^2/(2\lambda_0)
\to G(z)-\|p-z\|^2/(2\lambda_0)=f(p).
$$
因此得到每个次微分图点的带函数值强恢复性质。

</div>

<div data-mb-solution="ch146-ex04-answer" data-mb-for="ch146-ex04">

由近端极小化定义 $e_\lambda f(x)$ 随 $\lambda\downarrow0$ 单调不减且 $\le f(x)$（当后者有限时）。若该极限有限，记共同上界 $M$。取连续仿射下界 $f(y)\ge\langle b,y\rangle+c$。对 $p_\lambda=P_\lambda f(x)$，令 $r_\lambda=\|p_\lambda-x\|$，则
$$
M\ge e_\lambda f(x)\ge\langle b,x\rangle+c-\|b\|r_\lambda+r_\lambda^2/(2\lambda).
$$
利用 $\|b\|r_\lambda\le r_\lambda^2/(4\lambda)+\lambda\|b\|^2$（由平方非负性），得 $r_\lambda^2\le4\lambda(M-\langle b,x\rangle-c+\lambda\|b\|^2)$，故 $p_\lambda\to x$。由下半连续性得 $\liminf e_\lambda f(x)\ge f(x)$，若 $f(x)=+\infty$ 则与有限极限假设矛盾。因此 $e_\lambda f(x)\uparrow f(x)$ 对任意点成立；在函数值有限时 $f(p_\lambda)\le e_\lambda f(x)\le f(x)$，再由下半连续性得 $f(p_\lambda)\to f(x)$。由 $a_\lambda=(x-p_\lambda)/\lambda\in\partial f(p_\lambda)$，相应的次微分支撑值
$$
f(p_\lambda)+\langle a_\lambda,x-p_\lambda\rangle
=e_\lambda f(x)+\|x-p_\lambda\|^2/(2\lambda)\ge e_\lambda f(x).
$$
各次微分仿射支撑值均 $\le f(x)$，故取上确界并令 $\lambda\downarrow0$ 证明支撑公式。

在第3节带函数值恢复假设下，若 $x_j\rightharpoonup x$，任取图点 $(p,a)$ 及强恢复 $(p_j,a_j)$，由次微分不等式得 $f_j(x_j)\ge f_j(p_j)+\langle a_j,x_j-p_j\rangle$。右侧趋于 $f(p)+\langle a,x-p\rangle$，强弱内积配对由弱收敛序列的有界性保证。对所有支撑值取上确界，就得 $\liminf f_j(x_j)\ge f(x)$。若 $f(x)<\infty$，取 $\lambda_k\downarrow0$，$p^k=P_{\lambda_k}f(x)\to x$、$f(p^k)\to f(x)$，并对每个图点 $(p^k,(x-p^k)/\lambda_k)$ 取带函数值的强恢复点 $(p_j^k,a_j^k)$。递归选取严格递增的指标序列 $J_k$，保证 $j\ge J_k$ 时 $\|p_j^k-p^k\|\le1/k$、$|f_j(p_j^k)-f(p^k)|\le1/k$。令 $x_j=p_j^k$ 在 $J_k\le j<J_{k+1}$，则随 $j\to\infty$，$k$ 也趋无穷，由三角不等式得 $x_j\to x,f_j(x_j)\to f(x)$。若 $f(x)=+\infty$，常值序列满足恢复条件。故 Mosco 两条件均成立。

</div>

<div data-mb-solution="ch146-ex05-answer" data-mb-for="ch146-ex05">

若 $f_j=f+j$，每个近端极小点因添加常数保持不变，预解收敛成立，但 $e_\lambda f_j(z)=e_\lambda f(z)+j$ 不收敛。取 $f(x)<\infty$ 的点，对任何 $x_j\to x$，由下半连续性得 $\liminf f(x_j)\ge f(x)>-\infty$，故 $f_j(x_j)\to+\infty$，故不满足 $f$ 的强恢复条件。可见需要归一化条件。

在实直线上取 $f_j(x)=j x^2/2$，设 $f=\iota_{\{0\}}$。若 $x_j\rightharpoonup x$，在一维空间等价于范数收敛。$x\ne0$ 时当指标 $j$ 充分大时， 有 $|x_j|\ge|x|/2$，故 $f_j(x_j)\to+\infty=f(x)$；$x=0$ 时 $f_j\ge0=f(0)$。对 $x=0$ 取 $x_j=0$ 即得恢复序列，$x\ne0$ 时恢复条件自动成立。所以 Mosco 收敛到 $f$。对二次极小化目标求导得
$$
P_\lambda f_j(z)=z/(1+\lambda j),\qquad
e_\lambda f_j(z)=\frac{j z^2}{2(1+\lambda j)}.
$$
两者分别收敛于零及 $z^2/(2\lambda)$，正是 $P_\lambda f(z)=0$、$e_\lambda f(z)=z^2/(2\lambda)$。这验证了有效定义域为单点的情形及相应包络值的收敛性。

</div>

## 第一百四十七章

<div data-mb-solution="ch147-ex01-answer" data-mb-for="ch147-ex01">

$A_\lambda$ 全局 $1/\lambda$-Lipschitz，在长度小于 $\lambda$ 的区间以连续函数空间的积分映射 $u\mapsto x-\int_0^\cdot A_\lambda u$ 应用 Banach 压缩映射原理取得唯一解，再以端点为下一初值逐段接续，得到任意有限正向时间上的 $C^1$ 解。由自治性与解的唯一性得 $S_\lambda(t+s)=S_\lambda(t)S_\lambda(s)$。对两个初值的解差平方范数求导，
$$
\frac12\frac d{dt}\|S_\lambda(t)x-S_\lambda(t)y\|^2
=-\langle S_\lambda(t)x-S_\lambda(t)y,A_\lambda S_\lambda(t)x-A_\lambda S_\lambda(t)y\rangle\le0
$$
由 $A_\lambda$ 的单调性得收缩性。再应用半群律，
$$
\|S_\lambda(t+h)x-S_\lambda(t)x\|
=\|S_\lambda(t)S_\lambda(h)x-S_\lambda(t)x\|\le\|S_\lambda(h)x-x\|.
$$
两端除以 正数 $h$ 并令其趋零，两端取极限，得到 $\|A_\lambda S_\lambda(t)x\|\le\|A_\lambda x\|$。若 $x\in D(A),a\in Ax$，原单调关系的两个图点 $(x,a)$ 与 $(x-\lambda A_\lambda x,A_\lambda x)$ 应用单调性得 $\langle A_\lambda x-a,-\lambda A_\lambda x\rangle\ge0$，即 $\|A_\lambda x\|^2\le\langle a,A_\lambda x\rangle\le\|a\|\|A_\lambda x\|$，因此 $\|A_\lambda S_\lambda(t)x\|\le\|a\|$。该估计对任意非负时间及任意正参数成立；无需限定 $a$ 为最小范数元。

</div>

<div data-mb-solution="ch147-ex02-answer" data-mb-for="ch147-ex02">

固定 $x\in D(A)$ 并取 $a\in Ax$，令 $M=\|a\|$，记 $u_\lambda,u_\mu,p=A_\lambda u_\lambda,q=A_\mu u_\mu$。图点 $(u_\lambda-\lambda p,p),(u_\mu-\mu q,q)$ 的单调性得
$$
\langle p-q,u_\lambda-u_\mu\rangle
\ge\lambda\|p\|^2+\mu\|q\|^2-(\lambda+\mu)\langle p,q\rangle
\ge-(\lambda+\mu)M^2.
$$
由 $u_\lambda'=-p,u_\mu'=-q$，故差的平方范数导数的一半不超过 $(\lambda+\mu)M^2$。由初值相同，积分得 $\|u_\lambda(t)-u_\mu(t)\|^2\le2t(\lambda+\mu)M^2$。对 $t\in[0,T]$ 上界一致趋于零，所以轨道族在完备的连续函数空间中构成 Cauchy 族，存在连续极限 $S(t)x$；令 $\mu\to0$ 得 $\|S_\lambda(t)x-S(t)x\|\le M\sqrt{2t\lambda}$。又各轨道关于时间均为 $M$-Lipschitz，极限同样；$J_\lambda u_\lambda(t)\in D(A)$ 且与 $u_\lambda(t)$ 的距离不超过 $\lambda M$，故每个极限值属于定义域闭包。

</div>

<div data-mb-solution="ch147-ex03-answer" data-mb-for="ch147-ex03">

固定 $T>0$，$p_j=A_{\lambda_j}u_{\lambda_j}$ 在 $L^2(0,T;H)$ 中一致有界，提取弱收敛子列，记其极限为 $p$。对每个 $t\in[0,T]$，有 $u_{\lambda_j}(t)=x-\int_0^t p_j(s)ds$，由于 $L^2(0,T;H)\to H$ 的 Bochner 积分算子具有范数上界 $\sqrt t$，右端弱收敛于 $x-\int_0^t p(s)ds$，且左端一致范数收敛至 $u(t)$，故 $u(t)=x-\int_0^t p(s)ds$，从而 $u'=-p$ 几乎处处。集合 $\{v\in L^2(0,T;H):\|v(t)\|\le M\text{ a.e.}\}$ 为凸集且范数闭（强收敛序列可抽取几乎处处强收敛子列，即得闭性），从而弱闭。故 $p$ 满足相同的几乎处处速度范数上界。

令 $v_j=u_{\lambda_j}-\lambda_j p_j$，它强收敛于 $u$，且 $p_j\in A v_j$。取
$$
z=J_1(u+p),\qquad b=u+p-z\in A z .
$$
作为时间函数，$z,b$ 均强可测，因为 $J_1$ 为连续映射，且 $\|J_1w\|\le\|w\|+\|J_1 0\|$ 与时间区间长度有限保证 $z,b\in L^2(0,T;H)$。对每个 $j$，几乎处处的图单调性给 $\int_0^T\langle v_j-z,p_j-b\rangle\ge0$。由第2题的轨道一致收敛、$\lambda_jp_j\to0$ 于 $L^2$ 及 $p_j\rightharpoonup p$，得到 $0\le\int_0^T\langle u-z,p-b\rangle=-\int_0^T\|u-z\|^2$，其中使用 $p-b=z-u$。故 $u=z$ 且 $p=b\in Au$ 几乎处处，结合积分式知 $u$ 为具有初值 $x$ 的局部绝对连续强解。若 $u,v$ 为任意两条强解，则平方差导数几乎处处为 $-2\langle u-v,(-u')-(-v')\rangle\le0$，故由绝对连续性积分得收缩性，同初值时距离恒为零，从而解唯一。

</div>

<div data-mb-solution="ch147-ex04-answer" data-mb-for="ch147-ex04">

对 $x\in\overline{D(A)}$，取 $x_m\in D(A)$ 强收敛于 $x$。两正则化轨道之差具有一致估计
$$
\|S_\lambda(t)x-S_\mu(t)x\|\le2\|x-x_m\|+\|S_\lambda(t)x_m-S_\mu(t)x_m\|.
$$
先取充分大的 $m$，再利用定义域初值对应轨道的一致 Cauchy 性，得在任意 $[0,T]$ 上的范数一致极限 $S(t)x$。收缩性在极限下保持，$S(0)=I$，并由 $S(t)x_m\in\overline{D(A)}$ 及闭性知 $S(t)x$ 也在定义域闭包。半群律由
$$
\|S_\lambda(t+s)x-S(t)S(s)x\|
\le \|S_\lambda(s)x-S(s)x\|+\|S_\lambda(t)S(s)x-S(t)S(s)x\|\to0
$$
得到，由于 $S_\lambda$ 在全空间收缩、$S(s)x$ 属于极限关系定义域的闭包。若 $A$ 是 $\alpha$-强单调，强解的平方距离导数不超过 $-2\alpha\|u-v\|^2$。两端乘以积分因子 $e^{2\alpha t}$ 并积分即得 $\|S(t)x-S(t)y\|\le e^{-\alpha t}\|x-y\|$ 对定义域内的初值成立；由稠密性及收缩性延拓至定义域闭包。无须预先假设定义域闭包初值的速度界。

</div>

<div data-mb-solution="ch147-ex05-answer" data-mb-for="ch147-ex05">

计算 $J_\lambda z$ 等价于求解 $z-y\in\lambda\partial|y|$。若 $z>\lambda$，$y=z-\lambda>0$；若 $z<-\lambda$，$y=z+\lambda<0$；若 $|z|\le\lambda$，$y=0$。故
$$
J_\lambda z=\operatorname{sgn}z\max(|z|-\lambda,0),\qquad
A_\lambda z=\operatorname{sgn}z\min(1,|z|/\lambda).
$$
对 $x\ge0$，若 $x\ge\lambda$，在 $0\le t\le x-\lambda$ 时解为 $u_\lambda(t)=x-t$；随后由 $u_\lambda'=-u_\lambda/\lambda$ 及连接点初值 $\lambda$ 得 $u_\lambda(t)=\lambda e^{-(t-x+\lambda)/\lambda}$。若 $0\le x<\lambda$，则全程为 $u_\lambda(t)=xe^{-t/\lambda}$。两个公式由正则化方程直接验证，在连接点处函数与导数均相同；负初值由奇性得到。与 $\max(x-t,0)$ 比较，在线性阶段误差为零，而进入 $[0,\lambda]$ 后两轨道始终在该区间，故非负初值的全时间误差不超过 $\lambda$；负初值同理。因此全时间一致极限为 $S(t)x=\operatorname{sgn}(x)\max(|x|-t,0)$。零点之前速度为初值符号的相反数，达到零点以后恒为零，故满足原包含式几乎处处；由唯一性知为原半群轨道。

</div>

## 第一百四十八章

<div data-mb-solution="ch148-ex01-answer" data-mb-for="ch148-ex01">

$x_{k+1}=J_hx_k$ 等价于 $a_{k+1}=(x_k-x_{k+1})/h\in A x_{k+1}$。取 $a_0\in Ax$ 后，对任意两个相邻图点使用单调性得
$$
0\le\langle x_{k+1}-x_k,a_{k+1}-a_k\rangle=-h(\|a_{k+1}\|^2-\langle a_{k+1},a_k\rangle).
$$
若 $a_{k+1}\ne0$，应用 Cauchy–Schwarz 不等式并除以其范数，得 $\|a_{k+1}\|\le\|a_k\|$；为零时不等式平凡成立。由归纳知各项均不超过 $M=\|a_0\|$。插值 $U_h(t)=x_k-(t-kh)a_{k+1}$ 对 $t\in[kh,(k+1)h]$，因 $x_{k+1}=x_k-ha_{k+1}$，有
$$
U_h(t)-x_{k+1}=((k+1)h-t)a_{k+1}.
$$
故 $\|U_h-\overline U_h\|\le hM$（右端插值 $\overline U_h=x_{k+1}$），导数 $U_h'=-P_h$ 几乎处处且 $P_h=a_{k+1}\in A\overline U_h$。关于时间的全局 Lipschitz 常数至多 $M$。注意 $P_h$ 不一定属于 $A U_h(t)$，单调性应对误差受控的图点插值使用。

</div>

<div data-mb-solution="ch148-ex02-answer" data-mb-for="ch148-ex02">

记连续演化强解 $u=S(t)x$、$p=-u'\in Au$ 几乎处处，$\|p\|\le M$；离散图插值满足 $P_h\in A\overline U_h,\ \|P_h\|\le M$。对平方距离求导并应用图单调性得，
$$
\begin{aligned}
\tfrac12(\|U_h-u\|^2)'&=-\langle\overline U_h-u,P_h-p\rangle-\langle U_h-\overline U_h,P_h-p\rangle\\
&\le hM(2M)=2hM^2.
\end{aligned}
$$
由初值相同，积分得 $\|U_h(t)-u(t)\|\le2M\sqrt{ht}$。取 $h=t/n$，$t$ 是网格终点，线性插值恰为 $(J_{t/n})^nx$，误差 $\le2Mt/\sqrt n$，在 $t\in[0,T]$ 上一致趋于零。定义域闭包内的初值 $x$ 取定义域内的初值 $x_m\to x$，由两个映射的收缩性，
$$
\|(J_{t/n})^nx-S(t)x\|\le2\|x-x_m\|+2\|a_m\|t/\sqrt n,\quad a_m\in Ax_m .
$$
先取充分大的 $m$，再取充分大的 $n$，得到定义域闭包初值对应轨道的时间一致收敛。固定步长插值亦对初值收缩，所以同一稠密性论证将插值轨道的收敛性推广至定义域闭包内的初值；但如果没有初点的图值界，不能保持上述 $M$ 常数。

</div>

<div data-mb-solution="ch148-ex03-answer" data-mb-for="ch148-ex03">

先设 $x\in D(A)$、取 $a\in Ax$。定义 $y_j=J_1^j(x+a)$、$b_j=x+a-y_j\in A_j y_j$。由强预解收敛及 $J_1(x+a)=x$ 得 $y_j\to x,b_j\to a$，因此可取一致上界 $M_0$ 控制所有 $\|b_j\|$ 和 $\|a\|$。固定步长 $h$，若 $z_j\to z$，则
$$
\|J_h^j z_j-J_hz\|\le\|z_j-z\|+\|J_h^jz-J_hz\|\to0 .
$$
由归纳，有限个网格值 $(J_h^j)^k y_j$ 强收敛于 $(J_h)^k x$，故在 $[0,T]$ 上有限段线性插值 $U_h^j,U_h$ 一致收敛。由第二题的连续与离散轨道误差估计知两误差项之和按 $M_0$ 至多 $4M_0\sqrt{hT}$，于是 $\limsup_j\sup_{[0,T]}\|S_j(t)y_j-S(t)x\|\le4M_0\sqrt{hT}$；令 $h\downarrow0$ 得稳定性。再用收缩性比较给定初值 $x_j$，附加误差不超过 $\|x_j-y_j\|\to0$。

若 $x\in\overline{D(A)}$，取 $z_m\in D(A)$ 逼近该初值，选 $a_m\in A z_m$，定义 $y_j^{(m)}=J_1^j(z_m+a_m)$。对于固定 $m$，由上述论证知 $S_j(\cdot)y_j^{(m)}\to S(\cdot)z_m$ 一致。由两半群的收缩性分别比较 $x_j$ 与 $y_j^{(m)}$、$z_m$ 与 $x$，取 $j\to\infty$ 的上极限至多 $2\|z_m-x\|$，令 $m\to\infty$ 即得结论。选择图点恢复初值旨在获得一致速度估计，而给定的 $x_j$ 未必属于 $D(A_j)$，可能仅属于定义域闭包；故不能假定该初值具有一致图值范数界。

</div>

<div data-mb-solution="ch148-ex04-answer" data-mb-for="ch148-ex04">

$a_{k+1}\in\partial\phi(x_{k+1})$ 给出 $h(\phi(x_{k+1})-\phi(v))\le\langle x_k-x_{k+1},x_{k+1}-v\rangle$。展开平方范数，右侧为
$$
\tfrac12\|x_k-v\|^2-\tfrac12\|x_{k+1}-v\|^2-\tfrac12\|x_k-x_{k+1}\|^2,
$$
移项即得离散 EVI。特别地，取 $v=x_k$，相应两个平方项之和为 $\|x_k-x_{k+1}\|^2$，得到 $\phi(x_{k+1})+h\|a_{k+1}\|^2\le\phi(x_k)$。逐项求和即得 $\phi(x_n)+h\sum\|a_k\|^2\le\phi(x)$。连续情形 $-u'\in\partial\phi(u)$ 几乎处处，故 $\phi(u)-\phi(v)\le\langle-u',u-v\rangle=-\tfrac12(\|u-v\|^2)'$，即连续 EVI。

固定 $T>0$，取 $h=T/n$。由第二题 $U_h\to u$ 在 $[0,T]$ 上一致，$U_h'=-P_h$ 于 $L^2(0,T;H)$ 一致有界，且 $\int_0^T\|U_h'\|^2=h\sum_{k=1}^n\|a_k\|^2$。取后者趋于下极限的子列，再抽取速度弱收敛子列；由一致收敛及积分算子的有界线性性（或分布导数唯一性）知弱极限为 $u'$。由范数弱下半连续性，$\int_0^T\|u'\|^2\le\liminf_n h\sum_{k=1}^n\|a_k\|^2$。又 $x_n=U_h(T)\to u(T)$，故由下半连续性 $\phi(u(T))\le\liminf_n\phi(x_n)$，而 $\phi$ 正常保证后一项不为 $-\infty$。因 $\phi(x_n)\le\phi(x)<\infty$，速度平方积分非负，两下极限之和不超过和的下极限，结合离散耗散界得 $\phi(u(T))+\int_0^T\|u'\|^2\le\phi(x)$。因此任意有限正时间能量有限，而不需事先证明能量连续性或等式。

</div>

<div data-mb-solution="ch148-ex05-answer" data-mb-for="ch148-ex05">

当 $A=\partial|x|$，由上一章得 $J_h z=\operatorname{sgn}z\max(|z|-h,0)$，每步使绝对值减少至多 $h$，达到零点前保持符号不变。故 $(J_h)^n x=\operatorname{sgn}x\max(|x|-nh,0)$，取 $h=t/n$ 后恰为 $S(t)x$，任意 $n$ 均无误差。故一般 $2Mt/\sqrt n$ 上界未必为具体算子的最优阶。对于对称正半定矩阵 $B$，正交特征分解 $B=U\operatorname{diag}(\beta_i)U^T,\ \beta_i\ge0$ 给出
$$
(J_{t/n})^n x=U\operatorname{diag}((1+t\beta_i/n)^{-n})U^Tx
\longrightarrow U\operatorname{diag}(e^{-t\beta_i})U^Tx .
$$
后者满足 $u'=-Bu$ 及 $u(0)=x$，由强解唯一性知为 $S(t)x$。对 $0\le t\le T$，令 $z=t\beta_i$，则所有 $z$ 位于固定有界区间 $[0,T\max_i\beta_i]$；Taylor 展开给 $-n\log(1+z/n)=-z+z^2/(2n)+O(n^{-2})$，余项在该区间一致。由指数函数在相应有界区间的 Lipschitz 估计，$(1+z/n)^{-n}-e^{-z}=O(n^{-1})$ 一致成立，故上述有限维矩阵例的整个向量误差为 $O(n^{-1})\|x\|$，一致于 $0\le t\le T$。该较快收敛率依赖谱的有界性，不由一般极大单调误差估计直接推出。

</div>

## 第一百四十九章

<div data-mb-solution="ch149-ex01-answer" data-mb-for="ch149-ex01">

取 $p(t)=\operatorname{sgn}t$（$t=0$ 任取，例如 $0$）。则 $p\in L^2(-1,1)$，$p(t)\in\partial|\cdot|(u(t))$ 且 $u'=1$。对任意 $-1\le s\le t\le1$，

$$
\int_s^t p(r)u'(r)\,dr=\int_s^t\operatorname{sgn}r\,dr=|t|-|s|.
$$

例如 $s<0<t$ 时积分为 $s+t=|t|-|s|$。能量 $|t|$ 在零点不可微；定理的结论涉及绝对连续和几乎处处导数恒等式，并非处处可微。

</div>

<div data-mb-solution="ch149-ex02-answer" data-mb-for="ch149-ex02">

设 $I_C(z)=0$ 当 $z\in C$，否则 $+\infty$。由于 $C$ 闭凸且非空，$I_C$ 为正常、下半连续凸函数，其在 $C$ 上的次微分为法锥 $N_C(z)=\{p:\langle p,v-z\rangle\le0\ \forall v\in C\}$。设 $u\in W^{1,2}$ 并取绝对连续代表，$u(t)\in C$ 几乎处处成立；由闭性可知对每个时刻均成立。任取 $p\in L^2$、$p(t)\in N_C(u(t))$ 几乎处处，由链式法则，

$$
0=I_C(u(t))-I_C(u(s))=\int_s^t\langle p,u'\rangle
$$

对每个子区间成立。可积函数的任意区间积分为零，蕴含其几乎处处为零，即法锥选择与轨道速度几乎处处正交。

</div>

<div data-mb-solution="ch149-ex03-answer" data-mb-for="ch149-ex03">

令 $t_0=0$、$t_n=\sum_{k=1}^n 2^{-k}=1-2^{-n}$，在相邻区间 $I_n=[t_{n-1},t_n]$ 上令 $u$ 为两端值零、中点值 $a_n=n^{-2}$ 的三角形脉冲，并取 $u(1)=0$。因 $a_n\to0$，在累积端点 $1$ 处连续。设 $v$ 为各上升半区间取 $2a_n/\ell_n$、各下降半区间取 $-2a_n/\ell_n$ 的分段常值函数（在节点任取零）。有 $\int_0^1|v|=\sum_n 2a_n<\infty$。每个完整脉冲的带符号积分为零，故对任意 $t<1$ 有 $\int_0^t v=u(t)$，在 $t=1$ 亦由绝对可积性得零。因而 $u$ 为绝对连续函数且 $u'=v$ 几乎处处。

在每个脉冲内部且 $u(t)>0$ 时取 $p(t)=-1/(2\sqrt{u(t)})$，端点取任意有限值（节点仅为可数集，不要求在那里属于次微分）。函数 $\phi(x)=-\sqrt x$ 在 $x>0$ 二阶导数为 $1/(4x^{3/2})>0$，连续延至零；将 $x<0$ 的函数值定义为 $+\infty$ 即得正常下半连续凸函数。在正点其唯一导数是上述次梯度，故 $p$ 为几乎处处有效的次梯度选择。两半区间均可用 $u$ 作为积分变量：上升段 $dt=(\ell_n/(2a_n))\,du$，下降段取相反符号。于是

$$
\int_{I_n}|p|=\frac{\ell_n}{\sqrt{a_n}},\qquad
\int_{I_n}|pu'|=2\sqrt{a_n}.
$$

第一式之和为 $\sum_n n2^{-n}<\infty$；第二式之和为 $2\sum_n1/n=+\infty$，所以 $u'\in L^1$、$p\in L^1$ 而 $pu'\notin L^1$。能量轨道在每个脉冲两端为零、中点为 $-1/n$；取含前 $N$ 个脉冲两端与中点的分割，其变差和至少 $2\sum_{n=1}^N1/n\to\infty$，故能量轨道不是有界变差函数，从而不绝对连续。此例满足题设的弱化假设，说明平方可积假设不能仅以两项各自可积替代。

</div>

<div data-mb-solution="ch149-ex04-answer" data-mb-for="ch149-ex04">

在正文所述平方可积假设下，$u'+p=h$ 给点态恒等式

$$
\langle p,u'\rangle=\frac12(\|h\|^2-\|u'\|^2-\|p\|^2).
$$

各项均可积。将其代入链式法则的积分恒等式并移项，得到

$$
\phi(u(t))+\frac12\int_s^t(\|u'\|^2+\|p\|^2)
=\phi(u(s))+\frac12\int_s^t\|h\|^2.
$$

这是平方范数的代数恒等式和链式法则的直接推论，无须另行假定外力与速度正交。

</div>

<div data-mb-solution="ch149-ex05-answer" data-mb-for="ch149-ex05">

唯一强解为 $u(t)=\max(x_0-t,0)$：在 $t<x_0$，有 $p=1$、$u'=-1$；在 $t>x_0$，取 $p=0\in[-1,1]$、$u'=0$。在连接时刻无需指定导数。由此

$$
\phi(u(t))=\max(x_0-t,0),\qquad
\int_0^t|u'(r)|^2dr=\min(t,x_0).
$$

二者相加得 $x_0=\phi(u(0))$，对所有 $t\ge0$ 成立。达到零点后的阶段能量不再变化，耗散积分也保持不变。

</div>

## 第一百五十章

<div data-mb-solution="ch150-ex01-answer" data-mb-for="ch150-ex01">

对强解及极小点 $\bar x$，对 EVI 积分得

$$
\frac12\|u(t)-\bar x\|^2-\frac12\|x-\bar x\|^2+\int_0^tE(s)ds\le0.
$$

由能量单调非增及 $E\ge0$，有 $tE(t)\le\int_0^t E(s)ds\le\|x-\bar x\|^2/2$。对 $x\in X$，取定义域内的初值 $x_n\to x$。由半群的收缩性得 $S(t)x_n\to S(t)x$ 强收敛，$\phi$ 下半连续，于是

$$
E(t)\le\liminf_n(\phi(S(t)x_n)-\phi(\bar x))
\le\lim_n\frac{\|x_n-\bar x\|^2}{2t}.
$$

故任意正时间能量有限，且同一界成立；此论证不要求初始能量有限。

</div>

<div data-mb-solution="ch150-ex02-answer" data-mb-for="ch150-ex02">

由半群收缩性比较同一轨道在时间 $s,r$ 的前向差商，$s<r$ 时后者的范数不超过前者。令增量趋零，得导数存在的时刻的速度范数单调非增。固定 $t>0$，则在几乎所有 $r\ge t$，

$$
\|u'(r)\|^2\le\frac2t\int_{t/2}^t\|u'(s)\|^2ds
=\frac2t(E(t/2)-E(t))\le\frac{2R^2}{t^2}.
$$

在 $r>t$ 的几乎处处时刻，已知 $p(r)=-u'(r)\in Au(r)$ 且 $\|p(r)\|\le\sqrt2 R/t$。从满测度集合取 $r_j\downarrow t$，提取有界向量 $p_j=p(r_j)$ 的弱收敛子列，记其极限为 $p_*$。由轨道连续性 $u(r_j)\to u(t)$ 于范数及强弱图闭性得 $p_*\in Au(t)$；范数弱下半连续性给 $\|p_*\|\le\liminf_j\|p_j\|\le\sqrt2R/t$。因 $Au(t)$ 非空闭凸，存在唯一最小范数元 $A^0 u(t)$，其范数不超过 $\|p_*\|$，故结论对每个正时刻成立，而不只是几乎处处的速度存在点。

</div>

<div data-mb-solution="ch150-ex03-answer" data-mb-for="ch150-ex03">

近端最优性有

$$
\phi(x_n)+\frac n2\|x_n-x\|^2\le\phi(x)<\infty.
$$

又因 $x\in X$，对任意定义域点 $z$ 选 $w\in Az$，由 $J_{1/n}(z+w/n)=z$ 和预解非扩张性，$\|J_{1/n}z-z\|\le\|w\|/n$。于是 $\limsup_n\|x_n-x\|\le 2\|x-z\|$，由定义域的稠密性得 $x_n\to x$。由下半连续性得 $\phi(x)\le\liminf\phi(x_n)$，结合近端上界得能量收敛性。若 $\phi(x)=+\infty$，下半连续性推出 $\liminf\phi(x_n)=+\infty$；这时只能从正时间 EVI 建立能量上界，不能依赖初值能量。

</div>

<div data-mb-solution="ch150-ex04-answer" data-mb-for="ch150-ex04">

极小点为 $0$，方程为 $u'=-\mu u$，故 $u(t)=e^{-\mu t}x$，$R=\|x\|$。距离的指数收敛率恰取等号，能量为 $E(t)=\mu R^2e^{-2\mu t}/2$，故 $E(t)=E(s)e^{-2\mu(t-s)}$。令 $y=e^{\mu t}>1$；依赖初始距离的界要求 $y^{-2}\le (y-1)^{-1}$，这由 $y^2-y+1>0$ 成立。普通凸界要求 $\mu t e^{-2\mu t}\le1$，因为对 $r=\mu t\ge0$ 有 $e^{2r}\ge1+2r\ge r$。两种基于初始距离的估计均成立，一般不取等号；不同于已知有限初始能量时的指数等式。

</div>

<div data-mb-solution="ch150-ex05-answer" data-mb-for="ch150-ex05">

对于任意正时间区间 $[s,t]$（$0<s<t$），各坐标速度为 $-ne^{-n^2r}$，其平方级数被 $\sum_{n\ge1}n^2e^{-2n^2s}<+\infty$ 一致控制，所以逐坐标微分得到 $\ell^2$ 范数意义的导数且 $\|u'(r)\|^2=\sum_{n\ge1}n^2e^{-2n^2r}$。由 Tonelli 定理，对非负项交换级数与积分，得

$$
\int_s^t \|u'(r)\|^2dr
=\frac12\sum_{n\ge1}(e^{-2n^2s}-e^{-2n^2t})
=\phi(u(s))-\phi(u(t)).
$$

若 $s>0$，两能量级数分别有限，故上式给正时间的能量等式。若 $s=0$，在 $(0,t)$ 上导数仍由坐标公式确定，Tonelli 定理适用于该非负可测函数，即使积分为无限值；逐项积分得 $\frac12\sum_{n\ge1}(1-e^{-2n^2t})$，对每个 $t>0$ 均发散，因通项趋于 $1/2$。故 $\int_0^t\|u'\|^2=+\infty$，与初始无限能量相符。

</div>

## 第一百五十一章

<div data-mb-solution="ch151-ex01-answer" data-mb-for="ch151-ex01">

记 $J_\lambda^A=(I+\lambda A)^{-1}$。求解 $y=J_\lambda^{A-b}x$ 等价于存在 $p\in Ay$ 使 $x=y+\lambda(p-b)$，即 $x+\lambda b=y+\lambda p$。故

$$
J_\lambda^{A-b}(x)=J_\lambda^A(x+\lambda b).
$$

因为 $A$ 极大单调，右端对任意 $x\in H$ 均为唯一值，且平移关系的预解定义域是 $H$。另一方面，$Ax\ne\varnothing$ 当且仅当 $\{p-b:p\in Ax\}\ne\varnothing$，故 $D(A-b)=D(A)$，定义域闭包仍为 $X$。这区分关系本身的定义域与预解的全空间定义域。

</div>

<div data-mb-solution="ch151-ex02-answer" data-mb-for="ch151-ex02">

设 $r=u-v$，则 $r$ 绝对连续，其平方范数的导数为 $2\langle r,r'\rangle$ 几乎处处。由单调性，

$$
\langle r,r'\rangle
=\langle r,b-c\rangle-\langle r,p-q\rangle
\le\|r\|\|b-c\|.
$$

取 $R_\epsilon=\sqrt{\|r\|^2+\epsilon^2}$，其导数为 $R_\epsilon'=\langle r,r'\rangle/R_\epsilon$，由此 $R_\epsilon'\le(\|r\|/R_\epsilon)\|b-c\|\le\|b-c\|$。积分至时刻 $t$，再令 $\epsilon\downarrow0$ 得 $\|r(t)\|\le\|r(0)\|+\int_0^t\|b-c\|$。直接除以 $\|r\|$ 在两轨道重合的时刻无定义，且重合时刻的集合可能具有正测度；正则化可避免另行处理该零集。

</div>

<div data-mb-solution="ch151-ex03-answer" data-mb-for="ch151-ex03">

$A=0$ 时 $A-b$ 是常值关系 $-b$，其常外力流为 $S_b(t)x=x+tb$。分段常值外力的拼接轨道为 $x+\int_0^t b(s)ds$；Bochner $L^1$ 收敛保证相应积分关于 $t$ 一致收敛，故任意外力对应的轨道为

$$
U_b(t)x=x+\int_0^t b(s)ds.
$$

例如取一个固定单位向量 $v$，令 $x-y=\alpha v$、$b(s)-c(s)=\lambda(s)v$，其中 $\alpha\ge0,\lambda(s)\ge0$ 可积，则轨道差始终取值于同一非负射线，范数为 $\alpha+\int_0^t\lambda(s)ds$，比较不等式此时为等式。

</div>

<div data-mb-solution="ch151-ex04-answer" data-mb-for="ch151-ex04">

首段常外力为 $b_0$，由图元素 $p_0\in Ax$ 得速度的范数上界 $M_0=\|p_0-b_0\|$。由终点性质在首段末可取图元素 $p_1$，满足 $\|p_1-b_0\|\le M_0$；故第二段速度至多

$$
\|p_1-b_1\|\le M_0+\|b_1-b_0\|=:M_1.
$$

同理在第二段末取 $p_2$，其与 $b_1$ 的差的范数不超过 $M_1$，第三段速度的范数不超过 $M_2=M_1+\|b_2-b_1\|$。三段的速度都不超过 $M_2$，轨道在各节点连续，因此任意两时刻的轨道距离不超过 $M_2$ 与两时刻之差的乘积，得到所求全局 Lipschitz 常数。

</div>

<div data-mb-solution="ch151-ex05-answer" data-mb-for="ch151-ex05">

当 $u>0$，$p=1$，方程 $u'+p=\beta$ 变为 $u'=\beta-1<0$。所以轨道在时刻 $t_*=x/(1-\beta)$ 首次到达零。此后取 $u=0$、$p=\beta\in[-1,1]=\partial|0|$，微分包含仍成立。因此

$$
u(t)=\max(x-(1-\beta)t,0).
$$

停止后速度为零，外力由所选次梯度 $p=\beta$ 抵消。微分包含仅要求几乎处处成立，故无需在连接时刻考察导数；比较不等式保证该轨道的唯一性。

</div>

## 第一百五十二章

<div data-mb-solution="ch152-ex01-answer" data-mb-for="ch152-ex01">

对 $0\le t\le T$，$e^{-\eta T}\le e^{-\eta t}\le1$，故

$$
e^{-\eta T}\|w-z\|_\infty\le d_\eta(w,z)\le\|w-z\|_\infty.
$$

因此该度量与一致距离等价且完备。由外力比较不等式，

$$
e^{-\eta t}\|\mathcal F_xw(t)-\mathcal F_xz(t)\|
\le L\,d_\eta(w,z)\int_0^t e^{-\eta(t-s)}ds
\le (L/\eta)d_\eta(w,z).
$$

若 $\eta>L$，收缩因子严格小于 1，与 $T$ 无关。因而即使 $LT\ge1$ 使普通一致距离下的估计不足以保证收缩性，指数加权距离仍可保证任意有限时间区间上的固定点的存在唯一性。

</div>

<div data-mb-solution="ch152-ex02-answer" data-mb-for="ch152-ex02">

微分方程为 $u'=\lambda u$，所以 $P(t)x=e^{\lambda t}x$。映射 $B(x)=-\lambda x$ 的 Lipschitz 常数是 $\lambda=L$，且它为反单调映射。任意两个不同初值满足

$$
\|P(t)x-P(t)y\|=e^{Lt}\|x-y\|.
$$

因此一般非单调扰动的稳定因子 $e^{Lt}$ 在此例中达到等号。若将 $A+B$ 视为极大单调并推得非扩张，则非扩张性结论与显式解矛盾。

</div>

<div data-mb-solution="ch152-ex03-answer" data-mb-for="ch152-ex03">

法锥关系 $N_C(x)$ 在 $x\in C$ 时包含零向量（法锥定义为满足 $\langle p,y-x\rangle\le0$ 对所有 $y\in C$ 的向量），在集合外为空集，故 $D(N_C)=C$。其无外力流在 $C$ 上为恒等映射：常轨道与零关系值构成唯一强解。若 $C=[0,\infty)$、$x=0$、$B(x)=1$，显式漂移 $x-hB(x)=-h$ 不属于 $C$，无外力半群在该初值处没有定义。冻结漂移步采用 $S_{-B(x)}(h)x$，其平移关系 $N_C+B(x)$ 极大单调、定义域仍为 $C$，因此对所有 $x\in C$ 有定义且取值于 $C$。本例中的轨道在 $0$ 保持静止，因为 $-1\in N_C(0)$ 可抵消冻结漂移。

</div>

<div data-mb-solution="ch152-ex04-answer" data-mb-for="ch152-ex04">

$A=0$ 时冻结常外力 $-\lambda x_j$ 对应线性轨道 $u_h(t_j+\tau)=(1-\lambda\tau)x_j$，故节点值为 $x_N=(1-\lambda h)^N x_0$。精确解为 $u(T)=e^{-\lambda T}x_0$。当 $h\downarrow0,N=T/h$，

$$
N\log(1-\lambda h)=-\lambda T-\frac{\lambda^2T}{2}h+O(h^2).
$$

对指数函数作展开得 $x_N-u(T)=-e^{-\lambda T}(\lambda^2T/2)x_0h+O(h^2)$。因此当 $x_0\ne0$、$T>0$ 时节点误差具有非零一阶项，与一般误差上界的阶数一致。若 $x_0=0$ 则两轨道一致。

</div>

<div data-mb-solution="ch152-ex05-answer" data-mb-for="ch152-ex05">

定义域初值的强解在有限时间区间具有本质有界导数，$B(u)$ 连续有界，$p=-u'-B(u)$ 平方可积，故第149章的凸链式法则可应用：

$$
\phi(u(t))+\int_0^t\|u'\|^2
=\phi(x)-\int_0^t\langle B(u),u'\rangle.
$$

若 $B=\nabla\psi$，且 $\psi$ 在包含轨道 $u([0,T])$ 的开集上连续 Fréchet 可微，则沿轨道的梯度连续有界。更精确地，由轨道的紧性及梯度局部有界性，为轨道选有限个小球，使各球闭包位于该开集且梯度在各球上有界；由轨道的一致连续性，对于充分邻近的时间点，两轨道值落入同一这样的球，沿线段应用均值不等式得 $\psi\circ u$ 局部具有统一 Lipschitz 界，故其在整个区间绝对连续。在 $u$ 范数可微的时刻应用 Fréchet 链式法则，并积分得到 $\psi(u(t))-\psi(x)=\int_0^t\langle\nabla\psi(u(s)),u'(s)\rangle ds$。代入前式得

$$
(\phi+\psi)(u(t))+\int_0^t\|u'\|^2=(\phi+\psi)(x).
$$

即使 $\psi$ 非凸，总能量沿强解仍单调非增；该非凸性可能影响流的收缩性，但不改变上述能量恒等式。

</div>

## 第一百五十三章

<div data-mb-solution="ch153-ex01-answer" data-mb-for="ch153-ex01">

由 $J_h^A$ 的非扩张性，

$$
\begin{aligned}
\|F_h^E(x)-F_h^E(y)\|
&\le\|x-y-h(B(x)-B(y))\|\\
&\le(1+hL)\|x-y\|.
\end{aligned}
$$

若 $p_0\in Ax_0$，由预解定义可得 $J_h^A(x_0+hp_0)=x_0$。于是

$$
\|x_1-x_0\|
=\|J_h^A(x_0-hB(x_0))-J_h^A(x_0+hp_0)\|
\le h\|p_0+B(x_0)\|.
$$

即使显式漂移点不属于 $X$，该计算仍然适定，因为预解定义于整个 $H$。

</div>

<div data-mb-solution="ch153-ex02-answer" data-mb-for="ch153-ex02">

令 $M_0=\|p_0+B(x_0)\|$。首步由上一题可知 $\|x_1-x_0\|\le hM_0$；逐步应用单步 Lipschitz 估计，

$$
\|x_{j+1}-x_j\|\le(1+hL)^j hM_0\le h e^{L T}M_0=h M_T
$$

当 $jh\le T$。求和并利用 $h\le1$ 可知所有相关节点至 $x_0$ 的距离不超过 $(T+1)M_T$。由 $B$ Lipschitz，$\|B(x_j)\|\le\|B(x_0)\|+L(T+1)M_T$。由离散方程确定图元素

$$
a_{j+1}=(x_j-x_{j+1})/h-B(x_j)\in Ax_{j+1},
$$

因此 $\|a_{j+1}\|\le M_T+\|B(x_0)\|+L(T+1)M_T$。上述估计仅控制离散包含中实际使用的图元素；即使 $Ax_{j+1}$ 包含范数无界的元素集合，也不影响对所选图元素的估计。

</div>

<div data-mb-solution="ch153-ex03-answer" data-mb-for="ch153-ex03">

在各子区间内有 $U_h'=-a_{j+1}-B(x_j)$、$u'=-p-B(u)$，故 $\frac12E'=-\langle e,a_{j+1}-p\rangle-\langle e,B(x_j)-B(u)\rangle$。将第一项中的误差分解为 $e=x_{j+1}-u+(U_h-x_{j+1})$。$A$ 的单调性给出

$$
-\langle x_{j+1}-u,a_{j+1}-p\rangle\le0,
$$

第一内积的余项绝对值不超过 $h M_T(K_A+K_u)$。第二内积由 Lipschitz 性和 $\|x_j-U_h\|\le hM_T$，

$$
-\langle e,B(x_j)-B(u)\rangle\le L\|e\|^2+LhM_T\|e\|
\le(3L/2)E+(L/2)h^2M_T^2.
$$

将两式相加并乘以 2，得到 $E'\le3LE+2hM_T(K_A+K_u)+Lh^2M_T^2$。上述论证依赖图单调性保证相应内积非正。

</div>

<div data-mb-solution="ch153-ex04-answer" data-mb-for="ch153-ex04">

预解为 $\arg\min_y(|y|+(y-z)^2/(2h))$。由次梯度包含式 $z-y\in h\partial|y|$，得到软阈值映射

$$
J_h^A(z)=\operatorname{sgn}(z)\max(|z|-h,0).
$$

若 $x_0=x\ge0$，迭代给 $x_{j+1}=\max(x_j-h,0)$，归纳得 $x_j=\max(x-jh,0)$。精确流为 $u(t)=\max(x-t,0)$，两者在所有网格时刻一致。若停止时刻 $x$ 位于某网格区间 $(jh,(j+1)h)$，置 $r=x-jh\in(0,h)$、$\tau=t-jh$，则该段线性插值为 $r(1-\tau/h)$、精确流为 $\max(r-\tau,0)$。两者之差在 $\tau\le r$ 时为 $\tau(1-r/h)$，在 $\tau\ge r$ 时为 $r(1-\tau/h)$，为非负且最大值 $r(1-r/h)\le h/4$，于 $\tau=r$ 达到。其他区间二者完全一致；若停止时刻恰在节点上，则全轨道一致。

</div>

<div data-mb-solution="ch153-ex05-answer" data-mb-for="ch153-ex05">

$J_h^A=(1+\alpha h)^{-1}I$，所以隐显乘子为

$$
F_h^E=\frac{1-h\beta}{1+h\alpha}I,\qquad
x_n=\left(\frac{1-h\beta}{1+h\alpha}\right)^n x_0.
$$

对充分小的正 $h$，乘子为正。Taylor 展开给 $\log(1-h\beta)-\log(1+h\alpha)=-(\alpha+\beta)h+O(h^2)$。若 $nh=t$，指数化后标量乘子趋于 $e^{-(\alpha+\beta)t}$。精确微分方程 $u'=-(\alpha+\beta)u$ 的解为 $u(t)=e^{-(\alpha+\beta)t}x_0$，故离散极限与精确流一致。若 $\alpha+\beta<0$，真实流具有指数扩张，故扰动演化未必为收缩流。

</div>

## 第一百五十四章

<div data-mb-solution="ch154-ex01-answer" data-mb-for="ch154-ex01">

任取 $c=a+B(x)\in Cx$、$d=b+B(y)\in Cy$。$A$ 的单调性给出 $\langle a-b,x-y\rangle\ge0$，$B$ 的 Lipschitz 性给出 $\langle B(x)-B(y),x-y\rangle\ge-L\|x-y\|^2$，故作线性平移后 $\langle c+Lx-d-Ly,x-y\rangle\ge0$。

方程 $z\in y+\lambda(C+LI)y$ 等价于 $z\in(1+\lambda L)y+\lambda Ay+\lambda B(y)$。除以 $1+\lambda L$ 并令 $\gamma=\lambda/(1+\lambda L)$，得到

$$
y=J_\gamma^A(z/(1+\lambda L)-\gamma B(y)).
$$

该映射从闭集 $X$ 取值于 $D(A)\subset X$，其 Lipschitz 常数至多 $\gamma L=\lambda L/(1+\lambda L)<1$，故由压缩映射原理知存在唯一不动点。因此对任意 $z$ 有解，结合 Minty 判据得 $C+LI$ 极大单调。

</div>

<div data-mb-solution="ch154-ex02-answer" data-mb-for="ch154-ex02">

设 $y=J_h^C z$、$v=J_h^C w$，则 $z-y=hc$、$w-v=hd$，其中 $c\in Cy,d\in Cv$。两式相减并与 $y-v$ 配对：

$$
\langle z-w,y-v\rangle=\|y-v\|^2+h\langle c-d,y-v\rangle
\ge(1-hL)\|y-v\|^2.
$$

当 $y\ne v$ 且 $hL<1$，由 Cauchy–Schwarz 不等式并除以 $\|y-v\|$，得到 $\|y-v\|\le\|z-w\|/(1-hL)$；$y=v$ 时结论显然成立。若 $C$ 强单调常数为 $\alpha>0$，改用 $\langle c-d,y-v\rangle\ge\alpha\|y-v\|^2$，右端变为 $(1+h\alpha)\|y-v\|^2$，得到 Lipschitz 常数上界 $(1+h\alpha)^{-1}$。根据小步长满射性和单调性，依据 Minty 可推广到任意 $h>0$ 均存在预解。

</div>

<div data-mb-solution="ch154-ex03-answer" data-mb-for="ch154-ex03">

此时 $C=-LI$，$I+hC=(1-hL)I$，故 $J_h^C=(1-hL)^{-1}I$，Lipschitz 常数恰为 $(1-hL)^{-1}$。令 $h=t/n$，$n>tL$，则

$$
(J_{t/n}^C)^n x=(1-tL/n)^{-n}x\longrightarrow e^{Lt}x.
$$

精确演化为 $u'-Lu=0$，其解 $u(t)=e^{Lt}x$ 与指数公式一致。当 $L>0$ 且 $H\ne\{0\}$ 时，取 $h=1/L$，$I+hC=0$，在 $z=0$ 处逆关系取值为全空间，在任意非零 $z$ 处无值，因此不能把保证预解全空间单值的条件普遍推广至 $hL=1$。当 $L=0$ 时，本例退化为恒等预解，不存在该临界步长。

</div>

<div data-mb-solution="ch154-ex04-answer" data-mb-for="ch154-ex04">

令 $e=U_h-u$，$E=\|e\|^2$，在第 $j$ 个子区间 $U_h'=-c_{j+1}$、$u'=-c(t)$。故

$$
\tfrac12E'=-\langle x_{j+1}-u,c_{j+1}-c\rangle
-\langle U_h-x_{j+1},c_{j+1}-c\rangle.
$$

由拟单调性，第一项不超过 $L\|x_{j+1}-u\|^2$。第二项由插值与右端点距离不超过 $hM_T$ 及两个关系值的范数界，不超过 $hM_T(M_T+K_T)$。又

$$
\|x_{j+1}-u\|^2\le2\|U_h-u\|^2+2\|x_{j+1}-U_h\|^2
\le2E+2h^2M_T^2.
$$

相加并乘以 2 得 $E'\le4LE+4Lh^2M_T^2+2hM_T(M_T+K_T)$。由平方误差初值为零，应用 Gronwall 不等式，即得固定时间区间上的统一平方误差界 $O(h)$。

</div>

<div data-mb-solution="ch154-ex05-answer" data-mb-for="ch154-ex05">

令单步求解误差引起的节点偏差为 $d_j=\|\tilde x_j-x_j\|$。由假设和预解稳定性，

$$
d_{j+1}\le Dh^{3/2}+(1-hL)^{-1}d_j,\qquad d_0=0.
$$

当 $0<h\le1$ 且 $jh\le T+1$，由几何求和及 $(1-hL)^{-j}\le e^{2L(T+1)}$，

$$
d_j\le D h^{3/2} j e^{2L(T+1)}
\le D(T+1)e^{2L(T+1)}\sqrt h .
$$

因此固定时间内单步求解误差的累积量仍为 $O(\sqrt h)$，故维持了定义域初值对应的时间离散误差阶。若每步只保证固定正误差 $\epsilon$（与 $h$ 无关），同一估计成为 $O(\epsilon/h)$，不能保证网格差趋零；例如 $C=0$ 时若每次引入同向误差 $+\epsilon$，网格差恰为 $j\epsilon$，故误差可能随步数线性累积。

</div>

## 第一百五十五章

<div data-mb-solution="ch155-ex01-answer" data-mb-for="ch155-ex01">

固定任意同时满足两个包含式的时刻 $t$，由于 $u,v$ 均属于 $C(t)$，将可行点 $v$ 代入 $-u'\in N_{C(t)}(u)$ 得 $\langle-u',v-u\rangle\le0$，即 $\langle-u',u-v\rangle\ge0$。同样由 $-v'\in N_{C(t)}(v)$ 得 $\langle-v',u-v\rangle\le0$。合并两式得 $\langle-u'+v',u-v\rangle\ge0$，故绝对连续函数的链式法则给出

$$
\frac12\frac{d}{dt}\|u-v\|^2=\langle u'-v',u-v\rangle\le0
$$

几乎处处成立。积分得 $\|u(t)-v(t)\|\le\|u(0)-v(0)\|$。法锥定义仅依赖可行比较点的内积不等式，不要求集合具有非空内部，即使 $C(t)$ 是仿射子空间或单点，结论仍成立。

</div>

<div data-mb-solution="ch155-ex02-answer" data-mb-for="ch155-ex02">

由 $u_i\in C(t_i)$，结合 Hausdorff 距离条件得 $\operatorname{dist}(u_i,C(t_{i+1}))\le L(t_{i+1}-t_i)$。追赶投影 $u_{i+1}=P_{C(t_{i+1})}u_i$ 实现该距离，故节点位移满足同一估计。投影最优性给出 $u_i-u_{i+1}\in N_{C(t_{i+1})}(u_{i+1})$，利用法锥的正齐次性，再除以正步长，得到 $-u_h'\in N_{C(\theta_h)}(\bar u_h)$。线性插值速度为 $(u_{i+1}-u_i)/(t_{i+1}-t_i)$，范数不超过 $L$。故 $\|u_h-\bar u_h\|\le Lh$。取 $\bar u_h\in C(\theta_h)$，用三角不等式和时刻差 $|\theta_h-t|\le h$ 得

$$
\operatorname{dist}(u_h(t),C(t))
\le\|u_h(t)-\bar u_h(t)\|+d_H(C(\theta_h(t)),C(t))
\le2Lh.
$$

节点满足可行性条件；节点间插值未必可行，但其至瞬时集合的距离一致趋于零。

</div>

<div data-mb-solution="ch155-ex03-answer" data-mb-for="ch155-ex03">

设两个网格右端点函数为 $\theta_h,\theta_k$，两者之差的绝对值不超过 $h+k$。因 $\bar u_k\in C(\theta_k)$，投影 $z=P_{C(\theta_h)}\bar u_k$ 至 $\bar u_k$ 的距离不超过 $L(h+k)$。由 $-u_h'\in N_{C(\theta_h)}(\bar u_h)$，得到

$$
\langle u_h',\bar u_h-\bar u_k\rangle
=\langle-u_h',\bar u_k-\bar u_h\rangle
\le\langle-u_h',\bar u_k-z\rangle
\le L^2(h+k).
$$

交换两网格得另一项的相同上界。将两式相加得 $\langle u_h'-u_k',\bar u_h-\bar u_k\rangle\le2L^2(h+k)$，再由 $\|u_h'-u_k'\|\le2L$ 及插值点与相应右端点距离之和至多 $L(h+k)$，得

$$
\tfrac12(\|u_h-u_k\|^2)'=\langle u_h'-u_k',u_h-u_k\rangle\le4L^2(h+k).
$$

由于初值相同，积分至任意 $t\le T$ 得 $\|u_h(t)-u_k(t)\|^2\le8L^2 T(h+k)$。论证仅使用两个时刻差及各自最大步长，不要求网格之间具有包含关系，故一致估计对任意两划分成立。

</div>

<div data-mb-solution="ch155-ex04-answer" data-mb-for="ch155-ex04">

固定时刻 $t_*$ 及 $z_*\in C(t_*)$。投影 $z_h(t)=P_{C(\theta_h(t))}z_*$ 满足 $\|z_h-z_*\|\le L(|t-t_*|+h)$。因此

$$
\langle-u_h',z_*-u_h\rangle\le
L^2(|t-t_*|+2h).
$$

对固定时间区间 $I$ 积分，可将 $u_h$ 替换成 $u$：其误差绝对值至多 $L|I|\sup_t\|u_h(t)-u(t)\|\to0$。再将 $-u_h'$ 与固定的强可测测试函数 $\mathbf1_I(z_*-u(t))\in L^2(0,T;H)$ 配对，由导数在 Bochner $L^2$ 的弱收敛得

$$
\int_I\langle-u',z_*-u\rangle\le L^2\int_I|t-t_*|dt.
$$

选 $t_*$ 为 $u'$ 的 Bochner Lebesgue 点，并在 $t_*$ 两侧半径 $\varepsilon$ 的区间内除以长度，利用 $u$ 的连续性和导数平均按范数趋于 $u'(t_*)$，左侧平均趋于 $\langle-u'(t_*),z_*-u(t_*)\rangle$，右端趋于零。因此该内积非正。Lebesgue 点的满测度集合仅依赖导数函数 $u'$，与固定比较点 $z_*$ 无关；在该集合内任意 $t_*$ 上，以上论证对所有 $z_*\in C(t_*)$ 都成立，因此法锥条件在与比较点无关的同一满测度集合上成立。

</div>

<div data-mb-solution="ch155-ex05-answer" data-mb-for="ch155-ex05">

取 $u(t)=\max(u_0,a(t))$，它非减 Lipschitz，满足初值与可行性。若 $u(t)>a(t)$，由连续性在此时刻附近 $u=u_0$，故 $u'=0$ 且法锥为 $\{0\}$；若 $u(t)=a(t)$，法锥为 $(-\infty,0]$，而 $u'\ge0$ 几乎处处，故 $-u'\in N_{C(t)}u$。由唯一性得所求解。离散更新为 $u_{i+1}=\max(u_i,a(t_{i+1}))$，因 $a$ 非减且 $u_0\ge a(0)$，归纳得 $u_i=\max(u_0,a(t_i))$。节点精确，但线性插值未必可行；例如 $a(t)=\min(2t,1)$、$u_0=0$、$T=1$，仅取端点的网格产生 $u_h(t)=t$，而 $u(t)=\min(2t,1)$，故内部时刻 $u_h(t)<a(t)$，最大可行性缺陷在 $t=1/2$ 为 $1/2$。

</div>

## 第一百五十六章

<div data-mb-solution="ch156-ex01-answer" data-mb-for="ch156-ex01">

给定外力 $g$，令 $a(t)=\int_0^t g(s)ds$，则 $\|a(t)-a(s)\|\le M|t-s|$。对 $D(t)=C(t)-a(t)$，任意 $x-a(t)$（$x\in C(t)$）到 $D(s)$ 的距离至多 $\operatorname{dist}(x,C(s))+\|a(t)-a(s)\|$；交换 $t,s$ 得到反向距离的估计，所以 $d_H(D(t),D(s))\le (L+M)|t-s|$。由无外力扫掠定理得 $z(t)\in D(t)$、$-z'(t)\in N_{D(t)}(z(t))$、$\|z'\|\le L+M$。令 $u=z+a$，有 $u\in C(t)$，由于平移保持比较向量之差，法锥 $N_{D(t)}z=N_{C(t)}u$，且 $g-u'=-z'$，因而满足受力微分包含。反向变换同样成立，故解唯一。速度估计为 $\|u'\|\le\|z'\|+\|g\|\le L+2M$，法向作用力界 $\|g-u'\|=\|z'\|\le L+M$。

</div>

<div data-mb-solution="ch156-ex02-answer" data-mb-for="ch156-ex02">

在同一集合上，由法锥单调性得 $\frac12(\|u-v\|^2)'\le\langle g-h,u-v\rangle\le\|g-h\|\|u-v\|$。令 $r_\varepsilon=\sqrt{\|u-v\|^2+\varepsilon^2}$，则 $r_\varepsilon'\le\|g-h\|\|u-v\|/r_\varepsilon\le\|g-h\|$。积分并令 $\varepsilon\downarrow0$，得到 $\|u(t)-v(t)\|\le\|u(0)-v(0)\|+\int_0^t\|g-h\|$。对状态依赖外力定义 $\mathcal T w$ 为外力 $g(t)=f(t,w(t))$ 对应的解，初值固定；连续 $w$ 可由简单函数一致逼近，由可测性和空间 Lipschitz 条件知此外力 Bochner 可测，且范数不超过 $M$。在长度为 $\tau$ 的时间区间内，

$$
\|\mathcal T w_1-\mathcal T w_2\|_\infty
\le\int_0^\tau\ell\|w_1(s)-w_2(s)\|ds
\le\ell\tau\|w_1-w_2\|_\infty .
$$

取 $\ell\tau<1$（$\ell=0$ 不限制），由压缩映射原理得唯一固定点，并以其终点值为下一段初值重复构造有限次，得到整个区间上的解。对同一 $f$ 的两个初值，对积分稳定性估计代入 $g=f(t,u),h=f(t,v)$，得到 $\|u(t)-v(t)\|\le\|u(0)-v(0)\|+\ell\int_0^t\|u-v\|ds$，由 Gronwall 得指数稳定性。

</div>

<div data-mb-solution="ch156-ex03-answer" data-mb-for="ch156-ex03">

令 $z=P_Cv$，由 $n\in N_Cu$，

$$
\langle n,v-u\rangle=\langle n,z-u\rangle+\langle n,v-z\rangle\le\|n\|\delta.
$$

再利用 $z'=P_Du$ 和 $m\in N_Dv$ 同理得 $\langle m,u-v\rangle\le\|m\|\delta$。将两式相加并改变符号，得 $\langle n-m,u-v\rangle\ge-\delta(\|n\|+\|m\|)$。对无外力解，$n=-u'$、$m=-v'$，由上一章速度界 $\|n\|\le L_C,\|m\|\le L_D$，于是

$$
\tfrac12(\|u-v\|^2)'=-\langle n-m,u-v\rangle\le\delta(t)(L_C+L_D).
$$

积分得 $\|u(t)-v(t)\|^2\le\|u(0)-v(0)\|^2+2(L_C+L_D)\int_0^t\delta(s)ds$。该证明只需 Hausdorff 距离有界，无需假设集合间存在特定的点对应关系或共同内点。

</div>

<div data-mb-solution="ch156-ex04-answer" data-mb-for="ch156-ex04">

对一个时间步记 $C_+=C(t_{i+1})$、$f_i=f(t_i,x_i)$。由投影的非扩张性和集合移动条件，

$$
\begin{aligned}
\|x_{i+1}-x_i\|
&=\|P_{C_+}(x_i+h_if_i)-x_i\|\\
&\le \|P_{C_+}(x_i+h_if_i)-P_{C_+}(x_i)\|+\|P_{C_+}(x_i)-x_i\|\\
&\le h_iM+h_i L=V h_i .
\end{aligned}
$$

又由投影的法锥刻画得 $x_i+h_i f_i-x_{i+1}\in N_{C_+}(x_{i+1})$，两端除以 $h_i$ 得离散法向作用力 $n_h=f_i-(x_{i+1}-x_i)/h_i$ 属于该法锥。其范数恰为到 $C_+$ 的距离除以 $h_i$，且

$$
\operatorname{dist}(x_i+h_i f_i,C_+)
\le h_i\|f_i\|+\operatorname{dist}(x_i,C_+)\le Vh_i .
$$

因此两类估计均由同一常数 $V=L+M$ 控制。后一范数估计强于直接对 $n_h=f_h-u_h'$ 应用三角不等式所得的界；线性插值的速度范数不超过 $V$，与右端点值的距离不超过 $Vh$。

</div>

<div data-mb-solution="ch156-ex05-answer" data-mb-for="ch156-ex05">

令 $E_h=\|u_h-u\|^2$，$V=L+M$，$n_h=f_h-u_h'$、$n=f(t,u)-u'$。两法锥分别对应集合 $C(\theta_h)$ 与 $C(t)$，集合间的 Hausdorff 距离不超过 $Lh$；且 $\|n_h\|,\|n\|\le V$。由第三题的估计得 $\langle-n_h+n,\bar u_h-u\rangle\le2VLh$，而 $\|u_h-\bar u_h\|\le Vh$，故

$$
\langle-n_h+n,u_h-u\rangle
\le 2VLh+2V^2h.
$$

由 $t-t_i\le h$、$\|x_i-u_h(t)\|\le Vh$，结合时间和空间 Lipschitz 条件得 $\|f_h-f(t,u(t))\|\le(B+\ell V)h+\ell\sqrt{E_h}$。代入 $E_h'/2=\langle f_h-f(t,u)-n_h+n,u_h-u\rangle$，令 $C_0=B+\ell V$，得到

$$
\tfrac12 E_h'\le\ell E_h+C_0h\sqrt{E_h}+2V(L+V)h
\le(\ell+\tfrac12)E_h+\tfrac12 C_0^2 h^2+2V(L+V)h.
$$

最后一步使用 Young 不等式。由 $E_h(0)=0$，乘积分因子 $e^{-(2\ell+1)t}$ 并积分，得到 $E_h(t)\le e^{(2\ell+1)T}T[C_0^2h^2+4V(L+V)h]$，故 $\sup_t\|u_h-u\|=O(\sqrt h)$，常数均与网格无关。时间 Lipschitz 假设不可直接删除：若 $C(t)=\mathbb R$、$T=1$、$u_0=0$ 且 $f(t,x)=\mathbf1_{\mathbb Q}(t)$，则精确解恒零，均匀网格 $t_i=i/N$ 上却有 $f(t_i,x_i)=1$，产生 $x_N=1$，故此点值采样法不收敛。

</div>

## 第一百五十七章

<div data-mb-solution="ch157-ex01-answer" data-mb-for="ch157-ex01">

令 $\ell(t)=\int_0^t m(r)dr$，由于 $m\ge0$ 且可积，$\ell$ 连续非减且值域为 $[0,L]$（$L=\ell(T)$）。若 $\ell(t)=\ell(s)$（不妨 $s\le t$），由原假设得 $d_H(C(t),C(s))\le\ell(t)-\ell(s)=0$，闭集的 Hausdorff 距离为零蕴含集合相等。故对于给定 $r$，定义 $\widetilde C(r)=C(t)$、$\ell(t)=r$ 与原像的选取无关。若 $r_1<r_2$，相应原像 $t_1,t_2$ 必有 $t_1<t_2$，否则与 $\ell$ 的非减性矛盾。于是

$$
d_H(\widetilde C(r_2),\widetilde C(r_1))
=d_H(C(t_2),C(t_1))\le\ell(t_2)-\ell(t_1)=r_2-r_1.
$$

若两个时钟值相同，距离为零。因此新路径为 1-Lipschitz 连续。当时钟有恒定区间时，原集合在整个平坦区间恒定，故定义不依赖于该区间内具体时刻的选取；$L=0$ 则整条集合路径固定。

</div>

<div data-mb-solution="ch157-ex02-answer" data-mb-for="ch157-ex02">

对新路径应用第155章定理，得 1-Lipschitz 解 $v(r)$，令 $u(t)=v(\ell(t))$。由于 $\widetilde C(\ell(t))=C(t)$，$u$ 满足可行性。又

$$
\|u(t)-u(s)\|\le|\ell(t)-\ell(s)|=\int_s^t m(r)dr\quad(s\le t),
$$

由区间增量的积分控制及 Lebesgue 积分的绝对连续性知 $u$ 绝对连续，Hilbert 空间的 Radon–Nikodym 性质保证其 Bochner 可积导数。在范数可微且 $m$ 为 Lebesgue 点的时刻由增量估计得 $\|u'(t)\|\le m(t)$。取 Borel 零测集 $E\subset[0,L]$ 包含 $v$ 不可微或法锥包含式不成立的例外时刻及端点。非减绝对连续换元给 $\int_0^T\mathbf1_E(\ell(t))\ell'(t)dt=|E|=0$，故 $\{\ell'>0,\ell\in E\}$ 为零测集。除去该集及 $\ell'=m$ 或可微性失效的零测集，链式法则给 $u'=v'(\ell)m$，由 $-v'(\ell(t))\in N_{C(t)}u(t)$ 及 $m\ge0$ 得 $-u'\in N_{C(t)}u(t)$。当 $m=0$ 时由速度界知 $u'=0$ 几乎处处，也满足法锥条件。初值及可行性成立，唯一性由同路径法锥单调性得到。

</div>

<div data-mb-solution="ch157-ex03-answer" data-mb-for="ch157-ex03">

若 $L=0$ 则移动集合固定，解与离散节点皆为初值，误差零。否则原时间网格 $t_i$ 映成 $r_i=\ell(t_i)$，若时钟重复，则 $C(t_i)=C(t_{i+1})$，投影不改变可行的旧位置，可删去重复时钟点。剩余严格递增时钟网格的追赶节点与原追赶方案相同。记 $h_\ell=\max_i(r_{i+1}-r_i)$、时钟线性插值 $v_h$，对一 Lipschitz 路径 $\widetilde C$ 用第155章估计，有 $\sup_{r\in[0,L]}\|v_h(r)-v(r)\|\le\sqrt{8Lh_\ell}$。在任意原时间区间，物理线性插值 $u_h(t)$ 和 $v_h(\ell(t))$ 都位于同一线段 $[u_i,u_{i+1}]$，故距离不超过节点位移 $\|u_{i+1}-u_i\|\le d_H(C(t_i),C(t_{i+1}))\le r_{i+1}-r_i$。合并，

$$
\|u_h(t)-u(t)\|\le\|u_h(t)-v_h(\ell(t))\|+\|v_h(\ell(t))-v(\ell(t))\|
\le h_\ell+\sqrt{8Lh_\ell}.
$$

因 $\ell$ 是紧区间上的连续函数，当原时间最大步长趋于零，最大时钟步长 $h_\ell$ 由一致连续性知亦趋于零，所以得到一致收敛。该误差估计不要求控制函数 $m$ 有界。

</div>

<div data-mb-solution="ch157-ex04-answer" data-mb-for="ch157-ex04">

令重新参数后的路径 $D(t)=C(\theta(t))$。先选取 $m$ 的非负有限 Borel 代表。因 $\theta$ 非减绝对连续，对给定可积速度 $m$ 的换元公式给 $\int_{\theta(s)}^{\theta(t)}m(r)dr=\int_s^t m(\theta(v))\theta'(v)dv$；在 $\theta'=0$ 时乘积取零。这既提供新路径的可积速度控制，又给 $w(t)=v(\theta(t))$ 的绝对连续性和速度界。对 $v$ 的导数、法锥关系的零测例外集 $E$，换元同样给 $\int\mathbf1_E(\theta(t))\theta'(t)dt=0$。故几乎处处在 $\theta'>0$ 的时刻，$w'=\theta'v'(\theta)$，由法锥的锥性质 $-w'\in N_{D(t)}w(t)$。若 $\theta'=0$，速度控制给 $w'=0$ 几乎处处，也满足法锥。初值与可行性均成立，故唯一性确定 $u_D(t)=v(\theta(t))$。特别暂停时钟不会使状态发生自主变化。若 $\theta$ 反向，乘数可能为负，而法锥一般不对负数乘闭合，所以不能这样推导反向路径。

</div>

<div data-mb-solution="ch157-ex05-answer" data-mb-for="ch157-ex05">

在每个连续段上使用第2题定理，以前一段的终点状态（首段用给定初值）为初值求解至下一跳点的左极限。在跳点按规则 $u(t_j)=P_{C(t_j)}u(t_j^-)$，闭凸集投影唯一且投影值满足可行性，再以该值作为下一段初值。由于跳点有限，由此得到唯一右连续分段绝对连续状态。连续段的变差不超过 $\int m$，而跳量

$$
\|u(t_j)-u(t_j^-)\|=\operatorname{dist}(u(t_j^-),C(t_j))
\le d_H(C(t_j^-),C(t_j)),
$$

因为 $u(t_j^-)\in C(t_j^-)$，该跳量估计成立。任取有限划分，加细至所有跳时并在跨跳点的增量中加入状态左极限，三角不等式给总增量和不超过连续段速度积分及跳量之和；取上确界得结论。对相同集合路径的不同初值，连续段距离非增，跳时新集合上的投影非扩张，故整个轨道距离不超过初值距离。仅有几乎处处的包含式不能确定跳跃：例如取 $T=2$，$C(t)=[0,1]$（$0\le t<1$）、$C(t)=[0,2]$（$1\le t\le2$），初值零。既可取全程 $u=0$，也可取前段为零、后段为1的右连续分段常轨道；二者在所有时刻可行且导数几乎处处为零。只有附加投影规则才强制 $u(1)=P_{[0,2]}0=0$，排除第二条轨道。

</div>

## 第一百五十八章

<div data-mb-solution="ch158-ex01-answer" data-mb-for="ch158-ex01">

由 $u\in[r-a,r+a]$及 stop 定义 $v=r-u$ 得 $|v|\le a$。在区间内部法锥为 $\{0\}$，故 $-u'\in N_C(u)$ 蕴含 $u'=0$。在下端点 $u=r-a$，法锥为非正半轴，要求 $u'\ge0$；在上端点 $u=r+a$，法锥为非负半轴，要求 $u'\le0$。所以若 $u'>0$，只能在下端点，此时 $v=a$；若 $u'<0$，只能在上端点，此时 $v=-a$。这些关系几乎处处成立。当状态严格位于移动区间内部时，法锥仅含零向量，故状态在保持内部可行性的区间内为常值。此性质体现了迟滞算子的状态记忆。

</div>

<div data-mb-solution="ch158-ex02-answer" data-mb-for="ch158-ex02">

闭区间投影为 $\operatorname{clip}(x;l,h)=\min(\max(x,l),h)$。若 $x\le x'$、$l\le l'$、$h\le h'$，先有 $\max(x,l)\le\max(x',l')$，再应用 $\min$ 得 $\operatorname{clip}(x;l,h)\le\operatorname{clip}(x';l',h')$。对两个有序输入和有序初值，选同一时间网格，两区间端点有序，归纳应用截取映射的单调性，得所有离散节点有序，线性插值仍有序。由追赶方案一致收敛得到精确状态的序保持。平移输入和初值同一常数 $c$ 时，截取投影具有平移协变性，对极限轨道同样有平移后的状态为 $u+c$。设 $\delta=\max(\|r_1-r_2\|_\infty,|u_{1,0}-u_{2,0}|)$，则 $r_1\le r_2+\delta,u_{1,0}\le u_{2,0}+\delta$，故 $u_1\le u_2+\delta$。交换二者得 $u_2\le u_1+\delta$，合并即

$$
\|u_1-u_2\|_\infty\le\delta .
$$

由 $v_i=r_i-u_i$ 及三角不等式，stop 输出差的一致范数不超过 $\|r_1-r_2\|_\infty+\delta$。

</div>

<div data-mb-solution="ch158-ex03-answer" data-mb-for="ch158-ex03">

对任意连续输入 $r$，取最大时间步长趋零的分段线性插值 $r_n$ 使 $r_n\to r$ 一致，且 $r_n(0)=r(0)$。初值 $u_0$ 因此在每个初始区间内。各 $r_n$ 绝对连续，分别对应唯一的状态 $u_n$。由习题2，固定初值时 $\|u_n-u_m\|_\infty\le\|r_n-r_m\|_\infty$，故 $u_n$ 在完备的连续函数空间中一致收敛到 $u$。对任意另一逼近序列 $r_n',u_n'$，同一估计给出 $\|u_n-u_n'\|_\infty\le\|r_n-r_n'\|_\infty\to0$，故极限与逼近列无关。定义连续输入的 play 为该极限。可行性由 $|r_n-u_n|\le a$ 一致取极限得到，一致范数稳定性同样由取极限保持。序保持性亦可采用同一网格对两个输入插值从而保留输入顺序，并应用习题2的序估计与取极限得到。若原输入已绝对连续，相应唯一扫掠解 $u_r$ 可与 $u_n$ 直接比较，$\|u_n-u_r\|\le\|r_n-r\|\to0$，所以连续扩展与原解一致。这不意味着一般连续输入的输出必然具有经典时间导数。

</div>

<div data-mb-solution="ch158-ex04-answer" data-mb-for="ch158-ex04">

首先令 $r$ 为绝对连续非减输入，置 $u=\max(u_0,r-a)$。其绝对连续性由最大值函数的 Lipschitz 性，初值由 $u_0\ge r(0)-a$，且 $u\ge r-a$。又 $u_0\le r(0)+a\le r(t)+a$，以及 $r(t)-a\le r(t)+a$，故上端约束亦成立。严格大于下端点的开集上，状态局部为常值 $u_0$、导数为零；下端点接触时，$u$ 非减，故 $u'\ge0$ 几乎处处；若状态等于上端点，由 $a>0$ 知严格大于下端点，故导数为零。因此所有法锥条件均成立，结合唯一性知该函数为 play 输出。非增输入可通过反射 $r\mapsto-r$、$u\mapsto-u$ 归结于非减情形，得到 $u=\min(u_0,r+a)$。

若输入仅连续且单调，使用保持单调性的分段线性逼近并由统一范数稳定性取极限，得到完全相同的公式。对 $0\to H\to0$、初值 $u_0=0$、$H>2a$，上升段输出 $u=\max(0,r-a)$，顶点状态 $H-a$。下降段输出 $u=\min(H-a,r+a)$，最终为 $\min(H-a,a)=a$，不是初始零。因此相同输入零在不同历史下对应不同 play 状态，迟滞不可由一个关于当前输入的单值静态函数表示。

</div>

<div data-mb-solution="ch158-ex05-answer" data-mb-for="ch158-ex05">

由习题1，若 $u'>0$，$v=a$；若 $u'<0$，$v=-a$；若 $u'=0$，等式两端为零。因此 $v u'=a|u'|$ 几乎处处。绝对连续的 $v=r-u$ 满足 $r'=v'+u'$，从而 $v r'=v v'+a|u'|$。积分并应用平方函数的链式法则 $(v^2/2)'=vv'$，得

$$
\int_0^T v r' dt=\tfrac12[v(T)^2-v(0)^2]+a\operatorname{Var}u.
$$

对指定绝对连续循环 $-H\to H\to-H$、$H>a$，取 $u_0=-H+a$，故 $v_0=-a$。上升段由习题4得 输入达到 $H$ 时状态为 $H-a$，下降段终点为 $\min(H-a,-H+a)=-H+a$，故 $v_T=-a$。两段的单调状态变差各为 $2(H-a)$，总变差 $4(H-a)$，储能变化为零，故净功为 $4a(H-a)>0$。在 $(r,v)$ 平面，顶点依序为 $(-H,-a)$、$(-H+2a,a)$、$(H,a)$、$(H-2a,-a)$、$(-H,-a)$；平行四边形的水平边长与竖直高度分别为 $2(H-a)$、$2a$，其几何面积等于该正净功。

</div>


## 第一百五十九章

[返回本章](159_scalar_play_composition_threshold_return_point_memory.md)

<div data-mb-solution="ch159-ex01-answer" data-mb-for="ch159-ex01">

截取函数 $\operatorname{clip}(x;l,h)=\min(\max(x,l),h)$ 对三个参数分别单调非减，且三个参数同时平移常数 $c$ 后输出亦平移 $c$。若两组三参数的对应差的绝对值均不超过 $D$，则第一组参数逐项不超过第二组加 $D$，故第一组截取值不超过第二组截取值加 $D$。交换二者，得到两输出差绝对值不超过 $D$。

对于阈值 $a,b$、输入 $r,s$，对应端点差分别满足

$$
|(r-a)-(s-b)|,\ |(r+a)-(s+b)|\le\|r-s\|_\infty+|a-b|.
$$

取 $D=\max(\|r-s\|_\infty+|a-b|,|u_0-v_0|)$。在同一原时间网格中，初始差不超过 $D$，并且各步截取映射的三个输入参数的对应差均不超过 $D$，由归纳所有节点状态差也不超过 $D$。由线性插值及第157章对绝对连续输入的追赶一致收敛，将估计传递至精确解。阈值为零时投影至单点，插值也一致趋于输入。若输入仅连续，使用保持输入首值、采用同一网格的分段线性逼近及第158章的连续扩展，最后得到

$$
\|P_a[r;u_0]-P_b[s;v_0]\|_\infty\le D.
$$

该估计同时控制输入、阈值和初始状态的扰动。

</div>

<div data-mb-solution="ch159-ex02-answer" data-mb-for="ch159-ex02">

绝对连续函数 $h$ 几乎处处可微；又由 Lebesgue 密度定理，其零集合的几乎所有点是密度点。若 $t$ 同时是零集合密度点和可微点，可取不同于 $t$ 的零点序列 $t_n\to t$。因此差商 $(h(t_n)-h(t))/(t_n-t)$ 为零，由导数存在知其值为零。于是对两个绝对连续函数 $g,h$，在 $g=h$ 的集合上对 $g-h$ 使用结论，得到 $g'=h'$ 几乎处处。

令 $u=P_b[r;u_0]$、$z=P_a[u;z_0]$，设两层初值满足相容条件。由三角不等式得 $|r-z|\le a+b$。在 $z'>0$ 的几乎处处时刻，由第二层导数方向条件 $z=u-a$，由上述接触集合引理得 $z'=u'>0$；再由第一层导数方向条件得 $u=r-b$，故 $z=r-(a+b)$。在 $z'<0$ 时同理有 $z=u+a$、$u'=z'<0$、$u=r+b$，所以 $z=r+(a+b)$。若 $z'=0$，可行性即保证法锥包含式成立。故 $z$ 的绝对连续轨道满足阈值 $a+b$ 的扫掠包含式以及可行初值条件 $z_0$，由唯一性得

$$
P_a[P_b[r;u_0];z_0]=P_{a+b}[r;z_0].
$$

</div>

<div data-mb-solution="ch159-ex03-answer" data-mb-for="ch159-ex03">

若 $r$ 连续，取分段线性函数 $r_n\to r$ 一致，且 $r_n(0)=r(0)$。给定相容初值 $|r(0)-u_0|\le b$、$|u_0-z_0|\le a$，对所有 $n$ 均可使用同一初值。第一层输出 $u_n=P_b[r_n;u_0]$ 绝对连续，且由第158章稳定性 $u_n\to u=P_b[r;u_0]$ 一致。初值 $u_n(0)=u_0$ 保证第二层初值可行；再由稳定性得 $P_a[u_n;z_0]\to P_a[u;z_0]$ 一致。由习题2，对任意 $n$ 有相应恒等式，而右侧 $P_{a+b}[r_n;z_0]$ 同样一致趋于 $P_{a+b}[r;z_0]$，取极限即知一般连续输入下恒等式成立。

若 $b=0$，第一层仅允许初值 $u_0=r(0)$，且 $u=r$，恒等式退化为 $P_a[r;z_0]=P_a[r;z_0]$；若 $a=0$，只允许 $z_0=u_0$，第二层输出为 $u=P_b[r;u_0]$，同样成立。复合要求各层初值的可行性；仅满足总阈值的初值条件不足以保证复合算子有定义。

</div>

<div data-mb-solution="ch159-ex04-answer" data-mb-for="ch159-ex04">

对输入 $A\to H\to L\to H$ 且 $A\le L\le H$，由单调更新公式得

$$
u_H=\max(u_A,H-a),\quad u_L=\min(u_H,L+a),\quad
u_H^{\rm ret}=\max(u_L,H-a).
$$

若 $u_H=H-a$，由 $u_L\le u_H$，末式给出 $u_H^{\rm ret}=u_H$。若 $u_H>H-a$，则 $u_H=u_A\le A+a\le L+a$，所以 $u_L=u_H$，且再取最大值后不变。由此得到状态恢复。若先由 $A$ 下降到 $L$，再升到 $H$ 且 $L\le H\le A$，最后回到 $L$，对输入和状态作反射，原区间经反射仍为同阈值区间，法锥包含式保持反射协变性，故归结为已证明的情形。

反例取 $a>0,r(0)=u_0=0$，先升至 $H>2a$ 再降回 $0$。首段终点状态为 $H-a$，回到零时 $\min(H-a,a)=a$，不为零。该输入虽为闭合环，但没有满足前置单调分支的极值区间包含该返回环的条件，故不违反回返点结论。

</div>

<div data-mb-solution="ch159-ex05-answer" data-mb-for="ch159-ex05">

各非减区间采用 $\max(u,r-a)$，非增区间采用 $\min(u,r+a)$。得到相应端点状态

$$
\begin{array}{c|rrrrrrrr}
r&0&9&2&7&3&7&2&9\\
u&0&8&3&6&4&6&3&8
\end{array}
$$

具体：输入由 0 升至 9 时状态为 $\max(0,8)=8$；输入降至 2 时状态为 $\min(8,3)=3$；升至 7 时状态为 6；降至 3 时状态为 $\min(6,4)=4$；再升至 7 时恢复为 6；降至 2 时状态为 3；最终升至 9 时状态为 8。

最内环 $7\to3\to7$ 位于此前从 2 到 7 的单调分支范围内，故回到 7 时状态恢复为 6。因未来状态由当前输入和 play 状态以及后续输入确定，删去这个环不会改变后续状态；之后 $2\to7\to2$ 又位于从 9 降到 2 的分支范围内，应用对称结论恢复为 3，也可擦除；最外环 $9\to2\to9$ 位于从 0 到 9 的已完成分支内，恢复为 8。逐层记忆擦除仅表示返回环不影响后续状态，环内从 6 到 4 再到 6 的滑移及其耗散仍存在。

</div>

## 第一百六十章

[返回本章](160_prandtl_ishlinskii_stop_superposition_energy_identification.md)

<div data-mb-solution="ch160-ex01-answer" data-mb-for="ch160-ex01">

对固定输入 $r$，上一章的一致范数稳定性表明可行参数 $(a,u_0)$ 到连续函数 $u_a$ 的映射，关于阈值和初值联合连续。将 Borel 可测初值族代入，得到 $a\mapsto u_a$ 在连续函数空间的一致范数拓扑中的可测性。连续函数与时间的求值映射是联合连续的，故 $(a,t)\mapsto u_a(t)$ 和 $v_a(t)=r(t)-u_a(t)$ 联合可测。由于 $|v_a|\le a$，积分 $S_\mu(t)=\int v_a(t)d\mu(a)$ 有限且绝对值不超过 $\int a\,d\mu\le A\mu([0,A])$。对 $t_n\to t$，每个 $v_a(t_n)\to v_a(t)$，具有共同可积控制函数 $a$，故总函数连续。

两输入 $r,s$ 与各自可行初值族，定义 $\delta=\max(\|r-s\|_\infty,\sup_a|u_{a,0}-\widetilde u_{a,0}|)$。由固定阈值稳定性得 $\|u_a-\widetilde u_a\|_\infty\le\delta$，所以

$$
|v_a(t)-\widetilde v_a(t)|\le\|r-s\|_\infty+\delta .
$$

积分取绝对值并取时间上确界，得到 $\|S_\mu[r]-S_\mu[s]\|_\infty\le\mu([0,A])(\|r-s\|_\infty+\delta)$，特别两输入允许使用同一合法初值族且初值族固定时至多 $2\mu([0,A])\|r-s\|_\infty$。

</div>

<div data-mb-solution="ch160-ex02-answer" data-mb-for="ch160-ex02">

对绝对连续输入 $r$ 及非减绝对连续的重参数 $\theta$，假设其保持时间区间首尾端点。由第157章无外力扫掠的速率无关性得 $u_a^{\,r\circ\theta}(t)=u_a^{\,r}(\theta(t))$，其中各阈值的初始状态保持不变。对应 stop 输出也满足 $v_a^{\,r\circ\theta}=v_a^{\,r}\circ\theta$；对 $\mu$ 积分得到 $S_\mu[r\circ\theta]=S_\mu[r]\circ\theta$。

若 $r$ 与非减 $\theta$ 仅连续，则用分段线性 $r_n,\theta_n$ 一致逼近，保持相应端点值和 $\theta_n$ 的非减性。由 $r$ 在紧时间区间一致连续，$r_n\circ\theta_n\to r\circ\theta$ 一致；第1题稳定性给出 $S_\mu[r_n]\to S_\mu[r]$ 和 $S_\mu[r_n\circ\theta_n]\to S_\mu[r\circ\theta]$ 一致，由总输出的一致连续性知复合右端亦一致趋于 $S_\mu[r]\circ\theta$，故恒等式对一般连续路径成立。

满足上一章的返回环条件时，每个阈值 play 的状态恢复为原值；输入也相同，故 $v_a$ 对每个 $a$ 恢复。故积分叠加输出也恢复，且若后续输入相同，每个内部状态相同，未来输出也相同。环内的耗散不必为零。

</div>

<div data-mb-solution="ch160-ex03-answer" data-mb-for="ch160-ex03">

绝对连续输入下，每个 $u_a$ 的速度估计 $|u_a'|\le|r'|$ 蕴含 $|v_a'|\le2|r'|$，故对 $s\le t$，

$$
|S_\mu(t)-S_\mu(s)|\le\int |v_a(t)-v_a(s)|d\mu\le2\mu([0,A])\int_s^t|r'(\tau)|d\tau .
$$

因此总输出绝对连续。对任意阈值应用第158章能量式（零阈值时等式两端均为零），

$$
\int_0^T v_ar'\,dt=\tfrac12[v_a(T)^2-v_a(0)^2]+a\operatorname{Var}u_a.
$$

阈值—时间联合可测性由习题1已证，总变差为有理时刻及区间端点组成的有限划分的变差和之可数上确界，亦可测。由于 $|v_ar'|\le A|r'|$、储能项绝对值不超过 $A^2$、$a\operatorname{Var}u_a\le A\int|r'|$，且 $\mu$ 有限，各被积函数均绝对可积。Fubini 交换积分次序得到

$$
\int_0^T S_\mu r'\,dt=\tfrac12\int(v_a(T)^2-v_a(0)^2)d\mu
+\int a\operatorname{Var}u_a\,d\mu.
$$

最后一项非负，因为阈值、变差及测度均非负；若每个 stop 的首末状态一致，储能变化为零，净功等于耗散。

</div>

<div data-mb-solution="ch160-ex04-answer" data-mb-for="ch160-ex04">

输入和各 play 的初始值均为零，非减至 $x$ 后有 $u_a(x)=\max(0,x-a)$，故 $v_a(x)=x-u_a(x)=\min(a,x)$。叠加得到

$$
L(x)=\int\min(a,x)d\mu(a).
$$

各被积函数关于 $x\ge0$ 单调非减且凹，且差商绝对值不超过 1，由非负测度积分可知加载曲线亦非减且凹。对 $x>0$，$\min(a,x)$ 在 $a>x$ 时右导数为 1，否则为零；左导数在 $a\ge x$ 时为 1，否则为零。支配收敛给

$$
L'_+(x)=\mu((x,A]),\qquad L'_-(x)=\mu([x,A]).
$$

在零点右导数为 $\mu((0,A])$，超过 $A$ 时两导数均为零。对 $0<x<y\le A$，$\mu((x,y])=L'_+(x)-L'_+(y)$，且对 $x\in(0,A]$，$\mu(\{x\})=L'_-(x)-L'_+(x)$，包括右端原子。结合零点右导数，得到全部正阈值半开区间质量，由有限测度在生成类上的唯一性确定正阈值测度。若在某正阈值开区间上测度绝对连续且密度 $m$ 连续，则该区间内 $L''=-m$。零阈值贡献 $\min(0,x)=0$，故零原子不可识别。精确唯一性并不意味着总变差稳定性；例如 $\delta_a,\delta_{a+\epsilon}$（$0<a<a+\epsilon\le A$）的曲线一致差为 $\epsilon$ 而两测度之差的总变差为2。

</div>

<div data-mb-solution="ch160-ex05-answer" data-mb-for="ch160-ex05">

输入 $-H\to H\to-H$。当 $0<a\le H$，初始 $u=-H+a$，上升阶段终点 $u=H-a$（因 $H-a\ge-H+a$），下降阶段终点为 $\min(H-a,-H+a)=-H+a$。状态回到初值，两段总变差分别为 $2(H-a)$，储能变化为零，故单阈值净功为 $4a(H-a)$。当 $a>H$，取初值零且所有区间包含零，所以 $u$ 恒零，$v=r$，闭合循环净功 $\int r\,dr=0$。$a=0$ 亦无贡献。积分得到

$$
D(H)=4\int a(H-a)_+\,d\mu(a).
$$

差商绝对值不超过 $4a\le4A$，可应用支配收敛定理。给定 $0<H\le A$，$(H-a)_+$ 的右导数在 $a\le H$ 为 1，左导数在 $a<H$ 为 1，故

$$
D'_+(H)=4\int_{[0,H]}a\,d\mu(a),\qquad
D'_-(H)=4\int_{[0,H)}a\,d\mu(a).
$$

对 $0<H_1<H_2$，右导数之差除以 4 即为 $\int_{(H_1,H_2]}a\,d\mu$，左右导数的跳跃量除以 $4H$ 得 $\mu(\{H\})$。因此可恢复加权测度 $a\mu(da)$，在任意远离零的阈值区间上以 $1/a$ 为权重积分可得原测度；这些区间覆盖正阈值。零阈值不可识别。初值族为本题规定的闭合循环状态，该净功公式不适用于任意其他初始状态。

</div>


## 第一百六十一章

[返回本章](161_prandtl_ishlinskii_finite_play_inverse_positive_slopes.md)

<div data-mb-solution="ch161-ex01-answer" data-mb-for="ch161-ex01">

对首值为零且非减的输入，阈值 $a_i$ 的 play 的初值为零，故由单调更新公式 $P_{a_i}x=(x-a_i)_+$。故在输入达到 $t\ge0$ 时总输出

$$
F(t)=ct+\sum_{i=1}^m w_i(t-a_i)_+.
$$

对 $a_j<t<a_{j+1}$（最后一段的右端点取正无穷），仅前 $j$ 个正部函数的导数为 1，故斜率为 $m_j=c+\sum_{i\le j}w_i$，首段斜率为 $m_0=c$。所有斜率严格为正时，函数严格递增，且由最后一段的正斜率知无上界，故是 $[0,\infty)$ 到自身的双射。因为 $F$ 连续并分段线性，各线段的增量求和得

$$
F(a_j)=\sum_{k=1}^j m_{k-1}(a_k-a_{k-1})=b_j.
$$

每一有限子区间的长度及斜率均为正，所以 $b_j$ 严格递增。例如 $c=2,w_1=-1,w_2=3$，任取 $0<a_1<a_2$，累计斜率为 $2,1,4$ 均正，但第一个叠加权重为负。故正累计斜率条件严格弱于所有单项权重非负。

</div>

<div data-mb-solution="ch161-ex02-answer" data-mb-for="ch161-ex02">

记 $u_j=P_{a_j}x,u_0=x$。对共同零初值应用阈值相加公式，得 $P_{a_j-a_{j-1}}u_{j-1}=P_{a_j}x=u_j$，由可行性得 $|u_{j-1}-u_j|\le a_j-a_{j-1}$。同样对任意 $k>j$，有 $u_k=P_{a_k-a_j}u_j$。

在分段线性输入的任一非减子区间 $[t_0,t_1]$ 上，$u_j=\max(u_j(t_0),x-a_j)$；非增时 $u_j=\min(u_j(t_0),x+a_j)$。故导数几乎处处为零或等于 $x'$。若 $x'\ne0$ 且较大阈值的 $u_k'$ 非零，由阈值复合恒等式知 $u_k$ 处在 $u_j$ 的一个约束端点（相差常数 $a_k-a_j$），故在相应接触集合上两者的导数几乎处处相等，$u_j'=u_k'=x'$。事实上，两个绝对连续函数在接触集合上相等（减去常数后），其导数在该集合上几乎处处相等，这是第159章零集合导数引理的应用。因此导数非零的指标构成初始指标段 $0,\ldots,l$。对此时刻求导得

$$
(\Phi x)'=cx'+\sum_{j=1}^l w_jx'=m_lx'.
$$

若 $x'=0$，各 play 导数均为零，输出导数亦为零。若初始指标段至少包含 $j$，由 play 导数方向条件，$x-u_i=\operatorname{sgn}(x')a_i$ 对 $i\le j$ 成立，所以

$$
u_{i-1}-u_i=\operatorname{sgn}(x')(a_i-a_{i-1})
$$

对这些 $i$ 同时成立。最后，$m_l>0$ 保证了输出在每个输入单调片段上与输入的单调方向相同，即使某些 $w_i<0$。

</div>

<div data-mb-solution="ch161-ex03-answer" data-mb-for="ch161-ex03">

令 $y=\Phi x$、$q_j=m_j u_j+\sum_{i>j}w_i u_i$。利用 $w_i=m_i-m_{i-1}$ 和 $m_0=c$，通过对相邻状态差进行加权求和，得到消项恒等式

$$
y-q_j=cu_0+\sum_{i<j}w_iu_i-m_{j-1}u_j
=\sum_{k=1}^j m_{k-1}(u_{k-1}-u_k).
$$

每个 $m_{k-1}$ 为正，由习题2的状态差上界得 $|y-q_j|\le\sum_{k=1}^j m_{k-1}(a_k-a_{k-1})=b_j$。该估计无需每个 $w_i$ 为正，仅依赖累计系数为正。

先对分段线性输入。若初始指标段终止于 $l<j$，$u_j,\ldots,u_m$ 的导数均为零，故 $q_j'=0$。若 $l\ge j$，由习题2得 $q_j'=(m_j+\sum_{i=j+1}^l w_i)x'=m_lx'$，并由于 $1\le k\le j$ 的相邻状态差均达到相应同号约束端点，$y-q_j=\operatorname{sgn}(x')b_j$。因此 $q_j$ 的导数正或负时分别符合 play 下端或上端的导数方向条件；导数为零时由可行性知法锥条件成立。零初始状态 $q_j(0)=0$ 亦满足可行性。由标量 play 唯一性，

$$
P_{b_j}y=q_j=m_jP_{a_j}x+\sum_{i>j}w_iP_{a_i}x.
$$

最后对任何 $x\in\mathcal X$，取首值相同的分段线性函数 $x_n$ 一致逼近；由于固定初值的各 play 算子均为 1-Lipschitz 连续、$\Phi$ Lipschitz，等式两端均一致收敛到对应原输入的表达。故恒等式对任意连续零首值路径成立，无需输入绝对连续。

</div>

<div data-mb-solution="ch161-ex04-answer" data-mb-for="ch161-ex04">

定义 $v_j=1/m_j-1/m_{j-1}$，设 $\Psi y=y/c+\sum_jv_j P_{b_j}y$。代入习题3的恒等式。原始输入 $x$ 的系数恰为一，而 $P_{a_i}x$ 的系数为

$$
\frac{w_i}{c}+\sum_{j<i}v_jw_i+v_i m_i
=\frac{w_i}{m_{i-1}}+
\left(\frac1{m_i}-\frac1{m_{i-1}}\right)m_i=0.
$$

其中利用 $m_i-m_{i-1}=w_i$。所以 $\Psi\Phi=I$。为建立右逆，利用 $\Psi$ 的各累计斜率正是 $1/m_j>0$，因而它与原模型均满足正累计斜率假设。其初次加载曲线为从零出发、在 $b_j$ 之后斜率 $1/m_j$ 的连续分段线性函数，故为原来的 $F^{-1}$；特别地，将每个 $b_j$ 变回 $a_j$。对 $\Psi$ 再应用相同的左逆构造，基准系数 $1/(1/c)=c$，相邻累计斜率的倒数差为 $m_j-m_{j-1}=w_j$，阈值为 $a_j$，所以其左逆恰是 $\Phi$，即 $\Phi\Psi=I$。

固定阈值与初值的 play 算子为 1-Lipschitz 连续，故 $\Psi$ 的 Lipschitz 常数至多 $1/c+\sum_j|v_j|$。若 $w_j\ge0$，所有 $m_j$ 非减，故 $v_j\le0$，且

$$
\sum_j|v_j|=-\sum_j v_j=\frac1c-\frac1{m_m}.
$$

于是逆算子的 Lipschitz 常数至多 $2/c-1/m_m\le 2/c$。由于 $\Psi\Phi=I$，可进一步得到原算子的双 Lipschitz 估计中的下界，不仅是单调加载路径的逆曲线界。

</div>

<div data-mb-solution="ch161-ex05-answer" data-mb-for="ch161-ex05">

给定 $\Phi x=x+2P_1x-P_2x$，累计斜率 $1,3,2$ 正，加载曲线在 1、2 处转折，对应阈值 $F(1)=1,F(2)=1+3=4$，逆系数 $1/3-1=-2/3$ 与 $1/2-1/3=1/6$。

输入依次取值 $0\to4\to1\to3$，在非减段取前一状态与输入减阈值的最大值，在非增段取前一状态与输入加阈值的最小值，故相应的节点状态与输出为

| 输入端点 | 0 | 4 | 1 | 3 |
| --- | --- | --- | --- | --- |
| $P_1x$ | 0 | 3 | 2 | 2 |
| $P_2x$ | 0 | 2 | 2 | 2 |
| $y=\Phi x$ | 0 | 8 | 3 | 5 |

例如首个非增段到达 1 时，阈值1状态为 $\min(3,1+1)=2$、阈值2为 $\min(2,1+2)=2$。各单调段内输出与输入同方向单调，故仍可应用相同的单调更新公式计算 $P_1y$ 和 $P_4y$：

| 输出端点 | 0 | 8 | 3 | 5 |
| --- | --- | --- | --- | --- |
| $P_1y$ | 0 | 7 | 4 | 4 |
| $P_4y$ | 0 | 4 | 4 | 4 |

于是逆算子在各端点的输出为 $0$、$8-14/3+4/6=4$、$3-8/3+4/6=1$、$5-8/3+4/6=3$。习题4的双向逆恒等式保证所有中间时刻的输入亦被恢复。

仅以初次加载曲线作静态反变换时，$1\le3\le4$，故得到 $F^{-1}(3)=1+(3-1)/3=5/3$，与下降终点的真实输入 $1$ 不同。完整输出路径为：初升 $y=x$、$3x-2$、$2x$ 分别对应 $[0,1]$、$[1,2]$、$[2,4]$；下降时 $y=x+4$ 对应 $[2,4]$、$y=3x$ 对应 $[1,2]$；最后非减段 $y=x+2$ 对应 $[1,3]$。因此同一输出值 3 在初升和下降后对应不同输入。静态反函数不含先前极值记忆，双向路径逆则保留该记忆。

</div>

## 第一百六十二章

[返回本章](162_prandtl_ishlinskii_measure_play_inverse_stieltjes.md)

<div data-mb-solution="ch162-ex01-answer" data-mb-for="ch162-ex01">

对于 $0\le s<t$，对任意阈值 $a$ 有 $0\le(t-a)_+-(s-a)_+\le t-s$。关于非负测度 $\mu$ 积分并加线性项，得到

$$
c(t-s)\le F(t)-F(s)\le(c+M)(t-s).
$$

因此 $F$ 连续严格递增、$F(0)=0$、$F(t)\ge ct$ 且无上界，故为双射，反函数满足 $1/(c+M)\le(G(v)-G(u))/(v-u)\le1/c$（$v>u\ge0$）。对 $F$ 取右差商，正部函数差商属于 $[0,1]$ 且当增量趋零时趋向 $1_{\{a\le t\}}$，由支配收敛定理得 $F'_+(t)=c+\mu((0,t])$，其中 $t>A$ 时累计质量为 $M$。$t=0$ 时由于阈值在 $(0,A]$、零阈值原子被排除，右导数为 $c$。

给定 $s=F(t)$，取 $h>0$ 并令其趋于零，$G(s+h)>t$ 且趋向 $t$。反函数的差商可表示为

$$
\frac{G(s+h)-G(s)}h
=\left(\frac{F(G(s+h))-F(t)}{G(s+h)-t}\right)^{-1}.
$$

由于分母中的差商下界为 $c>0$，可取倒数极限，得到 $G'_+(s)=1/F'_+(G(s))$。原导数随着 $t$ 非减，$G$ 递增，于是 $G'_+$ 非增，且从 $1/c$ 变至 $1/(c+M)$。

</div>

<div data-mb-solution="ch162-ex02-answer" data-mb-for="ch162-ex02">

令 $B=F(A)$，$g(s)=1/[c+\mu((0,G(s)])]$，由第1题它为 $G$ 的右导函数。累计测度右连续，$G$ 连续递增，所以 $g$ 右连续非增。$g(0)=1/c,g(B)=1/(c+M)$，在 $B$ 后常值。由右连续有界变差函数的 Stieltjes 测度构造，$\nu((u,v])=g(v)-g(u)$ 定义 $(0,B]$ 上有限非正测度，零延拓到 $[0,B]$ 后在零点无原子（但拓扑支撑可以包含零点），其总变差为

$$
|\nu|((0,B])=g(0)-g(B)=\frac1c-\frac1{c+M}.
$$

设原测度于 $a$ 处具有原子质量 $\Delta>0$，令 $b=F(a)$、$m_-=c+\mu((0,a))$。由 $G(s)\uparrow a$ 当 $s\uparrow b$，其左极限 $g(b-)=1/m_-$，右值 $g(b)=1/(m_-+\Delta)$。因此

$$
\nu(\{b\})=g(b)-g(b-)=\frac1{m_-+\Delta}-\frac1{m_-}
=-\frac{\Delta}{m_-(m_-+\Delta)}.
$$

该式与有限离散模型的逆系数一致。$G$ Lipschitz 因而绝对连续，其经典导数几乎处处为 $g$。利用 $g(s)=1/c+\int_{(0,B]}1_{\{b\le s\}}d\nu(b)$，对 $s\in[0,t]$ 积分；由绝对值二重积分不超过 $t|\nu|((0,B])$，可交换积分次序，从而

$$
G(t)=\int_0^t g(s)ds=\frac tc+\int_{(0,B]}(t-b)_+d\nu(b).
$$

因此逆加载曲线具有相同的 PI 形式，但阈值权重为非正测度。

</div>

<div data-mb-solution="ch162-ex03-answer" data-mb-for="ch162-ex03">

对各网格子区间 $I_j=(t_{j-1},t_j]$，将其测度质量集中至右端点 $t_j$，即 $\mu_n=\sum_j\mu(I_j)\delta_{t_j}$。共同初值为零，第159章阈值稳定性给出 $\|P_a x-P_{t_j}x\|_\infty\le |a-t_j|\le h_n$ 当 $a\in I_j$。由三角不等式和测度非负性，

$$
\|\Phi_\mu x-\Phi_nx\|_\infty
\le\sum_j\int_{I_j}\|P_a x-P_{t_j}x\|_\infty d\mu(a)
\le Mh_n.
$$

该误差界与 $\|x\|_\infty$ 无关，故对所有路径一致成立。对初次加载曲线应用 $(t-a)_+$ 关于阈值的 Lipschitz 界，同样得 $|F(t)-F_n(t)|\le Mh_n$ 对所有非负 $t$ 成立。

两条初次加载曲线的斜率下界均为 $c$，故将 $F_n$ 的下 Lipschitz 界用于 $G_n(s)$ 和 $G(s)$ 得

$$
c|G_n(s)-G(s)|\le|F_n(G_n(s))-F_n(G(s))|
=|F(G(s))-F_n(G(s))|\le Mh_n.
$$

因此反函数的一致误差不超过 $Mh_n/c$。该估计无需假设 $s$ 或原输入振幅限于有界区间。

</div>

<div data-mb-solution="ch162-ex04-answer" data-mb-for="ch162-ex04">

第161章给出每个有限非负权 PI 算子的逆。其逆测度 $\nu_n$ 非正，总变差均为 $1/c-1/(c+M)$，支撑均包含于 $[0,B_*]$，可取 $B_*=(c+M)A$。由 Riesz 表示定理、Banach–Alaoglu 定理及 $C([0,B_*])$ 的可分性，测度序列在弱星拓扑存在收敛子列，且任意子列也具有收敛子列。设任一子列极限为 $\tilde\nu$，用测试函数 $(t-b)_+$，由第3题的 $G_n(t)\to G(t)$ 得

$$
G(t)=t/c+\int (t-b)_+d\tilde\nu(b).
$$

对积分求右导数（差商绝对值由关于总变差测度可积的常数 1 控制），得 $G'_+(t)-1/c=\tilde\nu([0,t])$。累计分布值唯一确定有限带符号测度，且第2题的 $\nu$ 也有这个表示，故 $\tilde\nu=\nu$；全部收敛子列具有相同极限，结合相对序列紧性得 $\nu_n\to\nu$ 弱星。

固定 $y$，阈值 Lipschitz 性和时间连续性保证 $(b,t)\mapsto(P_by)(t)$ 联合连续，故 $\{b\mapsto(P_by)(t):0\le t\le T\}$ 是 $C([0,B_*])$ 中的紧集。对任意误差容许量取有限统一范数网，由弱星收敛知各网点的积分差趋零，其余点与相近网点的积分差由总变差一致界控制。故测度配对在该紧集上一致收敛，即 $\|\Psi_n y-\Psi_\nu y\|_\infty\to0$。

逆算子 Lipschitz 常数统一不超过 $L=2/c-1/(c+M)$；原算子 Lipschitz 常数统一不超过 $c+M$。由有限模型的双向复合恒等式及三角不等式，分别有

$$
\begin{aligned}
\|\Psi_\nu(\Phi_\mu x)-x\|_\infty
&\le\|\Psi_\nu(\Phi_\mu x)-\Psi_n(\Phi_\mu x)\|_\infty+LMh_n,\\
\|\Phi_\mu(\Psi_\nu y)-y\|_\infty
&\le Mh_n+(c+M)\|\Psi_\nu y-\Psi_n y\|_\infty .
\end{aligned}
$$

各估计右端均趋于零，故双向复合均为恒等。进一步对任意 $y$，

$$
\|\Psi_n y-\Psi_\nu y\|_\infty
=\|\Psi_n(\Phi_\mu\Psi_\nu y)-\Psi_n(\Phi_n\Psi_\nu y)\|_\infty
\le LMh_n.
$$

该估计对全部连续零首值路径一致成立，强于仅对每条固定路径的收敛结论。

</div>

<div data-mb-solution="ch162-ex05-answer" data-mb-for="ch162-ex05">

若 $\mu(da)=m\,da$ 在 $(0,A]$ 上且 $m>0$，当 $t\le A$，积分 $\int_0^t m(t-a)da=mt^2/2$，故 $F(t)=ct+mt^2/2$；当 $t\ge A$，积分为 $mAt-mA^2/2$，所以 $F(t)=(c+mA)t-mA^2/2$。令 $B=F(A)=cA+mA^2/2$，分别求解两段方程，得

$$
G(s)=
\begin{cases}
(\sqrt{c^2+2ms}-c)/m,&0\le s\le B,\\
(s+mA^2/2)/(c+mA),&s\ge B .
\end{cases}
$$

两分段表达式在 $B$ 处都等于 $A$；右导数为内部的 $(c^2+2ms)^{-1/2}$ 与外部的 $(c+mA)^{-1}$，且在 $B$ 处连续。故逆测度在端点无原子，且

$$
d\nu(s)=-m(c^2+2ms)^{-3/2}1_{(0,B)}(s)\,ds .
$$

其总变差由密度的绝对值积分得到

$$
\int_0^B \frac{m\,ds}{(c^2+2ms)^{3/2}}
=\frac1c-\frac1{\sqrt{c^2+2mB}}=\frac1c-\frac1{c+mA}.
$$

由习题4的双向逆恒等式，逆算子为 $y/c-\int_0^B m(c^2+2ms)^{-3/2}P_sy\,ds$，Lipschitz 常数不超过线性系数与测度总变差之和，即 $2/c-1/(c+mA)$，与一般公式代入 $M=mA$ 一致。该公式适用于一般反转路径，而非仅将初次加载逆曲线逐点应用于 $y$。

</div>


## 第一百六十三章

[返回本章](163_vector_play_stop_convex_yield_energy_stability.md)

<div data-mb-solution="ch163-ex01-answer" data-mb-for="ch163-ex01">

令 $D(t)=r(t)-C$，设 $u=r-v,v\in C$。对任意 $z\in C$，$r-z\in D$，且 $(r-z)-u=v-z$。由此

$$
\begin{aligned}
w\in N_D(u)
&\Longleftrightarrow \langle w,v-z\rangle\le0\quad\forall z\in C\\
&\Longleftrightarrow \langle-w,z-v\rangle\le0\quad\forall z\in C\\
&\Longleftrightarrow -w\in N_C(v).
\end{aligned}
$$

由此得 $N_D(u)=-N_C(v)$。原扫掠包含式为 $u(t)\in D(t),-u'(t)\in N_D(u(t))$，因此等价于

$$
v=r-u\in C,\qquad r'-v'=u'\in N_C(v).
$$

对 $0\le s\le t\le T$，任意 $r(t)-z\in D(t)$ 可与 $r(s)-z\in D(s)$ 配对，反向同理，故 $d_H(D(t),D(s))\le\|r(t)-r(s)\|\le\int_s^t\|r'(\tau)\|d\tau$。$D(t)$ 为非空闭凸集，$u_0$ 可行，速度控制可积，因此第157章定理适用，给唯一 AC 的 play 轨道 $u(t)$，在所有时刻满足 $u(t)\in D(t)$、几乎处处满足包含式且 $\|u'\|\le\|r'\|$。由 $v=r-u$ 与法锥变换得到唯一 AC stop，所有时刻可行且满足初值 $v(0)=r(0)-u_0$；微分包含几乎处处成立。

</div>

<div data-mb-solution="ch163-ex02-answer" data-mb-for="ch163-ex02">

若 $u'\in N_C(v)$，则 $\langle u',z-v\rangle\le0$ 对任意 $z\in C$ 成立，故支持函数 $\sigma_C(u')\le\langle u',v\rangle$；又 $v\in C$，由上确界定义得反向不等式，故二者相等。由 $0\in C$ 且 $\sup_{z\in C}\|z\|\le M$，有 $0\le\sigma_C(w)\le M\|w\|$。又 $r'=v'+u'$，故

$$
\langle v,r'\rangle=\langle v,v'\rangle+\sigma_C(u')
=\frac12\frac d{dt}\|v\|^2+\sigma_C(u').
$$

积分得到

$$
\int_0^T\langle v,r'\rangle dt
=\frac12[\|v(T)\|^2-\|v(0)\|^2]+\int_0^T\sigma_C(u')dt.
$$

各积分均有限，因 $v$ 有界、速度可积且支持函数连续且有线性增长上界。若 $C=a\overline B$，由 Cauchy–Schwarz 不等式有 $\sigma_C(w)\le a\|w\|$，取 $z=aw/\|w\|$ 达到该上界（$w=0$ 时值为零），故耗散项是 $a\int\|u'\|=a\operatorname{Var}u$。对于闭合输入路径，若 $v(T)=v(0)$，则储能变化为零，功等于非负耗散；实际上，只需 $\|v(T)\|=\|v(0)\|$ 即可消去该储能项。仅有 $r(T)=r(0)$ 并不保证 $v(T)$ 与 $v(0)$ 范数相等或状态相等，因此不能直接省略储能变化项。

</div>

<div data-mb-solution="ch163-ex03-answer" data-mb-for="ch163-ex03">

同一屈服集上的两轨道分别满足 $u'\in N_C(v)$、$\tilde u'\in N_C(\tilde v)$。由法锥单调性得，$\langle v-\tilde v,u'-\tilde u'\rangle\ge0$。因为 $v'-\tilde v'=r'-\tilde r'-(u'-\tilde u')$，得

$$
\frac12\frac d{dt}\|v-\tilde v\|^2
\le\langle v-\tilde v,r'-\tilde r'\rangle
\le\|v-\tilde v\|\,\|r'-\tilde r'\|.
$$

为得到距离的估计并避免除以零，令 $d_\varepsilon=\sqrt{\|v-\tilde v\|^2+\varepsilon^2}$。应用绝对连续函数的链式法则得

$$
d_\varepsilon'
=\frac{\langle v-\tilde v,v'-\tilde v'\rangle}{d_\varepsilon}
\le\frac{\|v-\tilde v\|}{d_\varepsilon}\|r'-\tilde r'\|
\le\|r'-\tilde r'\|.
$$

该正则化避免在距离为零时除以零。积分并令 $\varepsilon\downarrow0$ 得
$\|v(t)-\tilde v(t)\|\le\|v(0)-\tilde v(0)\|+\int_0^t\|r'-\tilde r'\|$。相同输入时右端为初始距离，故 stop 距离非增（对任意初始时刻应用同一估计）；play 距离与 stop 距离相等，因为 $u-\tilde u=-(v-\tilde v)$。

</div>

<div data-mb-solution="ch163-ex04-answer" data-mb-for="ch163-ex04">

令 $d=u-\tilde u=(r-\tilde r)-(v-\tilde v)$。由法锥单调性得 $\langle v-\tilde v,u'-\tilde u'\rangle\ge0$，因此

$$
\begin{aligned}
\frac12(\|d\|^2)'
&=\langle r-\tilde r,u'-\tilde u'\rangle-
\langle v-\tilde v,u'-\tilde u'\rangle\\
&\le \|r-\tilde r\|_\infty(\|u'\|+\|\tilde u'\|).
\end{aligned}
$$

由习题1的速度估计，$\int_0^T\|u'\|\le\operatorname{Var}r$，另一项亦满足相应估计。积分至任意时刻 $t$ 再取上确界得到

$$
\|u-\tilde u\|_\infty^2\le
\|u_0-\tilde u_0\|^2+2\|r-\tilde r\|_\infty
(\operatorname{Var}r+\operatorname{Var}\tilde r).
$$

对 stop，直接由三角不等式

$$
\|v-\tilde v\|_\infty\le\|r-\tilde r\|_\infty+
\sqrt{\|u_0-\tilde u_0\|^2+2\|r-\tilde r\|_\infty(\operatorname{Var}r+\operatorname{Var}\tilde r)}.
$$

若初值相同，且两输入的总变差均不超过 $V$，play 输出差的一致范数界为 $2\sqrt{V\|r-\tilde r\|_\infty}$，stop 的相应上界为该界与输入差一致范数之和。该估计依赖共同总变差控制，不是任意连续输入空间上的 1-Lipschitz 估计。

</div>

<div data-mb-solution="ch163-ex05-answer" data-mb-for="ch163-ex05">

对连续 BV 输入 $r$ 取最大时间步长趋零的分段线性插值 $r_n$，由一致连续性知 $r_n\to r$ 一致；其变差等于各相邻节点增量范数之和，至多 $\operatorname{Var}r$，且首值相同。固定可行初值，由习题4得，

$$
\|u_n-u_m\|_\infty^2\le4\operatorname{Var}r\,\|r_n-r_m\|_\infty\to0.
$$

故 $u_n$ 一致收敛于连续函数 $u$。$v=r-u$ 为连续，且 $v(t)\in C$ 由 $v_n(t)\in C$ 和集合闭性与一致收敛保证。对 $u$ 任取有限划分，该划分上的增量范数和是对应 $u_n$ 的增量和的极限，而后者不超过 $\operatorname{Var}r_n\le\operatorname{Var}r$，所以取上确界得 $\operatorname{Var}u\le\operatorname{Var}r$。由三角不等式 $\operatorname{Var}v\le2\operatorname{Var}r$。

若采用保持首值、变差一致有界的另一绝对连续输入序列一致逼近 $r$，比较两列输入并应用习题4的估计，得到对应解差的一致范数趋于零，因此延拓与近似序列的选取无关。对已经绝对连续的输入，比较近似解与唯一原解即得一致性。

令 $\ell(t)=\operatorname{Var}_{[0,t]}r$。总变差对相邻时间区间可加（有限划分添加分割点给上界，连接两段近似极大划分给下界）；连续 BV 轨道的变差函数连续：对任意 $t>0$，近似实现 $\ell(t)$ 的有限划分的最后端点可由左侧时刻替换，增量和因连续性任意接近原值，故 $\ell(t-)=\ell(t)$；对逆序轨道 $s\mapsto r(T-s)$ 应用相同论证及变差可加性，得到右连续。若 $\ell(s)=\ell(t)$，由变差可加性知 $r(s)=r(t)$，故 $\bar r(\ell(t))=r(t)$ 良定义，且 $\|\bar r(s')-\bar r(s)\|\le|s'-s|$。零总变差时状态固定；否则对变差时间上的输入 $\bar r$ 求其 AC 解 $\bar u$，以非减保端点的分段线性 $\ell_n$ 逼近 $\ell$。$r_n^*=\bar r\circ\ell_n$ 为 AC，变差至多 $\ell(T)$，一致趋于 $r$，由157章速率无关性其解为 $\bar u\circ\ell_n$，取极限得 $u=\bar u\circ\ell$。若 $\theta$ 连续非减且保持首尾时间，则由划分及其非减原像的双向比较有 $\operatorname{Var}_{[0,s]}(r\circ\theta)=\ell(\theta(s))$，故相应输出为 $u\circ\theta$。这是真正连续时间参数化的速率无关性，不依赖 BV 原时间经典导数。

</div>

## 第一百六十四章

[返回本章](164_vector_ball_play_straight_loading_threshold_failure.md)

<div data-mb-solution="ch164-ex01-answer" data-mb-for="ch164-ex01">

若 $\|v\|<a$ 且 $w\in N_C(v)$，球内点允许沿任意方向作足够小的双向扰动，故 $\langle w,z-v\rangle\le0$ 蕴含 $w=0$。若 $\|v\|=a$ 且 $w\ne0$，法锥定义要求 $\langle w,v\rangle$ 等于 $w$ 在线性函数 $\langle w,z\rangle$ 在球上的最大值 $a\|w\|$，由 Cauchy–Schwarz 等号条件，$v=a w/\|w\|$，即 $w=\lambda v,\lambda>0$；反之亦然，加上 $w=0$ 得边界法锥 $\{\lambda v:\lambda\ge0\}$。

由向量 play–stop 表述 $u'=r'-v'\in N_C(v)$。球内有 $u'=0,v'=r'$，即 play 保持不变。若轨道保持在边界 $\|v\|=a$，则 $u'=\lambda v$，$v'=r'-\lambda v$，对平方范数求导得 $0=\langle v,v'\rangle=\langle v,r'\rangle-\lambda a^2$，故 $\lambda=\langle v,r'\rangle/a^2$，法锥条件要求 $\lambda\ge0$。于是这段轨道满足

$$
v'=r'-a^{-2}\langle v,r'\rangle v .
$$

若在初始边界点有 $\langle v,r'\rangle<0$，则维持边界的公式给负 $\lambda$，不满足法锥条件；向内的直线加载可先采用弹性轨道，见习题2。若在区间内点处路径可微、状态在边界，且微分包含成立，则平方范数在该点有局部最大值，必须有 $\langle v,v'\rangle=0$，从而 $\lambda=\langle v,r'\rangle/a^2\ge0$；故负内积不可能发生于这种共同有效的边界时刻。

</div>

<div data-mb-solution="ch164-ex02-answer" data-mb-for="ch164-ex02">

对单位方向 $e$ 的直线输入 $r=r_0+t e$，令初始 stop 为 $v_0=\zeta_0 e+w_0$ 且 $w_0\perp e$。若 $u$ 保持常值，则 $v=v_0+t e$，其可行性条件为 $(\zeta_0+t)^2+\|w_0\|^2\le a^2$，等价于

$$
-\sqrt{a^2-\|w_0\|^2}\le \zeta_0+t\le \sqrt{a^2-\|w_0\|^2}.
$$

由于初值可行且 $t$ 非减，从零到 $t_*=-\zeta_0+\sqrt{a^2-\|w_0\|^2}$ 可行，$t_*\ge0$。在整个弹性段 $u'=0\in N_C(v)$，故满足微分包含式，直到正向边界点 $v_*=\sqrt{a^2-\|w_0\|^2}\,e+w_0$。

若初值在边界且 $\zeta_0>0$，则 $\sqrt{a^2-\|w_0\|^2}=\zeta_0$，$t_*=0$，向外加载时边界运动从初始时刻开始；若 $\zeta_0=0$（切向加载），同样 $t_*=0$；若 $\zeta_0<0$（向内加载），则平方根为 $-\zeta_0$，故 $t_*=-2\zeta_0>0$，先经弹性阶段进入球内，再至另一侧边界。初值严格在内部时 $t_*>0$。由此区分初始状态在边界时的三类加载方向。

</div>

<div data-mb-solution="ch164-ex03-answer" data-mb-for="ch164-ex03">

令 $\tau=t-t_*$。由习题2得 $v_*=az_* e+w_0$，$z_*=\sqrt{a^2-\|w_0\|^2}/a\in[0,1]$。令 $v=a(ze+w)$，$w\perp e$，由习题1的边界方程 $v'=e-(z/a)v$，得到

$$
z'=(1-z^2)/a,\qquad w'=-(z/a)w.
$$

若 $z_*=1$，取 $v=ae$ 常值即可。若 $z_*<1$，取 $c=\operatorname{arctanh}(z_*),\widehat w=w_0/\|w_0\|$。求解第一式得 $z=\tanh(\tau/a+c)$，再由 $\frac d{dt}\log\operatorname{sech}(\tau/a+c)=-z/a$，得 $w=\operatorname{sech}(\tau/a+c)\widehat w$。初始 $z(0)=z_*,w(0)=w_0/a$，两项满足 $z^2+\|w\|^2=1$，所以轨道保持边界。

再令 $u=r-v$，有 $u'=(z/a)v$，因为 $z\ge0$，满足 $u'\in N_C(v)$，与弹性解在到达边界时刻连续拼接。由上一章的唯一性定理，该轨道为唯一的球形 play–stop 状态。边界阶段的功为 $\int\langle v,e\rangle=a\int_0^\tau\tanh(s/a+c)ds$，等于

$$
a^2\log\frac{\cosh(\tau/a+c)}{\cosh c}.
$$

又 $\|u'\|=(z/a)\|v\|=z$，故耗散 $a\int\|u'\|$ 与功相同，储能恒定。$z_*=1$ 时 $v=ae,u'=e$，两者均为 $a\tau$。弹性阶段 $u'=0$，故无耗散，功等于 stop 储能变化量。

</div>

<div data-mb-solution="ch164-ex04-answer" data-mb-for="ch164-ex04">

令 $e_1,e_2$ 为二维正交单位向量，$r(t)=t e_1$。取初值 $u_b(0)=-b e_2$、外层状态 $z(0)=-(a+b)e_2$，直接大半径状态初值同为 $-(a+b)e_2$。内层 stop 初始范数为 $b$、外层初始差范数为 $a$、直接大半径 stop 初始范数为 $a+b$，均满足可行性条件。由于两个直接输入初始均横向饱和，在习题3的公式中取 $c=0,t_*=0$ 得

$$
v_b(t)=b[\tanh(t/b)e_1+\operatorname{sech}(t/b)e_2],\qquad
v_{a+b}(t)=(a+b)[\tanh(t/(a+b))e_1+\operatorname{sech}(t/(a+b))e_2].
$$

对 $t>0$，两个单位向量的 $e_1$ 分量严格不同，故内积严格小于 $b(a+b)$。若外层 play 等于直接大半径 play，则其 stop 差应为 $u_b-u_{a+b}=v_{a+b}-v_b$，其范数平方为

$$
(a+b)^2+b^2-2\langle v_{a+b},v_b\rangle>a^2.
$$

上述不等式违反外层半径 $a$ 的可行性，故阈值相加即使初值相容亦不成立。

为构造共同零初值的反例，先令输入从零沿 $e_2$ 增大到 $H e_2$，其中 $H>a+b$。在这一直线段，球形包含式与标量沿直线的候选解一致，由唯一性及标量单调公式，内层 play 终值为 $(H-b)e_2$，外层及直接大半径 play 都为 $(H-a-b)e_2$。随后以相对时间 $t$ 继续输入 $H e_2+t e_1$，此时内层和直接 stop 初值分别为 $b e_2,(a+b)e_2$，所以由前述轨道公式同样得到严格的距离矛盾。因此即使全体零初值并经合法预加载，仍不满足标量的阈值相加公式。

</div>

<div data-mb-solution="ch164-ex05-answer" data-mb-for="ch164-ex05">

设输入始终位于仿射直线 $L=x_0+\mathbb R e$（$\|e\|=1$），初始 play 状态也在该直线，写 $r=x_0+\rho e,u_0=x_0+\eta_0e$。$\|r(0)-u_0\|\le a$ 等价于 $|\rho(0)-\eta_0|\le a$。定义标量 play 输出 $\eta=P_a[\rho;\eta_0]$ 并令 $u=x_0+\eta e$，则 $v=(\rho-\eta)e$ 属于球。在 $|\rho-\eta|<a$ 时，由标量方向条件得 $\eta'=0$，故 $u'=0$ 满足球内法锥；若 $\eta'>0$，$\rho-\eta=a$，所以 $v=ae$ 且 $u'=\eta'e$ 为 $v$ 的非负倍；若 $\eta'<0$，$v=-ae$，同理 $u'$ 仍为 $v$ 的非负倍。导数为零时法锥条件亦成立。因此该标量候选满足球形向量微分包含及初值条件；由唯一性该候选即为球形 play 轨道，且始终位于该直线。

若内、外及直接 play 都在该直线上具有相容初值，限制于直线上即为第159章的标量复合，故可应用阈值相加恒等式。但是习题4中的输入在预加载后转向正交方向，不满足固定直线条件。不同半径的 stop 方向除范数不同之外，方向亦不同，导致两层状态差的范数超过外层半径。故直线退化不足以建立一般多方向输入的阈值相加恒等式。

</div>


## 第一百六十五章

<div data-mb-solution="ch165-ex01-answer" data-mb-for="ch165-ex01">

对 $v\in a\overline B$，若 $\|v\|<a$，法锥仅含零向量，因为任意方向都可对作足够小的可行扰动。若 $\|v\|=a$，$u'\in N_C(v)$ 蕴含 $v$ 为 $\langle u',z\rangle$ 在球上的极大点；当 $u'\ne0$，球上该线性函数的唯一极大点为 $a u'/\|u'\|$，故 $u'=(\|u'\|/a)v$。取 $\lambda=\|u'\|/a\ge0$，包含 $u'=0$ 的情况，得到状态方程 $v'=r'-\lambda v$。设 $r(t)=R Q(t)e_1$，$Q'=QJ$，则 $r'=RQ e_2$。以 $w=Q(-t)v$ 求导，

$$
w'= -JQ(-t)v + Q(-t)v'
= -Jw+R e_2-\lambda w.
$$

由于正交旋转保持范数，$\|w\|\le a$，若 $\lambda>0$ 则 $w$ 在半径 $a$ 的边界上。反之，若共转坐标方程满足上述约束，则取 $v=Qw$、$u=r-v$，有 $u'=\lambda v\in N_C(v)$，故与原状态包含式等价。

</div>

<div data-mb-solution="ch165-ex02-answer" data-mb-for="ch165-ex02">

常值共转坐标满足 $(\lambda I+J)w=R e_2$、$\|w\|=a$，由于 $J^\mathsf T=-J$、$J^2=-I$，取方程两端范数平方得 $(1+\lambda^2)a^2=R^2$。超临界 $R>a$ 时唯一可行的非负系数 $\lambda$ 为 $\lambda_p=\sqrt{(R/a)^2-1}>0$。逆矩阵 $(\lambda_p I+J)^{-1}=(\lambda_p I-J)/(1+\lambda_p^2)$，故

$$
w_p=\frac{R}{1+\lambda_p^2}(\lambda_p e_2+e_1)
=\frac{a^2}{R}(e_1+\lambda_p e_2).
$$

它长度恰为 $a$。令 $v_p=Q(t)w_p,u_p=r-v_p$，则 $u'_p=Q(t)(R e_2-Jw_p)=\lambda_p v_p$，正倍数合法边界法锥，故由第163章解唯一性确为真实响应。stop 相对径向超前角为 $\arctan\lambda_p$（$w_p$ 两分量正）；共转坐标中 $R e_1-w_p=(a^2/R)(\lambda_p^2 e_1-\lambda_p e_2)$，故 play 相对径向滞后角为 $\arctan(1/\lambda_p)$；play 向量 $Q(t)(R e_1-w_p)$ 长度平方为 $R^2+a^2-2R(a^2/R)=R^2-a^2$，所以 play 圆周半径是 $\sqrt{R^2-a^2}$。

</div>

<div data-mb-solution="ch165-ex03-answer" data-mb-for="ch165-ex03">

对任意可行解 $(u,v)$，由输入相同，$v'-v_p'=-(u'-u_p')$，且法锥不等式 $\langle u',v_p-v\rangle\le0$。故

$$
\frac12\frac d{dt}\|v-v_p\|^2
\le\lambda_p\langle v-v_p,v_p\rangle
=-\lambda_p(a^2-\langle v,v_p\rangle).
$$

再由 $\|v\|\le a=\|v_p\|$，有 $a^2-\langle v,v_p\rangle=(\|v-v_p\|^2+a^2-\|v\|^2)/2\ge\|v-v_p\|^2/2$，故平方距离满足微分不等式 $D'\le-\lambda_p D$。两端乘以 $e^{\lambda_p t}$ 并积分，得到
$\|v(t)-v_p(t)\|\le e^{-\lambda_p t/2}\|v(0)-v_p(0)\|$。play 状态差的范数与 stop 状态差相同，因 $u-u_p=-(v-v_p)$。上述证明不要求另一轨道始终处于边界，只需它始终在球内。若另有周期解，其在时刻 $2\pi k$ 与参考轨道的距离等于初始距离，但右侧随 $k\to\infty$ 趋零，故初始距离为零；由初值问题唯一性知两解相同。

</div>

<div data-mb-solution="ch165-ex04-answer" data-mb-for="ch165-ex04">

对周期解 $r'=RQe_2,v_p=Qw_p$，正交变换保持内积，故 $\langle v_p,r'\rangle=R\langle w_p,e_2\rangle=a^2\lambda_p$ 与转角无关。对一周期积分得

$$
W=2\pi a^2\lambda_p=2\pi a\sqrt{R^2-a^2}.
$$

另由习题2 play 圆周半径 $\sqrt{R^2-a^2}$，故一个周期内总变差等于周长 $2\pi\sqrt{R^2-a^2}$。球的支持函数为 $a\|\cdot\|$，第163章能量恒等式中 stop 的周期储能变化为零，耗散为 $a$ 乘该总变差，亦得同一 $W$。若 $R=a+\delta$、$\delta>0$ 趋零，则
$\sqrt{R^2-a^2}=\sqrt{2a\delta+\delta^2}\sim\sqrt{2a\delta}$，故 $W\sim2\pi a\sqrt{2a\delta}$。指数衰减率 $\lambda_p/2=\sqrt{2a\delta+\delta^2}/(2a)\to0$，故临界半径不具有上述超临界指数衰减率的统一保证。

</div>

<div data-mb-solution="ch165-ex05-answer" data-mb-for="ch165-ex05">

在平面上 $\sup_t\|r(t)-c\|=R+\|c\|$：三角不等式给出上界，取与 $c$ 反向的圆周点达到此界，若 $c=0$ 或 $R=0$ 同样成立。所以 $u_c=c$、$v_c=r-c$ 可行当且仅当 $\|c\|\le a-R$，因 $u_c'=0$ 满足法锥包含式且具有周期性。

若 $R\le a$，选 $c=0$ 作为这样的参考。对任何周期 play $u$，由 $\|r\|\le a$，当 $u'\ne0$ 时 $u'=\|u'\|v/a,\|v\|=a$，故
由 $v-r=-u$ 及球形内积恒等式，有 $\langle v-r,u'\rangle\ge\|u'\|\|v-r\|^2/(2a)$，包含 $u'=0$ 情形，故 $\tfrac12(\|u\|^2)'\le-\|u'\|\|u\|^2/(2a)$。周期积分左端为零，右端非负损失积分为零，于是在 $u\ne0$ 的时刻有 $u'=0$ 几乎处处；在 $u=0$ 的集合上由每个坐标的零集导数引理（有限个零测例外的并仍为零测）亦知导数几乎处处为零。故 $u$ 为常数，且由可行性 $\|u\|\le a-R$。$R<a$ 时周期解通常非唯一，$R=a$ 时唯一常零 play，均无周期耗散。临界非指数吸引可直接构造：$R=a$ 时取 $\phi_0\in(0,\pi)$、$b=\cot(\phi_0/2)>0$、$\phi(t)=2\arctan((t+b)^{-1})$，令 $w=a(\cos\phi\,e_1+\sin\phi\,e_2)$，$\lambda=\sin\phi$。由 $\phi'=\cos\phi-1$，共转微分方程满足 $w'=ae_2-Jw-\lambda w$，且 $\|w\|=a,\lambda>0$，故 $v=Q(t)w$ 为真实 stop；距离唯一周期解 $r$ 的误差为 $2a/\sqrt{1+(t+b)^2}$，渐近于 $2a/t$，证明不能为全部临界轨道给出正指数衰减界。

</div>

## 第一百六十六章

<div data-mb-solution="ch166-ex01-answer" data-mb-for="ch166-ex01">

由第163章对同一输入的初值稳定性，

$$
\|\mathcal P(v_0)-\mathcal P(\widetilde v_0)\|
=\|v(T;v_0)-v(T;\widetilde v_0)\|
\le\|v_0-\widetilde v_0\|.
$$

所以 $\mathcal P$ 连续，由状态约束知其将球 $C$ 到自身。在有限维空间中该闭球为紧凸集，由 Brouwer 不动点定理得不动点 $v_p^0$。令从该点出发的唯一解为 $v_p$，则 $v_p(T)=v_p(0)$。由于 $r(t+T)=r(t)$ 且两条路径 $t\mapsto v_p(t+T)$、$v_p(t)$ 满足相同的包含式与初值条件，唯一性推出二者相等。于是 $u_p=r-v_p$ 亦为周期解。反之，每个周期解的初值均为不动点。有限维紧性用于紧球上的 Brouwer 不动点定理，以及后续强收敛子列的提取；一般无限维闭球不具备此强紧性。

</div>

<div data-mb-solution="ch166-ex02-answer" data-mb-for="ch166-ex02">

若 $u'\ne0$ 则 $\|v\|=a$、$u'=(\|u'\|/a)v$，从而

$$
\langle v-\widetilde v,u'\rangle
=\frac{\|u'\|}{2a}
\left(\|v-\widetilde v\|^2+a^2-\|\widetilde v\|^2\right)
\ge\frac{\|u'\|}{2a}\|v-\widetilde v\|^2.
$$

若 $u'=0$ 则两端均为零。同理
$\langle\widetilde v-v,\widetilde u'\rangle\ge\|\widetilde u'\|\|v-\widetilde v\|^2/(2a)$。两不等式相加，并由输入相同 $v'-\widetilde v'=-(u'-\widetilde u')$，得平方距离 $D(t)$ 满足 $D'(t)\le-(\|u'\|+\|\widetilde u'\|)D(t)/a$。由于各导数可积、$D$ 绝对连续，乘积分因子 $\exp(a^{-1}\int_0^t(\|u'\|+\|\widetilde u'\|))$ 所得乘积为非增函数。因此

$$
\|v(t)-\widetilde v(t)\|
\le\|v_0-\widetilde v_0\|
\exp[-(\operatorname{Var}_{[0,t]}u+\operatorname{Var}_{[0,t]}\widetilde u)/(2a)].
$$

由于证明仅涉及平方距离，零距离处也适用，无需除以距离。

</div>

<div data-mb-solution="ch166-ex03-answer" data-mb-for="ch166-ex03">

假设 $D_*=\varnothing$。由习题1知存在周期解 $v_p,u_p$，且 $L_p=\operatorname{Var}_{[0,T]}u_p>0$，否则绝对连续轨道 $u_p$ 为常数 $c$，由状态约束得 $c\in D_*$。由习题2的估计，比较任意初始解与周期解，仅保留周期解的累计变差，得时刻 $kT$ 的状态差范数不超过 $e^{-kL_p/(2a)}\|v_0-v_p(0)\|$。若另一周期解存在，两周期轨道间的初始距离在每周期重复，但上界趋于零，故初始距离为零，根据初值唯一性知两解相同。对于周期内时刻 $\tau\in[0,T]$，应用同输入非扩张性，得到第 $k$ 周期内的一致误差不超过上述界。play 状态差的范数亦相同。

令 $\rho=\inf_c\sup_t\|r(t)-c\|$。上确界函数关于 $c$ 连续且随 $\|c\|$ 趋于无穷的函数，在有限维空间上达到极小值，故 $D_*=\varnothing$ 等价于 $\rho>a$。由 $u_p(t)$ 的周期性知$\|u_p(t)-u_p(0)\|$ 不超过沿本周期从初值至时刻 $t$ 的前向、反向两段路径长度中较小者，至多 $L_p/2$。对任意 $t$，

$$
\|r(t)-u_p(0)\|\le\|v_p(t)\|+\|u_p(t)-u_p(0)\|
\le a+L_p/2.
$$

因此 $\rho\le a+L_p/2$，即 $L_p\ge2(\rho-a)$。代入指数估计，得到仅依赖轨迹包围球半径的逐周期衰减因子上界 $e^{-k(\rho-a)/a}$。

</div>

<div data-mb-solution="ch166-ex04-answer" data-mb-for="ch166-ex04">

取 $c\in D_*$，$u_c=c,v_c=r-c$ 是可行的参考解，且 $\mathcal P$ 的不动点为 $z=r(0)-c$。由加强距离控制，

$$
\frac12(\|u-c\|^2)'\le-\|u'\|\|u-c\|^2/(2a).
$$

若 $u$ 周期，则在一周期内积分，左端为零，故 $\|u'\|\|u-c\|^2=0$ 几乎处处；在 $u\ne c$ 时 $u'=0$，在 $u=c$ 时由绝对连续函数的零集合导数性质同样可知导数为零。故 $u$ 必为常数，再由约束知该值属于 $D_*$。反之，任意 $c\in D_*$ 都给弹性周期解。

对任意初始 $v_0$，写 $v_k=\mathcal P^kv_0$。到任意不动点的距离均非增。取上述不动点 $z$，由闭球的紧性取收敛子列 $v_{k_j}\to\bar v$；由连续性得 $v_{k_j+1}\to\mathcal P(\bar v)$。由于两个子列到 $z$ 的距离都趋于同一非增距离序列的极限，$\|\bar v-z\|=\|\mathcal P(\bar v)-z\|$。以 $\bar v$ 为初值，将相应轨道与参考轨道比较并在一圈上积分上述微分不等式，左端为零，于是与周期情形同样得到该轨道在整个周期内的 play 为常值。因输入周期，stop 周期首尾状态相同，即 $\bar v$ 为不动点。再以 $\bar v$ 为比较不动点，$\|v_k-\bar v\|$ 非增，且有趋零子列，故全序列趋零。以常数 $\bar c=r(0)-\bar v$ 的周期解比较，周期内的非扩张性给出

$$
\sup_{0\le\tau\le T}\|u(kT+\tau)-\bar c\|\le\|v_k-\bar v\|\to0 .
$$

因此从任意初值逐周期收敛到某个弹性周期解；该结论未主张极限为初始状态到交集的度量投影。

</div>

<div data-mb-solution="ch166-ex05-answer" data-mb-for="ch166-ex05">

每个周期的输入导数是 $r'(\tau)$ 的周期平移。对任一参考周期解 $v_*$，定义 $W_*=\int_0^T\langle v_*,r'\rangle$，由 Cauchy–Schwarz 不等式与积分估计，

$$
|W_k-W_*|\le\operatorname{Var}_{[0,T]}r\,
\sup_{0\le\tau\le T}\|v(kT+\tau)-v_*(\tau)\|.
$$

当弹性交集为空，取习题3的唯一周期解，右端指数趋于零。第163章能量恒等式中的储能差在周期上为零，故 $W_*=a\operatorname{Var}u_p=aL_p\ge2a(\rho-a)>0$。因而实际输入功逐周期收敛至该正耗散。若弹性交集非空，习题4的极限周期轨道为 $v_*(\tau)=r(\tau)-\bar c$，其功为
$\frac12(\|r(T)-\bar c\|^2-\|r(0)-\bar c\|^2)=0$，上述估计右端亦趋于零。且周期首点状态 $v_k$ 收敛，所以实际每周期储能差 $\frac12(\|v_{k+1}\|^2-\|v_k\|^2)\to0$。利用精确等式
由精确能量恒等式 $W_k=\frac12(\|v_{k+1}\|^2-\|v_k\|^2)+a\operatorname{Var}_{[kT,(k+1)T]}u$，空交集情形下，记周期轨道误差 $E_k=\sup_{0\le t\le T}\|v(kT+t)-v_p(t)\|$；由于两状态范数不超过 $a$ 且参考周期储能差为零，实际周期储能差的绝对值不超过 $2aE_k$。因此 $|\operatorname{Var}_{[kT,(k+1)T]}u-L_p|\le(\operatorname{Var}_{[0,T]}r/a+2)E_k$，随 $k$ 指数趋零。交集非空情形下，$W_k\to0$ 且储能差趋零，故由同一精确等式知每周期 play 变差趋零。

</div>

## 第一百六十七章

<div data-mb-solution="ch167-ex01-answer" data-mb-for="ch167-ex01">

在区间内点 $t$ 处，法向量 $n$ 对所有 $w(t+h)\in C$ 满足 $\langle n,w(t+h)-w(t)\rangle\le0$。对正的 $h$ 作除法并取极限得 $\langle n,w'\rangle\le0$，对负的 $h$ 作除法并取极限得 $\langle n,w'\rangle\ge0$，故该内积为零。对于同输入的两轨道，法锥分别给 $\langle u',v-\widetilde v\rangle\ge0$、$\langle\widetilde u',\widetilde v-v\rangle\ge0$，而

$$
\frac12(\|v-\widetilde v\|^2)'=
-\langle u',v-\widetilde v\rangle
-\langle\widetilde u',\widetilde v-v\rangle.
$$

若端点距离相同，则距离在整个时间区间恒定，导数几乎处处为零，两非负内积项均为零。于是对任意 $z\in C$，$\langle u',z-\widetilde v\rangle=\langle u',z-v\rangle\le0$，即 $u'\in N_C(\widetilde v)$；同理 $\widetilde u'\in N_C(v)$。切向正交性质对两个路径和两个法锥元素同时成立，给出 $\langle u'-\widetilde u',v'-\widetilde v'\rangle=0$。而 $v'-\widetilde v'=-(u'-\widetilde u')$，所以 $u'=\widetilde u'$ 几乎处处。由绝对连续性得 $v-\widetilde v$ 为常向量。

</div>

<div data-mb-solution="ch167-ex02-answer" data-mb-for="ch167-ex02">

由非扩张性知 $\mathcal P$ 连续；由有限维紧凸集上的 Brouwer 不动点定理存在不动点 $z$。对任意 $x$，有 $\|\mathcal P x-z\|\le\|x-z\|$。若等号成立，则以 $x,z$ 为初值的 stop 轨道在一个周期中保持距离不变，由习题1得常偏移，因此

$$
\mathcal P x-z=\mathcal P x-\mathcal P z=x-z,
$$

即 $\mathcal P x=x$。故任意非不动点到任一固定点距离严格减小。该性质仅比较关于不动点的距离，并不要求不同初值之间在每周期上的距离都按统一系数 $q<1$ 缩小。Banach 收缩会排除多个不动点，但本问题的矩形反例保留整段不动点，故故无须假设周期映射为 Banach 收缩。

</div>

<div data-mb-solution="ch167-ex03-answer" data-mb-for="ch167-ex03">

取任一 $z\in\operatorname{Fix}\mathcal P$。由非扩张性得 $\|x_{k+1}-z\|\le\|x_k-z\|$，故该距离序列具有极限 $\ell$。由有限维紧性，从 $x_k\in C$ 可提取强收敛子列 $x_{k_j}\to x_\infty$；由连续性得 $x_{k_j+1}\to\mathcal P x_\infty$。取极限得 $\|\mathcal P x_\infty-z\|=\|x_\infty-z\|=\ell$，由习题2知 $x_\infty=\mathcal P x_\infty$。再以 $x_\infty$ 为参考不动点，则 $\|x_k-x_\infty\|$ 非增，且沿 $k_j$ 趋于零，故整个距离序列趋零。由于时间平移后的输入相同，所以

$$
\sup_{t\in[0,T]}\|v(kT+t;x_0)-v(t;x_\infty)\|
\le\|x_k-x_\infty\|\to0.
$$

由于 $u=r-v$ 且输入周期，play 轨道亦在每周期内一致收敛。一般无限维有界闭集未必在范数拓扑下紧，故上述紧性论证不能直接推广。

</div>

<div data-mb-solution="ch167-ex04-answer" data-mb-for="ch167-ex04">

两周期轨道在一个周期首尾的距离相同，由等距刚性有 $v_q=v_p+c$，$u_q=u_p-c$；可行性条件给出 $c\in C-v_p(t)$ 对所有 $t$，法锥配对为零给出 $\langle u_p',c\rangle=0$ 几乎处处。反之，若这两个条件成立，则对任意 $z\in C$，

$$
\langle u_p',z-v_p-c\rangle=\langle u_p',z-v_p\rangle\le0.
$$

所以平移后的轨道仍满足包含式且具有周期性，由唯一性知为新初值对应的解。可行偏移为闭凸集的任意交；零配对条件定义的线性子空间是闭的：若 $c_j\to c$，取所有条件成立的共同满测集（可数交），由内积连续性得极限仍满足零配对条件。两者的交包含零，且由 $C-v_p(0)$ 的有界性知其有界。若弹性交集含 $b$，有周期解 $u\equiv b$；其他周期解与它速度一致，因而亦为常值，反向则由可行性知其常值在交集中。由所有周期解具有共同 play 速度可知它们具有相同的功 $W_p=\int_0^T\sigma_C(u_p')dt$。对任意初值，第3节确定的极限周期解为 $v_\infty$，实际每周期的功与其周期功之差的绝对值不超过 $\sup_{t\in[0,T]}\|v(kT+t)-v_\infty(t)\|\int_0^T\|r'\|dt$，故趋零。故长期周期功与初值无关。

</div>

<div data-mb-solution="ch167-ex05-answer" data-mb-for="ch167-ex05">

矩形法锥解按坐标解耦。第一坐标在上升的前半周期为 $\min(a,q+w)$，由于 $q+L>a$，末态为 $a$；在下降的后半周期为 $\max(-a,a+w-L)$，由于 $a-L<-a$，末端到 $-a$。第二输入坐标为零，恒定 stop $z$、常值 play $-z$ 满足关系由唯一性知其为该坐标的解。故 $\mathcal P(q,z)=(-a,z)$，不动点集为 $\{-a\}\times[-b,b]$。在周期初值 $(-a,z)$，上升中的 stop 从 $-a$ 移到 $a$ 后，剩余输入增量 $L-2a$ 转化为 play 的增量；下降阶段 play 的净变化为 $-(L-2a)$。每周期总变差为 $2(L-2a)$，而支持函数为 $\sigma_C(n)=a|n_1|+b|n_2|$，所以周期功为 $2a(L-2a)$。弹性交集为空，因为在第一坐标，一个固定常数不能同时使 $0$ 和 $L$ 的输入残差处于 $[-a,a]$。然而周期不动点不唯一。该例否定了将球形“空交集蕴含唯一塑性吸引子”推广至任意凸集的命题。

</div>

## 第一百六十八章

<div data-mb-solution="ch168-ex01-answer" data-mb-for="ch168-ex01">

对固定 $0<s\le\operatorname{diam}C$，满足 $v,w\in C$、$\|v-w\|\ge s$ 的二元组构成非空紧集。中点运算连续，故像紧；严格凸性使其包含于 $C$ 的内部，因而到闭补集 $\mathbb R^d\setminus\operatorname{int} C$ 的距离具有正最小值。以该最小值的一半为半径，所有中点闭球都包含于 $C$，所以 $\delta_C(s)>0$。若 $n\ne0$，根据内缩量定义及半径可行集闭性，

$$
\frac{v+w}{2}+\delta_C(\|v-w\|)n/\|n\|\in C .
$$

对该点应用 $n\in N_C(v)$，得 $-\langle n,v-w\rangle/2+\delta_C(\|v-w\|)\|n\|\le0$，即加强法锥不等式。$n=0$ 或 $v=w$ 时不等式亦成立。

</div>

<div data-mb-solution="ch168-ex02-answer" data-mb-for="ch168-ex02">

分别对两个配对 $(v,\widetilde v,u')$ 和 $(\widetilde v,v,\widetilde u')$，应用加强型法锥不等式，代入平方距离导数恒等式得

$$
(d^2)'=-2\langle u',v-\widetilde v\rangle
-2\langle\widetilde u',\widetilde v-v\rangle
\le-4\delta_C(d)(\|u'\|+\|\widetilde u'\|).
$$

周期解的存在性由第167章已证。若弹性交集为空，任一周期 play 都非恒定，因此相应绝对连续 play 轨道的长度 $L_p>0$。若两周期解不同，则 $d$ 单调非增且周期首尾相等，故 $d\equiv d_0>0$；在一个周期内积分得 $0\le-4\delta_C(d_0)L_p<0$，矛盾。于是周期解唯一，第167章的一般收敛定理进一步给出任意初值的全局吸引性。另一方面，若弹性交集非空，则每个交集元素对应一条合法弹性周期解。例如恒为零的输入和单位闭球给交集为单位闭球，屈服集严格凸但具有无穷多常值 play 周期解。故严格凸性加空交集是塑性周期解唯一性的充分条件。

</div>

<div data-mb-solution="ch168-ex03-answer" data-mb-for="ch168-ex03">

因 $D(t)=r(t)-C$，距离满足 $|\operatorname{dist}(a,D(t))-\operatorname{dist}(b,D(s))|\le\|a-b\|+\|r(t)-r(s)\|$。故在紧时间区间最大值达到，最大距离函数关于 $a$ 连续，在紧集 $D(0)$ 上有极小点。若交集非空，利用其中一个点得 $\Delta=0$；若 $\Delta=0$，达到极小的点对所有 $D(t)$ 距离为零，因闭性属于全部集合，故空交集等价于 $\Delta>0$。参考周期轨道的闭合性给 $\|u_p(t)-u_p(0)\|\le\min(\operatorname{Var}_{[0,t]}u_p,\operatorname{Var}_{[t,T]}u_p)\le L_p/2$，由 $u_p(t)\in D(t)$ 及极小值定义知 $\Delta\le L_p/2$。若 $a_0\overline B\subset C$，则 $\sigma_C(n)\ge a_0\|n\|$（取 $n$ 方向球面点，$n=0$ 时等式成立），故 $W_p\ge a_0L_p\ge2a_0\Delta$。更一般地，若 $c_*+a_*\overline B\subset C$ 但内球并非以零为心，则 $\sigma_C(n)\ge\langle c_*,n\rangle+a_*\|n\|$；在周期上 $\int_0^T\langle c_*,u_p'\rangle=0$，仍有 $W_p\ge a_*L_p\ge2a_*\Delta$。

</div>

<div data-mb-solution="ch168-ex04-answer" data-mb-for="ch168-ex04">

在 $\Delta>0$ 时取唯一周期解作为参考，置 $h=d^2$，则 $h'\le-4\beta\|u_p'\|h^{p/2}$，其中 $h$ 绝对连续且非增。若 $p=2$，令积分因子 $E(t)=\exp(4\beta\int_0^t\|u_p'\|)$，有 $(Eh)'\le0$，所以

$$
d(kT)\le d(0)e^{-2\beta k L_p}\le d(0)e^{-4\beta k\Delta}.
$$

若 $p>2$，记 $\alpha=p/2-1$，仅在 $h$ 严格为正的闭时间区间内使用链式法则（此时具有正的最小值），得 $(h^{-\alpha})'\ge4\alpha\beta\|u_p'\|$。积分后
$h(t)^{-\alpha}\ge h(0)^{-\alpha}+4\alpha\beta V_p(t)$，取负幂并开平方即

$$
d(kT)\le[d(0)^{-(p-2)}+2\beta(p-2)kL_p]^{-1/(p-2)}
\le[d(0)^{-(p-2)}+4\beta(p-2)k\Delta]^{-1/(p-2)} .
$$

初始距离为零则由非增性知恒为零；在有限时刻首次降至零后亦恒为零，因此不需要在零处对负幂求导。由非增性，$kT$ 的上界可控制随后一个周期内的最大误差。

</div>

<div data-mb-solution="ch168-ex05-answer" data-mb-for="ch168-ex05">

对椭球令 $u=A^{-1}v,z=A^{-1}w$，平行四边形恒等式给出 $\|(u+z)/2\|\le\sqrt{1-\|u-z\|^2/4}$。因 $1-\sqrt{1-b}\ge b/2$（$0\le b\le1$），单位球内缩半径不小于 $\|u-z\|^2/8$。线性变换将此球映为包含半径至少为原半径乘以 $m$ 的欧氏闭球，因为 $\|A^{-1}\|=1/m$。而 $\|u-z\|\ge\|v-w\|/M$，故 $\delta_C(s)\ge ms^2/(8M^2)$。当 $\Delta>0$，逐周期指数误差界为 $d(0)\exp[-mk\Delta/(2M^2)]$。

对 $\ell^p$ 球，设 $x=|(a+b)/2|,y=|(a-b)/2|$ 交换二者可设 $x\ge y$，则 $\{|a|,|b|\}=\{x+y,x-y\}$，函数

$$
F(x)=(x+y)^p+(x-y)^p-2x^p-2y^p
$$

具有 $F'(x)\ge0$（由 $t^{p-1}$ 凸性），且 $F(y)=(2^p-4)y^p\ge0$。于是逐坐标求和给 $\|(v+w)/2\|_p^p+2^{-p}\|v-w\|_p^p\le1$。凹函数的切线估计 $(1-t)^{1/p}\le1-t/p$ 给出中点处 $\ell^p$ 内缩半径不小于 $2^{-p}\|v-w\|_p^p/p$。该半径内的任意欧氏扰动，其 $\ell^p$ 范数不超过该半径，故相应欧氏闭球亦包含于屈服集。由 Hölder 不等式 $\|v-w\|_p\ge d^{1/p-1/2}\|v-w\|_2$，得 $\beta=2^{-p}d^{1-p/2}/p$ 是可取常数。对 $p>2$、$d(0)>0$ 的空弹性交集的周期输入，代入习题4的估计得

$$
d(kT)\le
[d(0)^{-(p-2)}+2^{2-p}(p-2)d^{1-p/2} k\Delta/p]^{-1/(p-2)}.
$$

这是由幂型内缩条件获得的误差衰减上界，不等同于任意输入的精确收敛阶。还可检验 $p>2,d\ge2$ 时内缩的 $p$ 次阶在几何上不可普遍改成二次：取球面点 $v=((1-t^p)^{1/p},t,0,\ldots,0)$、$w=((1-t^p)^{1/p},-t,0,\ldots,0)$（$0<t<1$），则点对距离为 $2t$。中点处的闭球可行半径至多 $1-(1-t^p)^{1/p}\sim t^p/p$，由内缩量定义，$\delta_C(2t)/(2t)^2\to0$，故不存在正的统一二次内缩常数。

</div>

## 第一百六十九章

<div data-mb-solution="ch169-ex01-answer" data-mb-for="ch169-ex01">

对同一凸集投影 $x^+=P_Cx,p^+=P_Cp$，由法锥刻画，$a=x-x^+\in N_C(x^+)$、$b=p-p^+\in N_C(p^+)$，故 $\langle a-b,x^+-p^+\rangle\ge0$。展开 $x-p=(x^+-p^+)+(a-b)$ 得

$$
\|x-p\|^2-\|x^+-p^+\|^2
=\|a-b\|^2+2\langle a-b,x^+-p^+\rangle\ge0 .
$$

在同一节点集合序列的两个轨道上应用并求和，得到第2节的精确恒等式；若首尾距离相等，则和的每项都非负，故每个 $\|a_i-b_i\|^2=0$。这使 $x_{i-1}-p_{i-1}=x_i-p_i$，因而相对偏移全周期恒定。取 $p$ 为周期轨道起点，若 $\|\mathcal P_hx-p\|=\|x-p\|$，便有 $x_N-p_N=x_0-p_0$，$p_N=p_0$ 得 $x_N=x_0$。故任何非固定点到任一固定点距离严格下降。

</div>

<div data-mb-solution="ch169-ex02-answer" data-mb-for="ch169-ex02">

单周期映射由非扩张投影复合而连续非扩张，且映射紧凸集 $C_0$ 到自身，由 Brouwer 不动点定理可知存在不动点 $p$。给初值轨道的周期起点 $x^{(k)}$，到 $p$ 的距离非增，因而收敛；由紧性选取强收敛子列，其极限为 $a$，其后继子列收敛于 $\mathcal P_h a$，两者到 $p$ 的距离相等，解答1得 $\mathcal P_h a=a$。以 $a$ 为参考的距离也非增且沿子列收敛于零，故整个序列收敛于 $a$。周期内每一投影非扩张，故每个节点误差不超过周期起点误差。

固定参考周期轨道 $p_i$，另一周期轨道首尾距离相同，解答1得 $x_i=p_i+c$、$a_i=b_i$。因两节点可行且 $b_i$ 同时属于 $N_{C_i}(p_i)$ 和 $N_{C_i}(p_i+c)$，代入彼此节点得 $\langle b_i,c\rangle=0$。反之，若 $p_i+c\in C_i$ 且 $\langle b_i,c\rangle=0$ 对 $1\le i\le N$ 成立，则对任意 $z\in C_i$ 有 $\langle b_i,z-p_i-c\rangle=\langle b_i,z-p_i\rangle\le0$，故 $p_i+c=P_{C_i}(p_{i-1}+c)$；由 $p_N=p_0$ 与 $C_N=C_0$ 连同端点可行性知这是周期轨道，故这些条件给出精确偏移集合。若共同交集非空，任一交集点为常值参考轨道；全部周期轨道与其逐步位移相同，均为常值，而常值轨道必在共同交集内，故固定点集正是共同交集。若交集为空，一般亦可能非唯一，例如 $C_0=C_2=[0,1]\times[-1,1]$、$C_1=[2,3]\times[-1,1]$ 时投影复合将 $(x,y)$ 送至 $(1,y)$，其固定点集整条线段 $\{1\}\times[-1,1]$。

</div>

<div data-mb-solution="ch169-ex03-answer" data-mb-for="ch169-ex03">

对两轨道的第 $i$ 步，利用第168章加强型法锥配对不等式于平移后的同一凸体 $C_i$，得到

$$
\langle a_i,x_i-p_i\rangle\ge2\|a_i\|\delta_C(d_i),\quad
\langle b_i,p_i-x_i\rangle\ge2\|b_i\|\delta_C(d_i).
$$

相加并代入解答1的距离恒等式，有 $d_{i-1}^2-d_i^2\ge\|a_i-b_i\|^2+4\delta_C(d_i)(\|a_i\|+\|b_i\|)$。若交集为空，周期参考轨道的位移不能全为零，故 $L_p>0$。若另一个不同的周期轨道存在，首尾距离相同，由解答1等距刚性及非增性，全部节点距离恒为某个 $d_0>0$。逐项求和并仅保留参考残差范数项得到 $0\ge4\delta_C(d_0)L_p$，严格凸性使右端严格正，矛盾。结合 Brouwer 存在性给唯一性，解答2给所有初值的吸引。

</div>

<div data-mb-solution="ch169-ex04-answer" data-mb-for="ch169-ex04">

由于有限个距离函数连续、$C_0$ 紧，$\Delta_h$ 的最小值达到，且值为零当且仅当有共同交集元素。任一轨道 $x_i\in C_i$，故 $\operatorname{dist}(x_0,C_i)\le\|x_i-x_0\|\le\sum_{j\le i}\|a_j\|\le L_x$。取最大值再应用 $\Delta_h$ 的极小值的定义得到 $L_x\ge\Delta_h$。若轨道周期，相同位移可沿两个方向各自上界，最短弧长不超过总长度的一半，故 $L_p\ge2\Delta_h$。当 $\delta_C(s)\ge\beta s^2$，解答3的距离估计给出 $d_{i-1}^2\ge(1+4\beta\|b_i\|)d_i^2$，相乘得

$$
d_N\le d_0[\prod_i(1+4\beta\|b_i\|)]^{-1/2}
\le d_0(1+4\beta L_p)^{-1/2}.
$$

对参考轨道任意（不必周期），仍有 $L_p\ge\Delta_h$，故 $\|\mathcal P_hx-\mathcal P_hp\|\le(1+4\beta\Delta_h)^{-1/2}\|x-p\|$。在 $\Delta_h>0$ 时为一致收缩；对周期参考还可使用较强的 $L_p\ge2\Delta_h$。

</div>

<div data-mb-solution="ch169-ex05-answer" data-mb-for="ch169-ex05">

在 $\beta>0,p>2,\Delta_h>0$ 时，设 $z_k$ 为第 $k$ 圈起点到唯一周期轨道的距离平方。由解答3的距离非增及 $\delta_C(s)\ge\beta s^p$，第 $k$ 圈每个节点的距离至少为终点距离 $z_{k+1}^{1/2}$，逐步求和给 $z_k-z_{k+1}\ge A z_{k+1}^{1+\alpha}$，其中 $A=4\beta L_p>0$，$\alpha=(p-2)/2>0$。若某项为零，则非增性使以后恒零。正的情形，若 $z_{k+1}\ge z_k/2$，则

$$
z_{k+1}^{-\alpha}-z_k^{-\alpha}
=\alpha\int_{z_{k+1}}^{z_k}t^{-\alpha-1}dt
\ge\alpha z_k^{-\alpha-1}A z_{k+1}^{1+\alpha}
\ge \alpha A 2^{-1-\alpha}.
$$

若 $z_{k+1}<z_k/2$，差严格大于 $(2^\alpha-1)z_k^{-\alpha}$，由 $z_k\le z_0$ 又不小于 $(2^\alpha-1)z_0^{-\alpha}$。取两下界较小值 $c_*>0$，逐周期求和得 $z_k^{-\alpha}\ge z_0^{-\alpha}+kc_*$。开平方得距离 $\le(z_0^{-\alpha}+kc_*)^{-1/(2\alpha)}=O(k^{-1/(p-2)})$。周期内距离不超过相应起点距离，故也受同一界控制。

</div>

## 第一百七十章

<div data-mb-solution="ch170-ex01-answer" data-mb-for="ch170-ex01">

由第157章，输入变差时钟长度 $V_r$，最大时钟网格宽度 $h$，物理时间追赶插值满足 $\sup_{0\le t\le T}\|u_h(t;x)-u(t;x)\|\le e_h=\sqrt{8V_rh}+h$，且常数不依赖初值 $x\in D(0)$。取 $t=T$ 即 $\sup_x\|P_h(x)-P(x)\|\le e_h$。若 $a_j=P_{h_j}a_j$、$h_j\to0$，取紧集 $D(0)$ 中任一收敛子列 $a_j\to a$。非扩张性给

$$
\|P(a)-a\|\le \|P(a)-P(a_j)\|+\|P(a_j)-P_{h_j}(a_j)\|+\|a_j-a\|
\le2\|a_j-a\|+e_{h_j}\to0 .
$$

故每个聚点均为连续固定点；由 $D(0)$ 紧进一步得到离散固定点到连续固定点集合的最大距离趋零（否则取正距离下界的反例序列并取子列）。若连续固定点唯一 $a_*$，则任取的离散固定点均收敛至它。若连续弹性交集非空，则每个连续固定点（由第167章等于交集元素）亦为所有离散映射固定点，反向的集合距离恒为零。再对从 $a_j$ 出发的连续轨道使用一圈误差估计，并应用连续轨道对初值的非扩张性，即
$\sup_t\|u_{h_j}(t;a_j)-u(t;a_*)\|\le e_{h_j}+\|a_j-a_*\|\to0$。

</div>

<div data-mb-solution="ch170-ex02-answer" data-mb-for="ch170-ex02">

节点是连续时刻的子集，故 $\Delta_h\le\Delta$。对任意 $t$，在其网格区间选左端点 $t_i$，由输入变差界 $d_H(D(t),D(t_i))\le h$，得 $\operatorname{dist}(a,D(t))\le\operatorname{dist}(a,D(t_i))+h$。依次取最大与最小，得 $\Delta\le\Delta_h+h$。因此在 $\Delta>0$ 且 $h\le\Delta/2$ 时 $\Delta_h\ge\Delta/2>0$。反射平移不改变中点内缩量，由第169章离散统一收缩给 $q_h=(1+4\beta\Delta_h)^{-1/2}\le(1+2\beta\Delta)^{-1/2}$。连续情况下任一从 $y\in D(0)$ 出发的参考轨道 $p(t)$ 满足 $p(t)\in D(t)$，故其一圈变差至少为 $\max_t\|p(t)-y\|\ge\max_t\operatorname{dist}(y,D(t))\ge\Delta$。第168章二次内缩距离式给两个任意同输入解间的终点距离不超过初始距离乘 $\exp(-2\beta\int_0^T\|p'\|dt)\le e^{-2\beta\Delta}$，故 $q=e^{-2\beta\Delta}<1$ 是连续一圈映射的统一收缩常数。

</div>

<div data-mb-solution="ch170-ex03-answer" data-mb-for="ch170-ex03">

第3节条件下两种单周期映射均收缩（离散需 $h<\Delta$），故各有唯一不动点。利用固定点方程并加减 $P(a_h)$，

$$
\|a_h-a_*\|=\|P_h(a_h)-P(a_*)\|\le e_h+q\|a_h-a_*\|,
$$

即 $\|a_h-a_*\|\le e_h/(1-q)$。任意起点的周期轨道满足 $y_{k+1}=P_hy_k,x_{k+1}=Px_k$，同一三角估计给 $\|y_{k+1}-x_{k+1}\|\le e_h+q\|y_k-x_k\|$，递推求和得

$$
\|y_k-x_k\|\le q^k\|y_0-x_0\|+(1-q^k)e_h/(1-q).
$$

相同起点时所有周期末误差不超过 $e_h/(1-q)$，周期内加 $e_h$ 即得整时间一致界。严格正的几何间隙和二次内缩确保 $q<1$，从而可以几何求和；若仅知非扩张（$q=1$），这一递推至多得 $k e_h$ 的累加误差，不能用于无限时间一致界。

</div>

<div data-mb-solution="ch170-ex04-answer" data-mb-for="ch170-ex04">

投影方程 $u_i=P_{D(t_i)}u_{i-1}$ 给 $u_{i-1}-u_i\in N_{D(t_i)}(u_i)$。由 $D(t_i)=r_i-C$，其法锥为 $-N_C(v_i)$，故 $\Delta u_i\in N_C(v_i)$、$\langle v_i,\Delta u_i\rangle=\sigma_C(\Delta u_i)$，因为此内积在 $C$ 上达到支持函数。又 $\Delta r_i=\Delta u_i+\Delta v_i$，且

$$
\langle v_i,\Delta v_i\rangle
=\tfrac12(\|v_i\|^2-\|v_{i-1}\|^2+\|\Delta v_i\|^2).
$$

代入离散功并求和，

$$
W_h=\sum_i\langle v_i,\Delta r_i\rangle
=\sum_i\sigma_C(\Delta u_i)
+\tfrac12(\|v_N\|^2-\|v_0\|^2)
+\tfrac12\sum_i\|\Delta v_i\|^2 .
$$

周期轨道有 $u_N=u_0,r_N=r_0$，故 $v_N=v_0$，中间储能项消失。离散余项非负，且 $0\in C$ 保证支持函数耗散非负。该额外余项确可为正：取 $C=[-1,1]$、$r_0=0,r_1=1/2,r_2=0$，常值零 play 满足各投影等式，故塑性项为零，$W_h=1/4=\frac12[(1/2)^2+(-1/2)^2]$，而对应连续弹性周期功为零。

</div>

<div data-mb-solution="ch170-ex05-answer" data-mb-for="ch170-ex05">

设唯一连续周期状态为 $u_p$，$v_p=r-u_p$。节点一致逼近给 $\xi_h=\max_i\|v_i-v_p(t_i)\|\to0$。因 $|\Delta r_i|$ 受输入变差控制，且 $u_p$ 的速度也受同一控制，所以小区间内 $\|v_p(t_i)-v_p(t)\|\le2h$。由 $\Delta r_i=\int_{t_{i-1}}^{t_i}r'(t)dt$，

$$
|W_h-\int_0^T\langle v_p,r'\rangle|
\le\sum_i\int_{t_{i-1}}^{t_i}(\xi_h+2h)\|r'\|dt
=V_r(\xi_h+2h)\to0 .
$$

另一方面 $u_{i-1}+\Delta r_i\in D(t_i)$，投影最近点性质给 $\|\Delta u_i\|\le\|\Delta r_i\|$。由反射平移的投影表达，$v_i=P_C(v_{i-1}+\Delta r_i)$，而 $v_{i-1}=P_C(v_{i-1})$，因此非扩张性给 $\|\Delta v_i\|\le\|\Delta r_i\|$，特别有较宽松的 $\|\Delta v_i\|\le2\|\Delta r_i\|$。利用 $\max_i\|\Delta r_i\|\le h$、$\sum_i\|\Delta r_i\|\le V_r$，得

$$
\tfrac12\sum_i\|\Delta v_i\|^2\le2hV_r\to0 .
$$

由解答4的周期功式，离散支持函数耗散趋于连续周期功；第163章连续功式再给其等于 $\int_0^T\sigma_C(u_p')dt$。对球 $C=a\overline B$，支持函数为 $a\|\cdot\|$，除以 $a>0$ 就得到离散周期 play 路径长度 $\sum_i\|\Delta u_i\|\to\int_0^T\|u_p'\|dt$。这是借功平衡式得到的总变差收敛，并非只凭一致函数收敛得到。

</div>


## 第一百七十一章

<div data-mb-solution="ch171-ex01-answer" data-mb-for="ch171-ex01">

对任一可行初值 $a\in D(0)$，解满足 $u(t)\in D(t)$，于是 $\operatorname{dist}(a,D(t))\le\|u(t)-a\|\le\int_0^T\|u'\|$。对时间取最大值后再用 $\Delta$ 的定义，得到任意单周期长度至少 $\Delta$。对于两解，由第168章的中点内缩法锥配对和 play、stop 距离相等，得到 $(d^2)'\le-4\beta d^p(\|u_a'\|+\|u_b'\|)$，因此 $d$ 非增。积分中用 $d(t)\ge d_1$，并仅保留第一条解的长度，得

$$
d_0^2-d_1^2\ge4\beta d_1^p\int_0^T\|u_a'\|dt\ge4\beta\Delta d_1^p=A d_1^p.
$$

因为 $a,b$ 任意，上式是任意初值的单周期收缩估计，而不仅是到周期解的距离估计。

</div>

<div data-mb-solution="ch171-ex02-answer" data-mb-for="ch171-ex02">

若 $d_0=0$，解唯一性给 $d_1=0$。否则若 $d_1\ge d_0/2$，分式耗散给 $(d_0^2-d_1^2)/(d_0+d_1)\ge A(d_0/2)^p/(2d_0)=A d_0^{p-1}/2^{p+1}$；若 $d_1<d_0/2$，距离差大于 $d_0/2\ge d_0^{p-1}/(2D^{p-2})$。选择 $c$ 不超过两个系数即得 $d_1\le d_0-cd_0^{p-1}$。再限制 $c\le[(p-1)D^{p-2}]^{-1}$，$0\le d\le D$ 上有 $\Phi'(d)=1-c(p-1)d^{p-2}\ge0$，所以 $\Phi$ 非减且 $\Phi(d)\ge\Phi(0)=0$。该限制使下一题可从误差半径边界直接控制整个内部。

</div>

<div data-mb-solution="ch171-ex03-answer" data-mb-for="ch171-ex03">

由单周期偏差 $e$ 和收缩不等式，$d_{k+1}\le\Phi(d_k)+e$。记 $R=(e/c)^{1/(p-1)}$，若 $R\ge D$，则 $d_k\le D$ 已给出所需不变界；若 $R<D$，在 $d_k\le R$ 时由单调性得 $d_{k+1}\le\Phi(R)+e=R$，在 $d_k>R$ 时由 $e<cd_k^{p-1}$ 得 $d_{k+1}\le d_k$。故 $d_k\le\max(d_0,R)$。记 $w_k=(d_k-R)_+$，若 $w_k=0$ 则后续均为零；若 $w_k>0$，对 $s=p-1>1$，比较 $g(w)=(R+w)^s-w^s$ 在0处的值与其非负导数 $s[(R+w)^{s-1}-w^{s-1}]$，有 $(R+w_k)^s\ge R^s+w_k^s$，因此

$$
d_{k+1}-R\le w_k-c[(R+w_k)^{p-1}-R^{p-1}]
\le w_k-cw_k^{p-1}.
$$

右侧非负，因为 $cw_k^{p-2}\le1/(p-1)<1$，故取正部分得 $w_{k+1}\le w_k-cw_k^{p-1}$。设 $\nu=p-2$，仅当 $w_k,w_{k+1}>0$ 时取负幂，用凸函数 $(1-z)^{-\nu}$ 在0处切线下界得 $w_{k+1}^{-\nu}\ge w_k^{-\nu}+\nu c$。逐步求和得 $w_k\le(w_0^{-\nu}+\nu ck)^{-1/\nu}$；若某步降为0，则此后恒为零，仍满足该界。$w_0=0$ 单独处理，无须对0取负幂。$R$ 是不变上界而非真实误差下界；但抽象递推的等号序列 $d_k\equiv R$（当 $0<R\le D$）说明仅由该递推无法保证更小的普遍渐近误差半径。

</div>

<div data-mb-solution="ch171-ex04-answer" data-mb-for="ch171-ex04">

由第170章，$P_h$ 与 $P$ 单周期一致差不超过 $e_h=\sqrt{8V_r h}+h$。连续轨道与重复追赶轨道的周期末点都在 $D(0)$；以相同初值应用解答3，得所有周期末差 $\le R_{e_h}=(e_h/c)^{1/(p-1)}$。对周期内任意时刻，先用连续初值非扩张性比较两个周期起点，再用同初值追赶一致误差 $e_h$，故任意时刻误差 $\le R_{e_h}+e_h=O(h^{1/[2(p-1)]})$。连续周期点 $a_*$ 唯一；离散任一固定点 $a_h$ 存在性由 Brouwer，令 $d=\|a_h-a_*\|$，由两固定点等式，

$$
d\le e_h+\|P(a_h)-P(a_*)\|\le e_h+d-c d^{p-1},
$$

故 $d\le R_{e_h}$。这只需存在并取任意离散固定点，不要求其先验唯一性。如果再用第170章细网格保持严格正的几何间隙，则离散固定点唯一，与所求误差率相容。

</div>

<div data-mb-solution="ch171-ex05-answer" data-mb-for="ch171-ex05">

同一输入下 stop 节点差等于 play 节点差的相反数，因此周期点误差界得 $\max_i\|v_i-v_p(t_i)\|\le R_{e_h}+e_h$。由 $v_p=r-u_p$ 与 $u_p$ 的速度控制，相邻区间内 $\|v_p(t_i)-v_p(t)\|\le2h$。把输入功差写为各区间 $\int\langle v_i-v_p(t),r'(t)\rangle$，其绝对值不超过 $V_r(R_{e_h}+e_h+2h)$。而 $\|\Delta v_i\|\le2\|\Delta r_i\|$ 使数值余项 $\frac12\sum_i\|\Delta v_i\|^2\le2hV_r$。离散周期功等于离散支持函数耗散加该余项，连续周期功恰为连续支持函数耗散，故耗散差界 $V_r(R_{e_h}+e_h+4h)$，渐近阶 $O(h^{1/[2(p-1)]})$。一般一致收敛不蕴含总变差收敛（例如高频小振幅振荡），故不能省略功平衡式及数值余项估计。

</div>

## 第一百七十二章

<div data-mb-solution="ch172-ex01-answer" data-mb-for="ch172-ex01">

因 $v=r-u$，原扫掠方程的法向量 $u'=r'-v'$ 属于 $N_C(v)$，两输入的 stop 状态均在同一固定 $C$ 上。令 $z=v-\widetilde v$，$w=r-r(0)-\widetilde r+\widetilde r(0)$，由法锥的单调性得 $\langle z,u'-\widetilde u'\rangle\ge0$，故 $\frac12(\|z\|^2)'\le\langle z,w'\rangle$。令 $z_\epsilon=(\|z\|^2+\epsilon^2)^{1/2}$，有 $z_\epsilon'\le\|z\|\|w'\|/z_\epsilon\le\|w'\|$，积分后 $\epsilon\downarrow0$ 得距离上界 $\|z(0)\|+\int_0^t\|r'-\widetilde r'\|$。因为固定域方程只使用输入导数，任一输入添加常向量不改变 stop 解；锚定差消除这一不影响模型的常量平移，而且周期输入使 $w(0)=w(T)=0$，便于下一题分部积分。

</div>

<div data-mb-solution="ch172-ex02-answer" data-mb-for="ch172-ex02">

保留导数不等式的配对并积分，由绝对连续分部积分，

$$
\frac12(\|z(t)\|^2-\|z(0)\|^2)
\le\langle z(t),w(t)\rangle-\int_0^t\langle z',w\rangle ds .
$$

两 stop 均属于 $C$，故 $\|z(t)\|\le D$。由 $\|v'\|\le\|r'\|+\|u'\|\le2\|r'\|$，同理另一轨道，故 $\int_0^T\|z'\|\le2(V+\widetilde V)$。还可利用167.1节切向正交性，在共同有效的时刻 $\langle v',u'\rangle=0$，故 $\|r'\|^2=\|v'\|^2+\|u'\|^2$，于是实际上有 $\|v'\|\le\|r'\|$。采用前述较宽松的统一系数并代 $\|w\|_\infty=\delta$，得全时刻平方界 $\|z(t)\|^2\le\|z(0)\|^2+2\delta[D+2(V+\widetilde V)]$。由于 $w(T)=0$，末端项消失，得到 $\|z(T)\|^2\le\|z(0)\|^2+4\delta(V+\widetilde V)$。同初值时取平方根，再分别与解答1的速度差界取最小，得到 $e$ 及 $e_{\rm path}$。

</div>

<div data-mb-solution="ch172-ex03-answer" data-mb-for="ch172-ex03">

stop 初值 $a\in C$ 对应初始 play 值 $r(0)-a$，而移动集合 $D(t)=r(t)-C$，故

$$
\operatorname{dist}(r(0)-a,r(t)-C)
=\inf_{c\in C}\|a+r(t)-r(0)-c\|
=\operatorname{dist}(a+r(t)-r(0),C).
$$

对时间取最大值再对 $a$ 取最小值得所需表达。由于距离函数为 1-Lipschitz，两输入对应的距离函数一致相差不超过 $\delta$；最大及最小均保持一致误差界，故 $|\Delta_r-\Delta_{\widetilde r}|\le\delta$。若 $\Delta_r>0$ 且 $\delta<\Delta_r$，则 $\Delta_{\widetilde r}\ge\Delta_r-\delta>0$，故在严格凸条件下由第168章保留周期解唯一性。临界反例为 $C=[-1,1]$ 上周期三角波峰值2（从0升至2再回零），其弹性交集为 $\{1\}$；将峰值减为 $2-\eta$ 后，交集为 $[1-\eta,1]$，任意小的 $\eta>0$ 即可产生非唯一弹性周期响应。

</div>

<div data-mb-solution="ch172-ex04-answer" data-mb-for="ch172-ex04">

第171章的 play 单周期收缩通过 $a\mapsto r(0)-a$ 的等距变换给 stop 映射的同一非线性收缩。由解答2，若基准和扰动周期末状态相距 $d_k$，下一步差 $\le e+d_k-cd_k^{p-1}$；同初值时第171章的不变区域结果得 $d_k\le R=(e/c)^{1/(p-1)}$。周期内比较时先以同一基准输入比较两起点，得非扩张界 $d_k$，再以相同初值比较输入，得 $e_{\rm path}$，故全时间界 $R+e_{\rm path}$。对周期固定点，令 $d$ 为初值差，固定点等式直接得 $d\le e+d-cd^{p-1}$，因此同样 $d\le R$，不需扰动固定点先验唯一性；整个周期路径同上。若 $\zeta\to0$，$e,e_{\rm path}\le\zeta$，得到 $O(\zeta^{1/(p-1)})$；若只知 $\delta\to0$ 且变差有界，则两误差估计为 $O(\sqrt\delta)$，得到 $O(\delta^{1/[2(p-1)]})$。二次内缩直接改用 $q<1$ 的线性收缩递推 $d_{k+1}\le qd_k+e$，从相同初值误差至多 $e/(1-q)$，周期固定点差同样。相应路径阶为 $O(\zeta)$ 或 $O(\sqrt\delta)$。

</div>

<div data-mb-solution="ch172-ex05-answer" data-mb-for="ch172-ex05">

周期储能差为零，故两种输入的周期功都等于各自支持函数塑性耗散。其差写为

$$
W-\widetilde W=\int\langle v_p-\widetilde v_p,r'\rangle+
\int\langle\widetilde v_p,w'\rangle.
$$

第一项的绝对值不超过 $V\|v_p-\widetilde v_p\|_\infty$。第二项直接估计 $\le C_{\max}\zeta$；也可因 $w(0)=w(T)=0$ 分部积分，将其写为 $-\int\langle\widetilde v_p',w\rangle$，再由 $\int\|\widetilde v_p'\|\le2\widetilde V$ 得其绝对值不超过 $2\widetilde V\delta$。取较小者即所需功差估计。若基准正间隙不退化、凸集幂型或二次内缩条件固定、扰动输入 $\delta\to0$ 且两变差均有统一上界，则解答4给周期路径误差趋于零，两功差上界亦趋于零，故耗散收敛；不必要求 $\zeta\to0$。在 $\Delta_r\to0$ 时则现有收缩常数可能失效，不能未经进一步论证直接保持这项定量结论。

</div>

## 第一百七十三章

<div data-mb-solution="ch173-ex01-answer" data-mb-for="ch173-ex01">

正则方程等价于 $a\in z_\varepsilon+\varepsilon^{-1}A z_\varepsilon$。由 Minty 定理及单调性，解存在且唯一，即 $z_\varepsilon=J_{(1/\varepsilon)A}a$。取 $T=J_A$，则 $Z=\operatorname{Fix}T$，$T$ 非扩张，连续性给闭性。若 $x,y\in Z$、$w=(1-\theta)x+\theta y$、$0<\theta<1$，则 $\|Tw-x\|\le\theta\|x-y\|$、$\|Tw-y\|\le(1-\theta)\|x-y\|$。由平方范数恒等式 $\|Tw-w\|^2=(1-\theta)\|Tw-x\|^2+\theta\|Tw-y\|^2-\theta(1-\theta)\|x-y\|^2\le0$，故 $Tw=w$，$Z$ 凸。由投影定理存在唯一投影 $z_*$。正则方程与任意零点的单调式为 $\langle a-z_\varepsilon,z_\varepsilon-z\rangle\ge0$，展开范数平方 $\|a-z\|^2=\|(a-z_\varepsilon)+(z_\varepsilon-z)\|^2$ 即得所求平方距离不等式。

</div>

<div data-mb-solution="ch173-ex02-answer" data-mb-for="ch173-ex02">

令 $D=\|z_*-a\|$。解答1得 $\|z_\varepsilon-a\|\le D$，且 $w_\varepsilon=\varepsilon(a-z_\varepsilon)\in A z_\varepsilon$，$\|w_\varepsilon\|\le\varepsilon D$。任取趋于零正序列，从有界路径点中选取弱收敛子列 $z_{\varepsilon_j}\rightharpoonup z$；图元素强趋于零。对任意 $(y,v)\in\operatorname{gra}A$ 有 $\langle w_{\varepsilon_j}-v,z_{\varepsilon_j}-y\rangle\ge0$。含 $w_{\varepsilon_j}$ 的内积由有界性趋于零，固定 $v$ 的内积由弱收敛取极限，得 $\langle -v,z-y\rangle\ge0$。因此 $(z,0)$ 与整张图单调相容，由极大性知 $z\in Z$。同时弱下半连续得 $\|z-a\|\le\liminf_j\|z_{\varepsilon_j}-a\|\le D$，投影唯一性得 $z=z_*$。此时 $\|z_{\varepsilon_j}-a\|\to D$，由解答1的平方不等式知 $\|z_{\varepsilon_j}-z_*\|^2\to0$。若全路径不强收敛，就有趋于零序列其距离存在一致正下界，但上述抽取可使其中子列强趋 $z_*$，矛盾。故完整路径强收敛选择指定最近点。

</div>

<div data-mb-solution="ch173-ex03-answer" data-mb-for="ch173-ex03">

写 $u=z_\varepsilon-a,v=z_\delta-a,d=u-v$。单调性给 $\langle-\varepsilon u+\delta v,d\rangle\ge0$。分别用 $u=v+d$、$v=u-d$ 得

$$
\varepsilon\|d\|^2\le(\delta-\varepsilon)\langle v,d\rangle,\qquad
\delta\|d\|^2\le(\delta-\varepsilon)\langle u,d\rangle.
$$

两个右端都不超过 $|\delta-\varepsilon|D\|d\|$，取较大左端因子；$d=0$ 直接成立，否则约去 $\|d\|$，得参数比较式。从原单调式亦得 $(\varepsilon+\delta)\langle u,v\rangle\ge\varepsilon\|u\|^2+\delta\|v\|^2$；将内积表示为三项范数平方，移项即

$$
(\varepsilon+\delta)\|u-v\|^2\le(\varepsilon-\delta)(\|v\|^2-\|u\|^2).
$$

若 $\varepsilon\ge\delta$，则由此（相等参数用唯一性）有 $U:=\|u\|\le V:=\|v\|$。再用 Cauchy–Schwarz 代入内积不等式，得 $(U-V)(\varepsilon U-\delta V)\le0$。当 $U<V$ 时第二因子非负；当 $U=V$ 时也因 $\varepsilon\ge\delta$ 而非负。因此 $\delta V\le\varepsilon U$。这说明 $\|z_\varepsilon-a\|$ 在强度变小的方向非减，而 $\|w_\varepsilon\|=\varepsilon\|z_\varepsilon-a\|$ 非增。

</div>

<div data-mb-solution="ch173-ex04-answer" data-mb-for="ch173-ex04">

由静态强收敛，$z_\varepsilon$ 最终处在误差界邻域中，且其图元素满足 $\operatorname{dist}(0,A z_\varepsilon)\le\varepsilon D$。令 $\eta=\operatorname{dist}(z_\varepsilon,Z)$，于是 $\eta\le K\varepsilon D$。令 $p=P_Zz_\varepsilon$，则 $\|p-a\|\le\eta+D$；由 $z_*=P_Za$ 的投影不等式，$\|p-a\|^2\ge D^2+\|p-z_*\|^2$。合并并取平方根，

$$
\|z_\varepsilon-z_*\|\le\eta+\|p-z_*\|
\le \eta+\sqrt{2D\eta+\eta^2}=O(\varepsilon^{1/2}).
$$

若 $D=0$，路径恒定。也可利用解答1的平方不等式得到 $\|z_\varepsilon-z_*\|^2\le D^2-\|z_\varepsilon-a\|^2$，而 $\|z_\varepsilon-a\|\ge\|p-a\|-\eta\ge D-\eta$、$\eta\le D$；故 $\|z_\varepsilon-z_*\|^2\le2D\eta-\eta^2\le2K D^2\varepsilon$，给出同阶的更简洁上界。若 $Z=\{z_*\}$，则集合距离本身即为到指定点距离，故改进为 $K\varepsilon D=O(\varepsilon)$。这不表示一般误差界的平方根阶必为所有非唯一零点算子的最佳阶。

</div>

<div data-mb-solution="ch173-ex05-answer" data-mb-for="ch173-ex05">

对法锥 $N_C$，$0\in N_Cx$ 当且仅当 $x\in C$，故 $Z=C$。法锥对正数缩放不变，有 $z_\varepsilon=J_{N_C}a=P_Ca$，亦可由 $\varepsilon(a-z_\varepsilon)\in N_Cz_\varepsilon$ 的投影不等式直接验证。对 $A x=Bx$，取 $B$ 的正交特征基，特征值 $\mu_i\ge0$。方程 $(B+\varepsilon I)z_\varepsilon=\varepsilon a$ 逐坐标给

$$
(z_\varepsilon)_i=\frac{\varepsilon}{\mu_i+\varepsilon}a_i.
$$

当 $\mu_i=0$ 时坐标始终为 $a_i$，当 $\mu_i>0$ 时趋于零。故强极限恰为 $a$ 到 $\ker B=Z$ 的正交投影。若有正特征值且最小正特征值为 $\mu_+$，则 $\|z_\varepsilon-P_Za\|\le (\varepsilon/\mu_+)\|a-P_Za\|$；若全为零，路径恒等于锚点。这里即使零点集合不唯一，特殊线性结构也给出线性正则化速率。

</div>

## 第一百七十四章

<div data-mb-solution="ch174-ex01-answer" data-mb-for="ch174-ex01">

隐式方程乘 $\tau_k$ 并把线性项合并，得

$$
x_k+\tau_k\varepsilon_k a
\in(1+\tau_k\varepsilon_k)x_{k+1}+\tau_k A x_{k+1}.
$$

除以 $1+\tau_k\varepsilon_k$ 即预解公式 $T_k x$。预解非扩张性与线性输入映射的 Lipschitz 常数 $q_k=(1+\tau_k\varepsilon_k)^{-1}$ 给 $\|T_kx-T_ky\|\le q_k\|x-y\|$。代入 $x_{k+1}=x_k=z_k$，隐式项为零，剩下正是静态方程，所以 $z_k$ 是不动点。收缩因子严格小于1说明不动点唯一。若在固定参数下多次迭代，可直接连乘得 $q_k^n$ 的距离收缩，此处则移动参数导致不动点改变。

</div>

<div data-mb-solution="ch174-ex02-answer" data-mb-for="ch174-ex02">

取准确步 $y=T_k x_k$ 及其见证 $w_y\in Ay$。相减两图方程再与 $x_{k+1}-y$ 取内积，由单调性

$$
\langle r_k,x_{k+1}-y\rangle\ge
(\varepsilon_k+\tau_k^{-1})\|x_{k+1}-y\|^2.
$$

Cauchy–Schwarz 给距离界 $\tau_k q_k\rho_k$（零差情形直接成立）。于是

$$
e_{k+1}\le\|x_{k+1}-y\|+\|y-z_k\|+\|z_k-z_{k+1}\|
\le \tau_k q_k\rho_k+q_ke_k+d_k.
$$

令 $\alpha_k=1-q_k$、$b_k=\tau_kq_k\rho_k+d_k$。若 $\sum_k\alpha_k=\infty$、$d_k/\alpha_k\to0$、$\rho_k/\varepsilon_k\to0$，由 $\tau_kq_k/\alpha_k=1/\varepsilon_k$ 知 $b_k/\alpha_k\to0$。任取 $\eta>0$，充分大的 $k$ 有 $b_k\le\eta\alpha_k$，所以 $(e_{k+1}-\eta)_+\le(1-\alpha_k)(e_k-\eta)_+$。由 $\prod_{j=m}^{n-1}(1-\alpha_j)\le\exp(-\sum_{j=m}^{n-1}\alpha_j)$，对任一充分大的固定 $m$ 令 $n\to\infty$ 得 $\limsup e_k\le\eta$；再令 $\eta\downarrow0$，得 $e_k\to0$。若另有 $\varepsilon_k\to0$，则 $z_k\to z_*$，三角不等式给强选择结论。更一般地，若 $\limsup b_k/\alpha_k=L<\infty$，同理取 $\eta>L$ 再令 $\eta\downarrow L$，可得 $\limsup e_k\le L$。

</div>

<div data-mb-solution="ch174-ex03-answer" data-mb-for="ch174-ex03">

在给定日程中，

$$
1-q_k=\frac{\tau_k\varepsilon_k}{1+\tau_k\varepsilon_k}
\ge\frac{\tau_{\min}\varepsilon_0}{1+\tau_{\max}\varepsilon_0}(k+1)^{-r}.
$$

$0<r<1$ 保证下界级数发散。利用 $t\mapsto(1+t)^{-r}$ 在 $t\ge0$ 的导数模至多 $r$，相邻参数相对差 $\le r/(k+1)$，故 $d_k/(1-q_k)=O((k+1)^{r-1})$。若 $\rho_k=O((k+1)^{-1})$，相对残差亦趋于零，且递推的总扰动不超过 $C/(k+1)$，因 $\tau_kq_k\le\tau_{\max}$。记上述收缩下界常数为 $c$，则 $e_{k+1}\le(1-c(k+1)^{-r})e_k+C/(k+1)$。取 $K$ 大使 $(1-r)(k+1)^{r-1}\le c/2$ 对 $k\ge K$ 成立，再取 $M\ge2C/c$ 且 $e_K\le M(K+1)^{r-1}$。若归纳假设 $e_k\le M(k+1)^{r-1}$，递推至少减少 $(cM-C)/(k+1)\ge cM/[2(k+1)]$；候选上界的下一步减少量至多 $M(1-r)(k+1)^{r-2}\le cM/[2(k+1)]$。因此 $e_{k+1}\le M(k+2)^{r-1}$。有限起始部分不影响渐近界，得所求 $O((k+1)^{r-1})$。

</div>

<div data-mb-solution="ch174-ex04-answer" data-mb-for="ch174-ex04">

取 $A=0$、$H=\mathbb R$，静态解恒为 $a$。若 $\tau_k=1,\varepsilon_k=2^{-k-1}$ 且 $x_0\ne a$，准确步有 $x_{k+1}-a=(x_k-a)/(1+\varepsilon_k)$。极限为

$$
x_\infty=a+(x_0-a)\exp\left(-\sum_{k=0}^{\infty}\log(1+2^{-k-1})\right).
$$

因级数有限，此值与 $a$ 不同。一般选择定理的累计收缩条件在这里失效。第二个例子取 $\tau_k=1,\varepsilon_k=(k+1)^{-1/2}$、$b\ne0$ 并令实际残差恰为 $\varepsilon_k b$。残差方程解得 $x_{k+1}-(a+b)=q_k[x_k-(a+b)]$。由 $1-q_k\ge (k+1)^{-1/2}/2$ 知乘积极限为零，故 $x_\infty=a+b\ne a$。这里 $\|r_k\|\le\varepsilon_k|b|\to0$，但与正则化强度同比例，不能消除锚点偏移。

</div>

<div data-mb-solution="ch174-ex05-answer" data-mb-for="ch174-ex05">

局部误差界给静态偏差 $O(\sqrt{\varepsilon_k})$，而解答3给出移动目标跟踪偏差 $O((k+1)^{r-1})$。三角不等式得 $O((k+1)^{-(1-r)}+(k+1)^{-r/2})$，较慢衰减项的指数为 $\min(1-r,r/2)$。在 $0<r<1$ 内，两线段分别下降和上升，该上界的最佳指数平衡满足 $1-r=r/2$，即 $r=2/3$，所得上界 $O(k^{-1/3})$。若零点唯一，静态偏差为 $O(\varepsilon_k)$，较慢衰减项的指数改为 $\min(1-r,r)$；在 $r=1/2$ 取得最大值 $1/2$。这是对已经证明的误差上界的指数平衡，不等于证明原问题存在匹配的最坏情形下界。

</div>

## 第一百七十五章

<div data-mb-solution="ch175-ex01-answer" data-mb-for="ch175-ex01">

由 $\beta$-余强单调性有 $\langle Bx-By,x-y\rangle\ge\beta\|Bx-By\|^2\ge0$，故单调；若 $Bx\ne By$，再用 Cauchy–Schwarz 约去 $\|Bx-By\|$ 得 $\|Bx-By\|\le\beta^{-1}\|x-y\|$，零差显然。更一般若 $B$ 单调且 Lipschitz 常数 $L_B<\infty$，取 $\lambda L_B<1$。对任意 $v$，$J_{\lambda A}(v-\lambda Bx)$ 对 $x$ 的 Lipschitz 常数不超过 $\lambda L_B$。Banach 不动点定理给唯一 $x$，满足 $v-\lambda Bx\in x+\lambda Ax$，正是 $v\in x+\lambda(A+B)x$。所以 $I+\lambda(A+B)$ 满射；由于 $A+B$ 单调，第139章 Minty 定理给极大单调性。第173章的静态选择遂可对该和算子使用，而无需假设和算子的预解具有低成本显式表达。

</div>

<div data-mb-solution="ch175-ex02-answer" data-mb-for="ch175-ex02">

从 $0\in Ay+Bx+\varepsilon(y-a)+(y-x)/\tau$ 把线性 $y$ 项集中，得到 $x-\tau Bx+\tau\varepsilon a\in(1+\tau\varepsilon)y+\tau Ay$。除正因子后即所述预解公式。前向差满足

$$
\|(x-y)-\tau(Bx-By)\|^2
\le\|x-y\|^2-\tau(2\beta-\tau)\|Bx-By\|^2.
$$

当 $0<\tau\le2\beta$ 时，由前向差估计知 $I-\tau B$ 非扩张。将其缩放 $(1+\tau\varepsilon)^{-1}$ 再应用非扩张预解，得到整个映射 Lipschitz 常数至多 $q=(1+\tau\varepsilon)^{-1}<1$。取输入与输出均为 $z_\varepsilon$ 时，图关系归结为静态正则化方程，故为不动点；由收缩性知其唯一。对固定参数反复迭代得 $\|T^kx-z_\varepsilon\|\le q^k\|x-z_\varepsilon\|$。端点 $\tau=2\beta$ 仍有效，例如 $A=0,B=\beta^{-1}I,a=0$ 时更新 $Tx=-x/(1+2\beta\varepsilon)$ 达到收缩倍率。若 $\tau>2\beta$，同例在正则强度充分小时的倍率超过1。

</div>

<div data-mb-solution="ch175-ex03-answer" data-mb-for="ch175-ex03">

令 $y=T_{\tau_k,\varepsilon_k}x_k$ 并取精确更新所对应的图元素 $w_y\in Ay$，使 $w_y+Bx_k+\varepsilon_k(y-a)+(y-x_k)/\tau_k=0$。从给定残差式减去此关系，$Bx_k$ 在两式中完全相同，故抵消：

$$
r_k=(w_{k+1}-w_y)+(\varepsilon_k+\tau_k^{-1})(x_{k+1}-y).
$$

与 $x_{k+1}-y$ 取内积，单调性和 Cauchy–Schwarz 给

$$
(\varepsilon_k+\tau_k^{-1})\|x_{k+1}-y\|^2
\le \rho_k\|x_{k+1}-y\|.
$$

当差为零，不等式直接成立；否则除以距离，得 $\|x_{k+1}-y\|\le\tau_k(1+\tau_k\varepsilon_k)^{-1}\rho_k$。若实际使用前向近似值 $\widetilde B_k$，计算残差 $\widetilde r_k$ 以该值替代 $Bx_k$，则真实残差为 $r_k=\widetilde r_k+(Bx_k-\widetilde B_k)$。故须将两项误差上界相加作为 $\rho_k$，方可使用针对原问题的残差估计。

</div>

<div data-mb-solution="ch175-ex04-answer" data-mb-for="ch175-ex04">

从解答2的收缩及解答3残差界，三角不等式给 $e_{k+1}\le q_ke_k+d_k+\tau_kq_k\rho_k$，其中 $d_k$ 是第173章给和算子路径的相邻参数点距离的上界。因 $\tau_k q_k/(1-q_k)=1/\varepsilon_k$，所给三个条件使 $\sum_k(1-q_k)=\infty$、总扰动和收缩比趋于零。第174章标量跟踪引理遂给 $e_k\to0$，再加上静态点 $z_{\varepsilon_k}\to P_Za$ 即到指定最近零点的强收敛。若 $\varepsilon_k=\varepsilon_0(k+1)^{-r}$、$0<r<1$ 及步长有正下界且至多 $2\beta$，则

$$
1-q_k\ge\frac{\tau_{\min}\varepsilon_0}{1+2\beta\varepsilon_0}(k+1)^{-r},\qquad
d_k\le Dr/(k+1).
$$

故收缩量级数发散、漂移比 $O((k+1)^{r-1})\to0$，$\rho_k=o(\varepsilon_k)$ 足够。若 $\rho_k=O((k+1)^{-1})$，总扰动为 $O((k+1)^{-1})$，由第174章的归纳上界得动态跟踪收敛率 $O((k+1)^{r-1})$。在和算子的局部静态误差界下，静态偏差为 $O((k+1)^{-r/2})$，平衡两指数得 $r=2/3$、总上界 $O(k^{-1/3})$。若零点唯一，静态为 $O((k+1)^{-r})$，平衡得 $r=1/2$、总上界 $O(k^{-1/2})$。

</div>

<div data-mb-solution="ch175-ex05-answer" data-mb-for="ch175-ex05">

取 $A=N_C,B=\nabla g$，若 $g$ 凸且梯度余强单调，当 $0\in N_Cx+\nabla g(x)$ 时等价于凸一阶最优条件 $g(y)\ge g(x)$（$y\in C$）；逆向由最优点的方向微分得到法锥包含。所以 $Z$ 是极小点集。利用 $J_{\eta N_C}=P_C$，公式变成投影 $(x_k-\tau_k\nabla g(x_k)+\tau_k\varepsilon_k a)/(1+\tau_k\varepsilon_k)$。二维例中 $A=0$、$B(x)=(\lambda x_1,0)$，有 $\langle Bx-By,x-y\rangle=\lambda(x_1-y_1)^2=\lambda^{-1}\|Bx-By\|^2$，故 $\beta=1/\lambda$。静态两坐标分别解 $(\lambda+\varepsilon)z_1=\varepsilon a_1$、$\varepsilon z_2=\varepsilon a_2$，于是 $z_\varepsilon=(\varepsilon a_1/(\lambda+\varepsilon),a_2)$。实际第二坐标满足 $x_{k+1,2}-a_2=q_k(x_{k,2}-a_2)$，若 $\sum(1-q_k)=\infty$，乘积趋于零。故选中 $a_2$ 而非保留初始第二坐标，体现对非唯一极小点集合的选择作用。

</div>

## 第一百七十六章

<div data-mb-solution="ch176-ex01-answer" data-mb-for="ch176-ex01">

对 $A_\varepsilon=A+\varepsilon(I-a)$，先解 $0\in A_\varepsilon y+Bx+(y-x)/\tau$，集中线性项得到

$$
y=J_{\tau/(1+\tau\varepsilon)A}((x-\tau Bx+\tau\varepsilon a)/(1+\tau\varepsilon)).
$$

再校正显式项差，即 $x^+=y-\tau(By-Bx)$。对静态零点 $z=z_\varepsilon$，第一步输入 $x=z$ 时输出 $y=z$ 满足原方程，唯一性保证；第二步差为零，故 $x^+=z$。若 $A=N_C$，预解是投影，故 $y\in C$，但校正是一般向量加法，除非另有条件不能保证 $x^+\in C$。例如令 $C=[-1,1]\times\{0\}$、$B(x_1,x_2)=(-x_2,x_1)$、$a=0$、$x=(1,0)$，取 $0<\tau<1,\varepsilon>0$，则 $y=(1/(1+\tau\varepsilon),0)$，而校正点第二坐标 $\tau(1-1/(1+\tau\varepsilon))>0$，故其不在 $C$。这里 $B$ 在全空间定义，下一步仍可实施，并可将第一步点作为可行近似。

</div>

<div data-mb-solution="ch176-ex02-answer" data-mb-for="ch176-ex02">

第一步和静态方程给 $(x-y)/\tau-Bx\in A_\varepsilon y$、$-Bz\in A_\varepsilon z$。由 $\varepsilon$-强单调，

$$
\langle x-y,y-z\rangle\ge\tau\langle Bx-Bz,y-z\rangle+
\tau\varepsilon\|y-z\|^2.
$$

将 $Bx-Bz$ 分成 $Bx-By$ 与 $By-Bz$，后者内积非负。因此校正的范数平方

$$
\|y-z+\tau(Bx-By)\|^2
\le\|y-z\|^2+2\langle x-y,y-z\rangle-2\tau\varepsilon\|y-z\|^2+\tau^2 L^2\|x-y\|^2.
$$

前两项等于 $\|x-z\|^2-\|x-y\|^2$，得两项平方误差下降式。设 $c=1-\tau^2 L^2>0,d=2\tau\varepsilon>0$。恒等式 $c\|r\|^2+d\|v\|^2-\frac{cd}{c+d}\|r+v\|^2=\frac1{c+d}\|cr-dv\|^2$ 用于 $r=x-y,v=y-z$，得 $\|x^+-z\|^2\le(1-cd/(c+d))\|x-z\|^2$。因 $0<cd/(c+d)<1$，收缩因子为其补数平方根。这是相对静态点的收缩，不证明任意两初点之间的差具有同一上界。

</div>

<div data-mb-solution="ch176-ex03-answer" data-mb-for="ch176-ex03">

近似第一步 $\widehat y_k$ 与精确 $y_k$ 的两图方程相减，公共的显式项 $Bx_k$ 消失，利用 $A$ 单调性，完全如第175章残差证明，有

$$
\|\widehat y_k-y_k\|\le\frac{\tau_k}{1+\tau_k\varepsilon_k}\rho_k.
$$

最终校正之差为 $(\widehat y_k-y_k)-\tau_k(B\widehat y_k-By_k)$。利用 $B$ 单调及 Lipschitz，其范数平方不超过 $(1+\tau_k^2L^2)\|\widehat y_k-y_k\|^2$，故校正误差至多 $\sqrt{1+\tau_k^2L^2}\tau_k\rho_k/(1+\tau_k\varepsilon_k)$，从而亦不超过原有较宽松的 $(1+\tau_k L)\tau_k\rho_k/(1+\tau_k\varepsilon_k)$ 上界。再将实际结果 $x_{k+1}$、精确校正点、旧静态点及新静态点依次比较，利用第173章参数界及解答2相对静态目标的收缩得

$$
e_{k+1}\le q_ke_k+
D\frac{|\varepsilon_{k+1}-\varepsilon_k|}{\max(\varepsilon_{k+1},\varepsilon_k)}
+\frac{(1+\tau_k L)\tau_k}{1+\tau_k\varepsilon_k}\rho_k.
$$

其形式正是标量跟踪引理的递推，只需验证收缩量的累积和总扰动相对收缩量趋于零。

</div>

<div data-mb-solution="ch176-ex04-answer" data-mb-for="ch176-ex04">

在 $\tau_k\in[\tau_{\min},\tau_{\max}]$、$\tau_{\max}L<1$、$\varepsilon_k=\varepsilon_0(k+1)^{-r}$ 时，$c_k\ge c_0=1-\tau_{\max}^2L^2>0$、$d_k=2\tau_k\varepsilon_k\ge2\tau_{\min}\varepsilon_k$、$c_k+d_k\le1+2\tau_{\max}\varepsilon_0$。故 $1-q_k=m_k/(1+\sqrt{1-m_k})\ge m_k/2\ge c_0\tau_{\min}\varepsilon_k/(1+2\tau_{\max}\varepsilon_0)$。$0<r<1$ 时对应级数发散；相邻参数相对差由中值估计不超过 $r/(k+1)$，与收缩之比为 $O((k+1)^{r-1})\to0$。残差位置上界为 $O(\rho_k)$，故 $\rho_k=o(\varepsilon_k)$ 情形其收缩比例也趋于零。由跟踪引理及静态路径选择知 $x_k\to P_Za$。精确第一步与静态点的差由其预解非扩张性不超过 $(1+\tau_kL)e_k/(1+\tau_k\varepsilon_k)\to0$；实际第一步误差由解答3亦趋于零，故 $\widehat y_k\to P_Za$。若 $\rho_k=O((k+1)^{-1})$，总扰动 $O((k+1)^{-1})$，收缩至少 $c(k+1)^{-r}$，第174章归纳法给 $e_k=O((k+1)^{r-1})$；同一估计给第一步点到静态点的距离阶。再加静态局部误差界的 $O((k+1)^{-r/2})$ 或唯一零点时 $O((k+1)^{-r})$，分别用 $r=2/3$ 或 $1/2$ 平衡，即 $O(k^{-1/3})$ 或 $O(k^{-1/2})$。

</div>

<div data-mb-solution="ch176-ex05-answer" data-mb-for="ch176-ex05">

因 $J^T=-J$ 且 $J^TJ=I$，$B=LJ$ 单调、Lipschitz 常数 $L$，但对非零差其内积为0而范数平方正，故不余强单调。$A=0,a=0$ 时普通锚定前向后向法为 $(I-\tau B)x/(1+\tau\varepsilon)$。由 $B$ 反对称、$\|Bx\|^2=L^2\|x\|^2$，其范数倍率为 $\sqrt{1+\tau^2L^2}/(1+\tau\varepsilon)$，当固定 $\tau>0$ 且 $\varepsilon$ 小时大于1。无正则化的校正法第一步 $y=(I-\tau B)x$，第二步 $y-\tau(By-Bx)$，合并为 $(I-\tau B+\tau^2B^2)x$。因 $B^2=-L^2I$，相应向量为 $(1-\tau^2L^2)x-\tau Bx$，两部分正交，故平方范数比 $(1-\tau^2 L^2)^2+\tau^2L^2=1-\tau^2 L^2+\tau^4L^4$，在 $0<\tau L<1$ 时严格小于1。故不能把余强单调前向非扩张自动推广到所有单调 Lipschitz 算子，而第二次校正可在例中恢复下降。

</div>

## 第一百七十七章

<div data-mb-solution="ch177-ex01-answer" data-mb-for="ch177-ex01">

由预解定义，乘回 $1+\tau\varepsilon$ 后得
$x_k-2\tau Bx_k+\tau Bx_{k-1}+\tau\varepsilon a-(1+\tau\varepsilon)x_{k+1}\in\tau A x_{k+1}$。移项并除以 $\tau$，即 $(x_k-x_{k+1})/\tau-2Bx_k+Bx_{k-1}\in A x_{k+1}+\varepsilon(x_{k+1}-a)=A_\varepsilon x_{k+1}$。新点在 $A$ 的定义域，因为预解值具有相应图元素。初始化计算 $Bx_{-1},Bx_0$，每步保存当前前向算子的取值，下一步只需计算新的 $Bx_{k+1}$，无需在第二个校正位置额外求值。若 $x_k=x_{k-1}=z$ 且 $-Bz\in A_\varepsilon z$，则把 $x_{k+1}=z$ 代入图关系即满足，由预解唯一性此更新确为 $z$。只给 $x_k=z$ 而旧位置不同一般不能确保更新仍在 $z$。

</div>

<div data-mb-solution="ch177-ex02-answer" data-mb-for="ch177-ex02">

记 $e_k=x_k-z,d_k=x_k-x_{k-1},b_k=Bx_k-Bx_{k-1}$。比较 $(x_k-x_{k+1})/\tau-Bx_k-b_k\in A_\varepsilon x_{k+1}$ 与 $-Bz\in A_\varepsilon z$，由强单调性得

$$
\langle x_k-x_{k+1},e_{k+1}\rangle
\ge\tau\langle Bx_k-Bz+b_k,e_{k+1}\rangle
+\tau\varepsilon\|e_{k+1}\|^2.
$$

左端的两倍是 $\|e_k\|^2-\|e_{k+1}\|^2-\|d_{k+1}\|^2$。右端写 $Bx_k-Bz=Bx_{k+1}-Bz-b_{k+1}$，因 $\langle Bx_{k+1}-Bz,e_{k+1}\rangle\ge0$，可丢弃该非负项。将含 $b_{k+1}$ 的部分移至左端，把 $e_{k+1}=e_k+d_{k+1}$ 代入含 $b_k$ 的部分，整理为

$$
\begin{aligned}
\|e_{k+1}\|^2-2\tau\langle b_{k+1},e_{k+1}\rangle
\le{}&\|e_k\|^2-2\tau\langle b_k,e_k\rangle\\
&-\|d_{k+1}\|^2-2\tau\langle b_k,d_{k+1}\rangle
-2\tau\varepsilon\|e_{k+1}\|^2.
\end{aligned}
$$

这一式保留了历史交叉项的正确符号；随后才能用 Lipschitz 性估计它，而不应在此直接假设它非负。

</div>

<div data-mb-solution="ch177-ex03-answer" data-mb-for="ch177-ex03">

$t=\tau L<1/2$、$\nu=1/2-t$ 时，$2\tau|\langle b_k,e_k\rangle|\le2t\|d_k\|\|e_k\|\le t(\|e_k\|^2+\|d_k\|^2)$。所以历史能量 $\mathcal H_k=\|e_k\|^2-2\tau\langle b_k,e_k\rangle+\frac12\|d_k\|^2$ 位于 $(1-t)\|e_k\|^2+\nu\|d_k\|^2$ 和 $(1+t)\|e_k\|^2+(\frac12+t)\|d_k\|^2$ 之间。解答2末式的交叉项上界为 $t(\|d_k\|^2+\|d_{k+1}\|^2)$，两边加下一历史平方项并换出旧历史能量，得

$$
\mathcal H_{k+1}\le\mathcal H_k-\nu(\|d_k\|^2+\|d_{k+1}\|^2)-2\tau\varepsilon\|e_{k+1}\|^2.
$$

设 $\gamma_\varepsilon=\min(2\tau\varepsilon/(1+t),\nu/(\frac12+t))$，对 $\varepsilon>0$ 严格正。由历史能量上界，两个下一位置项 $\nu\|d_{k+1}\|^2+2\tau\varepsilon\|e_{k+1}\|^2\ge\gamma_\varepsilon\mathcal H_{k+1}$。故 $(1+\gamma_\varepsilon)\mathcal H_{k+1}\le\mathcal H_k$，取平方根并归纳即 $\sqrt{\mathcal H_k}\le q_\varepsilon^k\sqrt{\mathcal H_0}$，$q_\varepsilon=(1+\gamma_\varepsilon)^{-1/2}$。最后由下界，实际位置误差不超过此界除以 $\sqrt{1-t}$，实际历史差不超过此界除以 $\sqrt\nu$。

</div>

<div data-mb-solution="ch177-ex04-answer" data-mb-for="ch177-ex04">

在 $\varepsilon=0$ 下，解答3给历史能量非增且非负，故对任意 $z\in Z$ 有极限。对下降式求和得 $\sum_{k\ge0}\|d_{k+1}\|^2\le\mathcal H_0(z)/\nu$，故 $d_k\to0,b_k\to0$，且位置由能量下界知有界。将解答1的图关系加上 $Bx_{k+1}$，得 $w_{k+1}=-d_{k+1}/\tau+b_{k+1}-b_k\in(A+B)x_{k+1}$，其范数不超过 $(1/\tau+L)\|d_{k+1}\|+L\|d_k\|\to0$。取任一弱收敛子列 $x_{k_j}\rightharpoonup u$，则后继位置同样弱趋 $u$。对任意 $(y,w)\in\operatorname{gra}(A+B)$ 取单调不等式极限，得 $\langle-w,u-y\rangle\ge0$，极大单调性给 $u\in Z$。又 $d_k,b_k\to0$ 和位置有界保证 $\mathcal H_k(z)-\|x_k-z\|^2\to0$，故对每个零点平方距离均有极限。若两个弱聚点为 $u,v$，距离平方之差沿对应子列分别趋于 $-\|u-v\|^2,+\|u-v\|^2$；同一极限迫使二者相同。有界序列任意子列都有弱收敛子列，故全序列弱收敛。补充地，平方残差和由上述范数上界及 $(a+b)^2\le2a^2+2b^2$ 得 $\sum_{k=0}^{N-1}\|w_{k+1}\|^2\le2[(1/\tau+L)^2+L^2]\mathcal H_0(z)/\nu+2L^2\|d_0\|^2$，故有择优残差 $O(N^{-1/2})$ 的界，不据此主张最后一步或位置误差具有同阶上界。

</div>

<div data-mb-solution="ch177-ex05-answer" data-mb-for="ch177-ex05">

旋转 $J(x_1,x_2)=(-x_2,x_1)$ 满足 $\langle Jv,v\rangle=0$ 且 $\|Jv\|=\|v\|$，故 $B=LJ$ 单调且 $L$-Lipschitz，但对非零差余强单调不等式右端严格正、左端为0。取 $A=0,a=0$，图方程改写为 $(1+\tau\varepsilon)x_{k+1}=x_k-2\tau L Jx_k+\tau L Jx_{k-1}$，静态点为0。$x_0=0$、$x_{-1}\ne0$ 给下一位置非零，正说明单位置误差不单调。指定参数下 $x_1=(0,1/5)$，$d_0=(-1,0),b_0=(0,-1),e_0=0$，故 $\mathcal H_0=1/2$。$d_1=e_1=(0,1/5)$、$b_1=(-1/5,0)$，交叉内积0，故 $\mathcal H_1=1/25+1/50=3/50$。此时 $t=1/4,\nu=1/4$，$\gamma_\varepsilon=\min((1/2)/(5/4),(1/4)/(3/4))=1/3$，于是 $q_\varepsilon^2=3/4$。确有 $\mathcal H_1=3/50\le(3/4)(1/2)=3/8$，历史能量收缩成立。

</div>

## 第一百七十八章

<div data-mb-solution="ch178-ex01-answer" data-mb-for="ch178-ex01">

记 $d=u-v,b=Bu-Bv$、$t=\tau L$。配方得

$$
\Phi_z(u,v)^2=\|u-z-\tau b\|^2+g(u,v),\qquad g(u,v)=\tfrac12\|d\|^2-\tau^2\|b\|^2 .
$$

由于 $g\ge c\|d\|^2$，$c=1/2-t^2>0$，其平方根存在。故 $\Phi_z$ 可表示为乘积向量 $(u-z-\tau b,\sqrt g)$ 的范数，而不必假定该表示关于位置是线性的。固定 $u,v$ 仅改变 $z$，乘积向量差范数恰为 $\|z-z'\|$，故由逆三角不等式得1-Lipschitz 界；取 $u=v=z$ 时达到等号。对于固定旧位置 $v$，令 $d'=u'-v,b'=Bu'-Bv$，利用 $\|b-b'\|\le L\|u-u'\|$、$\|b\|+\|b'\|\le L(\|d\|+\|d'\|)$ 及平方差范数界，得
$|g(u,v)-g(u',v)|\le(\frac12+t^2)(\|d\|+\|d'\|)\|u-u'\|$。若两位移全零，平方根差为0；否则除以两个平方根之和，其下界为 $\sqrt c(\|d\|+\|d'\|)$，得到平方根差至多 $(\frac12+t^2)\|u-u'\|/\sqrt c$。第一分量的差至多 $(1+t)\|u-u'\|$，于是对乘积向量作逆三角不等式得到 $C_t=\sqrt{(1+t)^2+(\frac12+t^2)^2/c}$ 的位置变动界。

</div>

<div data-mb-solution="ch178-ex02-answer" data-mb-for="ch178-ex02">

精确预解 $y_k$ 的图方程和实际 $x_{k+1}$ 的方程输入一致。当 $w_y\in Ay_k$ 为精确图元素，相减给
$r_k=w_{k+1}-w_y+(\varepsilon_k+1/\tau)(x_{k+1}-y_k)$。同差向量取内积，由单调性得 $\langle r_k,x_{k+1}-y_k\rangle\ge(\varepsilon_k+1/\tau)\|x_{k+1}-y_k\|^2$。由范数界和 Cauchy–Schwarz，位置误差至多 $\tau\rho_k/(1+\tau\varepsilon_k)$。令 $z_k=z_{\varepsilon_k}$，$E_k=\Phi_{z_k}(x_k,x_{k-1})$。第177章固定当前参数的收缩给 $\Phi_{z_k}(y_k,x_k)\le q_{\varepsilon_k} E_k$。再按解答1先改新位置、后改目标，得 $E_{k+1}\le q_{\varepsilon_k}E_k+C_t\tau\rho_k/(1+\tau\varepsilon_k)+\|z_{k+1}-z_k\|$。最后用第173章的静态比较 $\|z_{k+1}-z_k\|\le D_0|\varepsilon_{k+1}-\varepsilon_k|/\max(\varepsilon_{k+1},\varepsilon_k)$，即所求递推。固定步长确保所有历史误差都用同一个 $\Phi$，未擅自改变其系数。

</div>

<div data-mb-solution="ch178-ex03-answer" data-mb-for="ch178-ex03">

取 $\varepsilon_k=\varepsilon_0(k+1)^{-r}$，$0<r<1$。设 $\gamma_\varepsilon=\min(2\tau\varepsilon/(1+t),\nu/(\frac12+t))$，则在 $0<\varepsilon\le\varepsilon_0$，可取 $c_0=\min(2\tau/(1+t),\nu/((\frac12+t)\varepsilon_0))>0$ 使 $\gamma_\varepsilon\ge c_0\varepsilon$。它亦有统一上界。由 $q_\varepsilon=(1+\gamma_\varepsilon)^{-1/2}$，有
$1-q_\varepsilon=\gamma_\varepsilon/[\sqrt{1+\gamma_\varepsilon}(1+\sqrt{1+\gamma_\varepsilon})]\ge c_1\varepsilon$，故收缩量级数发散。参数相对差 $1-(1+1/(k+1))^{-r}\le r/(k+1)$，所以静态漂移 $O((k+1)^{-1})=o(\varepsilon_k)$；求解误差 $\rho_k=o(\varepsilon_k)$ 使总扰动与收缩比趋于零。于是第174章标量引理给 $E_k\to0$，由第177章能量下界得 $x_k-z_k\to0$；再用第173章 $z_k\to P_Za$ 的强选择，得 $x_k$ 强收敛于该点。

若 $\rho_k=O((k+1)^{-1})$，递推从当指标充分大时可写作 $E_{k+1}\le[1-c_2(k+1)^{-r}]E_k+C/(k+1)$。比较序列 $U_k=M(k+1)^{r-1}$ 满足 $U_k-U_{k+1}\le (1-r)M(k+1)^{r-2}$。其每步收缩项 $c_2(k+1)^{-r}U_k=c_2M/(k+1)$，选择 $M$ 足够大使 $c_2M>C$，再选足够充分大的起始指标使 $U_k-U_{k+1}$ 由 $(c_2M-C)/(k+1)$ 控制。扩大 $M$ 还可使初始比较成立。故归纳 $E_k\le U_k$，即 $O((k+1)^{r-1})$。这里 $r<1$ 正是让比较序列本身的相邻下降比收缩项更小的条件。

</div>

<div data-mb-solution="ch178-ex04-answer" data-mb-for="ch178-ex04">

第3节实际图残差定义可直接解出 $w_{k+1}$，再加 $Bx_{k+1}$：

$$
w_{k+1}+Bx_{k+1}
=r_k-d_{k+1}/\tau+b_{k+1}-b_k-\varepsilon_k(x_{k+1}-a).
$$

因 $w_{k+1}\in A x_{k+1}$，上述确为 $(A+B)x_{k+1}$ 的真实图元素。由 $\|b_j\|\le L\|d_j\|$ 得范数上界 $\rho_k+(1/\tau+L)\|d_{k+1}\|+L\|d_k\|+\varepsilon_k\|x_{k+1}-a\|$。在解答3日程下，历史能量下界给相邻位移趋零，位置强收敛因而有界，又 $\rho_k=o(\varepsilon_k)$、$\varepsilon_k\to0$，故图元素范数趋零。若继续假设 $\rho_k=O((k+1)^{-1})$，则相邻位移由历史误差控制为 $O((k+1)^{r-1})$，原图元素范数为 $O((k+1)^{r-1}+(k+1)^{-r})$。若静态局部误差界成立，第173章给 $\|z_k-z_*\|=O(\sqrt{\varepsilon_k})$，总位置误差为 $O((k+1)^{-(1-r)}+(k+1)^{-r/2})$。由 $\min(1-r,r/2)$ 在 $r=2/3$ 取得最大值 $1/3$，得 $O((k+1)^{-1/3})$ 的位置误差上界；这并非一般问题的最优复杂度结论。

</div>

<div data-mb-solution="ch178-ex05-answer" data-mb-for="ch178-ex05">

$B(x_1,x_2,x_3)=(-x_2,x_1,0)$ 单调且 Lipschitz 常数1，零点为第三轴，故 $P_Z(1,-2,3)=(0,0,3)$。静态方程第三行给 $z_3=3$，前两行是 $(\varepsilon I+J)(z_1,z_2)^T=\varepsilon(1,-2)^T$。因 $J^2=-I$，逆为 $(\varepsilon I-J)/(1+\varepsilon^2)$，故

$$
z_1=\frac{\varepsilon^2-2\varepsilon}{1+\varepsilon^2},\qquad
z_2=\frac{-2\varepsilon^2-\varepsilon}{1+\varepsilon^2}.
$$

两分子平方和为 $5\varepsilon^2(1+\varepsilon^2)$，所以到最近零点的距离恰为 $\sqrt5\,\varepsilon/\sqrt{1+\varepsilon^2}$。取 $\varepsilon_k=\varepsilon_0(k+1)^{-1/2}$、固定 $\tau\in(0,1/2)$、$\rho_k=O((k+1)^{-1})$，由解答3历史跟踪误差 $E_k=O((k+1)^{-1/2})$，故位置到静态点的距离同阶。静态距离亦为 $O(\varepsilon_k)=O((k+1)^{-1/2})$，三角不等式给到最近零点的实际位置距离同阶。这里更快的静态收敛率来自具体旋转结构，而非一般极大单调算子的无条件收敛率。

</div>


## 第一百七十九章

<div data-mb-solution="ch179-ex01-answer" data-mb-for="ch179-ex01">

取 $z\in Z$，由 $y_k-x_{k+1}\in\tau A x_{k+1}$ 和 $0\in Az$ 得 $\langle y_k-x_{k+1},x_{k+1}-z\rangle\ge0$。将 $y_k-z=(y_k-x_{k+1})+(x_{k+1}-z)$ 展开平方即得

$$
\phi_{k+1}+\|d_{k+1}-\alpha d_k\|^2
\le\|y_k-z\|^2.
$$

由于 $y_k-z=e_k+\alpha d_k$，而 $2\langle e_k,d_k\rangle=\phi_k-\phi_{k-1}+\|d_k\|^2$，所以

$$
\|y_k-z\|^2=(1+\alpha)\phi_k-\alpha\phi_{k-1}
+\alpha(1+\alpha)\|d_k\|^2.
$$

展开位移范数平方后，把右侧同类项合并，得

$$
\phi_{k+1}\le(1+\alpha)\phi_k-\alpha\phi_{k-1}
+\alpha\|d_k\|^2-\|d_{k+1}\|^2+
2\alpha\langle d_{k+1},d_k\rangle.
$$

用精确恒等式 $2\langle d_{k+1},d_k\rangle=\|d_k\|^2+\|d_{k+1}\|^2-\|d_{k+1}-d_k\|^2$，可得到更强的递推 $\phi_{k+1}\le(1+\alpha)\phi_k-\alpha\phi_{k-1}+2\alpha\|d_k\|^2-(1-\alpha)\|d_{k+1}\|^2-\alpha\|d_{k+1}-d_k\|^2$。舍去最后的非正项即题面要求的递推。上述仅用图单调性及预解存在性，不要求算子图单值或 Lipschitz。保留最后一项可用于正文临界 $\alpha=1/3$ 的弱收敛补充论证。

</div>

<div data-mb-solution="ch179-ex02-answer" data-mb-for="ch179-ex02">

定义 $E_k=\phi_k-\alpha\phi_{k-1}+2\alpha\|d_k\|^2$。由于 $\phi_{k-1}=\|e_k-d_k\|^2$，$E_k=(1-\alpha)\|e_k\|^2+2\alpha\langle e_k,d_k\rangle+\alpha\|d_k\|^2$。用 $2\|e\|\|d\|\le2\|e\|^2+\|d\|^2/2$，得到

$$
(1-3\alpha)\|e_k\|^2+\tfrac12\alpha\|d_k\|^2
\le E_k\le(1+\alpha)\|e_k\|^2+\tfrac32\alpha\|d_k\|^2 .
$$

前一题递推两边减去 $\alpha\phi_k$、加上 $2\alpha\|d_{k+1}\|^2$，即得 $E_{k+1}\le E_k-(1-3\alpha)\|d_{k+1}\|^2$。正性使求和后 $\sum_{k=0}^{N-1}\|d_{k+1}\|^2\le E_0/(1-3\alpha)$。另外 $\sum_{k=0}^{N-1}\|d_k\|^2\le\|d_0\|^2+E_0/(1-3\alpha)$。图残差 $w_{k+1}=(\alpha d_k-d_{k+1})/\tau$，用平方范数两项上界，得

$$
\min_{0\le k<N}\|w_{k+1}\|
\le\sqrt{\frac{2}{N\tau^2}
\left[\frac{(1+\alpha^2)E_0}{1-3\alpha}+\alpha^2\|d_0\|^2\right]}.
$$

这里先对残差平方求和再取平均及平方根，是存在某一步具有此上界，不是每个后期位置都具有该速率。

</div>

<div data-mb-solution="ch179-ex03-answer" data-mb-for="ch179-ex03">

第二题给有界位置、$d_k\to0$ 及每个 $z\in Z$ 对应的能量极限 $E_k(z)\to\ell_z$。于是 $\phi_k-\alpha\phi_{k-1}=\ell_z+o(1)$。令 $\widetilde\phi_k=\phi_k-\ell_z/(1-\alpha)$，则 $\widetilde\phi_k=\alpha\widetilde\phi_{k-1}+o(1)$。给任意 $\eta>0$，当指标充分大时扰动绝对值不超过 $(1-\alpha)\eta$，展开几何和得 $\limsup|\widetilde\phi_k|\le\eta$；令 $\eta\downarrow0$，距离平方具有极限。

位置有界，每个子列都有进一步弱收敛子列。对其中 $x_{k_j}\rightharpoonup p$，对应 $w_{k_j}\to0$。对任意图点 $(u,v)$，$\langle w_{k_j}-v,x_{k_j}-u\rangle\ge0$；因位置有界且图元素强收敛于零，极限为 $\langle-v,p-u\rangle\ge0$，由极大单调性 $0\in Ap$。

若另有弱聚点 $q\in Z$，则 $\phi_k(p)-\phi_k(q)=2\langle x_k,q-p\rangle+\|p\|^2-\|q\|^2$ 已有极限。沿趋 $p$ 和趋 $q$ 的弱子列分别取极限，两值之差为 $2\|q-p\|^2$，所以 $q=p$。若全序列不弱收敛到 $p$，存在连续线性泛函及子列，其泛函值离目标值有固定正距离；该子列再抽取弱收敛子列必趋 $p$，矛盾。这证明整个序列弱收敛，距离平方存在极限用来排除多个零点聚点，而图闭性用来确定聚点确为零点。

</div>

<div data-mb-solution="ch179-ex04-answer" data-mb-for="ch179-ex04">

若 $A$ 为 $\mu$-强单调，比较 $(x_{k+1},w_{k+1})$ 和 $(z,0)$ 给 $\langle y_k-x_{k+1},e_{k+1}\rangle\ge\tau\mu\|e_{k+1}\|^2$。第一、二题计算中保留此额外项的两倍，得

$$
E_{k+1}+(1-3\alpha)\|d_{k+1}\|^2+2\tau\mu\|e_{k+1}\|^2\le E_k .
$$

令 $\gamma=\min\{2\tau\mu/(1+\alpha),2(1-3\alpha)/(3\alpha)\}$，下降的后两项至少为 $\gamma[(1+\alpha)\|e_{k+1}\|^2+\frac32\alpha\|d_{k+1}\|^2]\ge \gamma E_{k+1}$。因此 $E_{k+1}\le E_k/(1+\gamma)$。对 $q=(1+\gamma)^{-1/2}$，归纳并用下界得到

$$
\|e_k\|\le\frac{q^k\sqrt{E_0}}{\sqrt{1-3\alpha}},
\qquad
\|d_k\|\le\sqrt{\frac2\alpha}\,q^k\sqrt{E_0}.
$$

强单调性也保证零点唯一，因为两个零点的强单调式左边为零。数值例 $\tau\mu=1/2,\alpha=1/4$ 给第一因子 $4/5$，第二因子 $2/3$，故 $\gamma=2/3$、$q=\sqrt{3/5}$，位置误差上界为 $2(3/5)^{k/2}\sqrt{E_0}$，速度界为 $\sqrt8(3/5)^{k/2}\sqrt{E_0}$。

</div>

<div data-mb-solution="ch179-ex05-answer" data-mb-for="ch179-ex05">

实平面识为复平面时 $A=i\omega I$ 单调（实内积为0），且 $I+\tau A$ 可逆，Minty 定理给极大单调性。唯一零点为0。令 $t=\tau\omega$，试解 $x_k=r^k$ 得特征多项式 $(1+it)r^2-(1+\alpha)r+\alpha=0$。在 $t=0$ 时根1与 $\alpha$ 不重合（$\alpha<1$），故显式根式选在0处平方根为 $1-\alpha$ 的局部解析分支，可写 $r=1+c_1t+c_2t^2+O(t^3)$。代入比较系数，依次得到

$$
c_1=-\frac{i}{1-\alpha},\qquad
c_2=-\frac{c_1^2+2ic_1}{1-\alpha}=\frac{2\alpha-1}{(1-\alpha)^3}.
$$

一阶项纯虚，二阶项实，故

$$
|r|^2=1+(2c_2+|c_1|^2)t^2+O(t^3)
=1+\frac{3\alpha-1}{(1-\alpha)^3}t^2+O(t^3).
$$

固定 $1/3<\alpha<1$，二阶系数严格为正，因此充分小 $t>0$ 时 $|r|>1$。此根非零，选 $x_{-1}=1/r,x_0=1$，由特征方程归纳得 $x_k=r^k$，范数按指数增长，故一般极大单调算子的统一惯性范围不能扩大到大于 $1/3$。这一步二阶展开不能直接判定临界值，但第179章进一步证明了该平面旋转例的精确边界：$t^2>(1+\alpha)(3\alpha-1)$ 时两个特征根均在单位圆内；在正等号边界有单位模根；在小于边界时存在模大于1的根。该判据由二根乘积模小于1及首一化系数满足 $|a-\overline a b|<1-|b|^2$ 的等价条件得出，证明见正文。

</div>

## 第一百八十章

<div data-mb-solution="ch180-ex01-answer" data-mb-for="ch180-ex01">

设 $A_\varepsilon=A+\varepsilon(I-a)$，它由单调性加上 $\varepsilon I$ 成为 $\varepsilon$-强单调关系。精确更新 $\widehat x=J_{\tau A_\varepsilon}y$ 等价于 $(y-\widehat x)/\tau-\varepsilon(\widehat x-a)\in A\widehat x$，移项即可得正文带参数的显式预解。实际候选点须具有 $u\in Ax$，并定义 $r=u+\varepsilon(x-a)+(x-y)/\tau$，$\|r\|\le\rho$。由两图点 $(x,r+(y-x)/\tau)$ 与 $(\widehat x,(y-\widehat x)/\tau)$ 属于 $A_\varepsilon$，由强单调性得

$$
\langle r-(x-\widehat x)/\tau,x-\widehat x\rangle
\ge\varepsilon\|x-\widehat x\|^2 .
$$

移项并用 Cauchy–Schwarz，若距离非零，可除以距离得到 $\|x-\widehat x\|\le\tau\rho/(1+\tau\varepsilon)$，零距离也成立。该估计必须基于真实图元素 $u\in Ax$；例如单纯相邻内层迭代变化很小，未经额外证明并不保证上述图残差小，故不能直接替代 $\rho$。

</div>

<div data-mb-solution="ch180-ex02-answer" data-mb-for="ch180-ex02">

二次型由对称双线性形式

$$
B((e,d),(f,g))
=(1-\alpha)\langle e,f\rangle+\alpha\langle e,g\rangle+
\alpha\langle d,f\rangle+\alpha\langle d,g\rangle
$$

上述双线性形式诱导的二次型还可写为 $(1-2\alpha)\|e\|^2+\alpha\|e+d\|^2$，由于 $0<\alpha<1/3$，它是可逆有界线性变换 $(e,d)\mapsto(\sqrt{1-2\alpha}\,e,\sqrt\alpha(e+d))$ 下的乘积 Hilbert 范数平方，故正定、满足范数公理，与原乘积范数等价且完备。令 $\mathcal N$ 为此范数。目标从 $z$ 变为 $z'$ 时，输入改变 $(z-z',0)$，由逆三角不等式得 $|F_k(z)-F_k(z')|\le\sqrt{1-\alpha}\|z-z'\|$。固定 $x_k,z$，新点改变 $\Delta$ 时，两分量同时改变 $(\Delta,\Delta)$，二次型在这一方向上等于 $(1+2\alpha)\|\Delta\|^2$，故历史距离改变的绝对值不超过 $\sqrt{1+2\alpha}\|\Delta\|$。这两个范数方向的系数精确，并不意味着历史收缩定理可直接将惯性参数扩大到 $1/2$。

</div>

<div data-mb-solution="ch180-ex03-answer" data-mb-for="ch180-ex03">

固定旧目标 $z_{\varepsilon_k}$，准确候选按上章强单调能量下降满足 $\widehat F_{k+1}(z_{\varepsilon_k})\le q_k F_k$，其中 $q_k=(1+\gamma_k)^{-1/2}$，$\gamma_k=\min\{2\tau\varepsilon_k/(1+\alpha),2(1-3\alpha)/(3\alpha)\}$。以上一题将准确点替换为不精确点，再替换目标，用第一题及静态相对参数连续性：

$$
F_{k+1}\le q_kF_k+
\sqrt{1+2\alpha}\frac{\tau\rho_k}{1+\tau\varepsilon_k}
+\sqrt{1-\alpha}D\frac{|\varepsilon_{k+1}-\varepsilon_k|}{\max(\varepsilon_{k+1},\varepsilon_k)} .
$$

记两附加项之和为 $b_k$。因为 $\varepsilon_k\to0$，在充分大的指标处 $\gamma_k=2\tau\varepsilon_k/(1+\alpha)$；$1-q_k=\gamma_k/[\sqrt{1+\gamma_k}(1+\sqrt{1+\gamma_k})]$，因此有固定正的常数上下界乘 $\varepsilon_k$。条件 $\sum\varepsilon_k=\infty$ 给 $\sum(1-q_k)=\infty$，两相对误差条件给 $b_k/(1-q_k)\to0$。任取 $\eta>0$，当指标充分大时递推变为 $F_{k+1}\le q_k F_k+(1-q_k)\eta$，故 $(F_{k+1}-\eta)_+\le q_k(F_k-\eta)_+$。连乘积趋于零，得到 $\limsup F_k\le\eta$，所以 $F_k\to0$。历史范数下界给 $\|x_k-z_{\varepsilon_k}\|\le F_k/\sqrt{1-3\alpha}$；静态路径强收敛于 $P_Za$，于是 $x_k$ 也强收敛于 $P_Za$。

</div>

<div data-mb-solution="ch180-ex04-answer" data-mb-for="ch180-ex04">

对 $\varepsilon_k=c(k+1)^{-p}$，$0<p<1$，由 $(1+s)^{-p}\ge1-ps$ 对 $s\ge0$ 得相邻参数比值变化不超过 $p/(k+1)$；同时正则化强度和发散。若 $\rho_k=O((k+1)^{-1})$，跟踪递推对充分大的 $k$ 有 $F_{k+1}\le(1-C(k+1)^{-p})F_k+b/(k+1)$，取 $C>0,b>0$ 且 $1-C(k+1)^{-p}\ge0$。令 $s=1-p$，比较 $G_k=M(k+1)^{-s}$，由切线下界 $G_{k+1}\ge G_k-Ms(k+1)^{-s-1}$。又

$$
(1-C(k+1)^{-p})G_k+b/(k+1)
=G_k-(CM-b)/(k+1).
$$

在当指标充分大时 $Ms(k+1)^{-s}\le MC/2$，取 $M\ge2b/C$ 且覆盖起始比较点，右侧不超过 $G_{k+1}$，归纳即 $F_k=O((k+1)^{-(1-p)})$。静态误差 $O(\varepsilon_k^\beta)$ 与跟踪误差相加，给绝对误差 $O((k+1)^{-p\beta}+(k+1)^{-(1-p)})$。前一指数随 $p$ 增大，后一随 $p$ 减小，故保证的较小指数在两者相等即 $p=1/(1+\beta)$ 时最大，值为 $\beta/(1+\beta)$。

同时 $u_{k+1}=r_{k+1}+(\alpha d_k-d_{k+1})/\tau-\varepsilon_k(x_{k+1}-a)\in Ax_{k+1}$，历史下界给 $d_k=O((k+1)^{-s})$，位置有界，且 $r_{k+1}=O((k+1)^{-1})$，所以 $\|u_{k+1}\|=O((k+1)^{-s}+(k+1)^{-p})$。这是实际可核对的原图元素范数，无需用未知最优点计算。

</div>

<div data-mb-solution="ch180-ex05-answer" data-mb-for="ch180-ex05">

对 $A(x_1,x_2)=(\lambda x_1,0)$，$\lambda>0$，零点集纵轴，锚点投影 $z_*=(0,a_2)$。解静态方程 $A z+\varepsilon(z-a)=0$，给 $(\lambda+\varepsilon)z_1=\varepsilon a_1$、$z_2=a_2$，故

$$
z_\varepsilon=\left(\frac{\varepsilon a_1}{\lambda+\varepsilon},a_2\right),\qquad
\|z_\varepsilon-z_*\|\le(|a_1|/\lambda)\varepsilon .
$$

准确惯性更新满足 $(1+\tau\varepsilon_k)x_{k+1}+\tau A x_{k+1}=y_k+\tau\varepsilon_k a$，代入 $y_k=(1+\alpha)x_k-\alpha x_{k-1}$，解两坐标得到

$$
\begin{aligned}
x_{k+1,1}&=\frac{(1+\alpha)x_{k,1}-\alpha x_{k-1,1}+\tau\varepsilon_k a_1}{1+\tau(\lambda+\varepsilon_k)},\\
x_{k+1,2}&=\frac{(1+\alpha)x_{k,2}-\alpha x_{k-1,2}+\tau\varepsilon_k a_2}{1+\tau\varepsilon_k}.
\end{aligned}
$$

没有正则项时第二坐标仅按惯性推进；例如两个初始第二坐标相等时它恒定，不必等于 $a_2$。正则项提供把平坦方向移动到锚点的收缩。取 $\beta=1$，$p=1/2$，且 $\rho_k=O((k+1)^{-1})$（精确求解为0），上一题给跟踪误差 $O((k+1)^{-1/2})$ 与静态偏差同阶，因此绝对位置误差为 $O((k+1)^{-1/2})$；原图元素范数也是 $O((k+1)^{-1/2})$。这里还可直接验证 $\|Ax_{k+1}\|=\lambda|x_{k+1,1}|\le\lambda\|x_{k+1}-z_*\|$。

</div>
