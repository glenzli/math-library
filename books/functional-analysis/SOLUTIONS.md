# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** $\|x\|_*$ 非负。若它为零，则 $x_1=0$ 且 $x_1-x_2=0$，故 $x=0$；反之，$\|0\|_*=0$。数乘把两项的绝对值同时乘以标量的绝对值。对任意 $x,y\in\mathbb R^2$，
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
在 $x=(1,1)$ 时左边的比较取等号，在 $x=(1,-1)$ 时右边的比较取等号，所以最大 $c=1$，最小 $C=3$。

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
由于 $f$ 在 $0$ 处连续且 $f(0)=0$，对任意 $\varepsilon>0$，当 $1/m$ 足够小时，右侧区间上的所有 $|f(s)|$ 都小于 $\varepsilon/2$，上确界便小于 $\varepsilon$。所以 $h_m$ 一致收敛到 $f$。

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
给定 $\varepsilon>0$，取 $N$ 使所有 $m\ge N$ 都有 $A-A_m<\varepsilon$。任取两项且下标都不小于 $N$，若下标不同，就把较小的下标用作上式的 $m$；若相同，距离为零。因此 $(s_m)$ 是 Cauchy 列。由 $X$ 完备，存在 $s\in X$ 使 $s_k\to s$。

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
同理，$u$ 在 $[a,1]$ 上处处为 $1$。由于 $a$ 可以任意靠近 $1/2$，$u(t)=1$ 对所有 $t\in(1/2,1]$ 成立。这和 $u(1/2)=0$ 一起，违背了 $u$ 在 $1/2$ 处的连续性。因此 $(u_m)$ 在 $C([0,1])$ 中没有积分范数下的极限，这个赋范空间不完备。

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

矩阵 $A_0$ 两列的绝对值和分别为 $1+3=4$ 和 $2+4=6$，故所求范数为 $6$，由 $e_2$ 达到。同一矩阵在例题 2.9 中的范数为 $7$；区别在于怎样度量输入和输出。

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
而对 $\mathbf 1$ 直接积分归纳假设中的等式，得到 $(V^{n+1}\mathbf 1)(t)=t^{n+1}/(n+1)!$。归纳完成。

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
三段在接点处连续，且 $\|f_\delta\|_\infty=1$。在中间区间之外，$wf_\delta=|w|$；在中间区间内，$0\le wf_\delta\le |w|\le 2\delta$。因此
$$
0\le \frac12-Lf_\delta
=\int_0^1 (|w|-wf_\delta)\,dt
\le 4\delta^2.
$$
令 $\delta$ 趋于零，由定义 2.3 得 $\|L\|\ge 1/2$，所以 $\|L\|=1/2$。

若某个单位向量 $f$ 达到此范数，必要时将 $f$ 换成 $-f$，可设 $Lf=1/2$。于是连续函数 $g=|w|-wf$ 非负且积分为零。若它在某一点为正，由连续性，它在该点附近一段正长度的区间上有正的下界，积分就会为正。所以 $g$ 处处为零。这迫使 $f(t)=-1$ 对 $t<1/2$ 成立，$f(t)=1$ 对 $t>1/2$ 成立，与 $f$ 在 $1/2$ 处连续矛盾。因此算子范数能被单位向量的输出范数任意逼近，却不能被某个单位向量达到。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。**　由命题 2.5，$\mathcal B(X,Y)$ 是赋范空间。按第一章的 Banach 空间定义，只需证明其中每个算子范数柯西序列都在该范数下收敛到空间内的算子。

设 $(T_n)$ 是这样的柯西序列。对任意固定的 $x\in X$，由命题 2.4，
$$
\|T_nx-T_mx\|_Y\le\|T_n-T_m\|\|x\|_X.
$$
所以 $(T_nx)$ 是 $Y$ 中的柯西序列。因 $Y$ 完备，定义 $Tx=\lim_{n\to\infty}T_nx$，得到映射 $T:X\to Y$。对任意 $x,z\in X$ 和 $\alpha,\beta\in\mathbb F$，线性及范数三角不等式给出
$$
\begin{aligned}
&\|T_n(\alpha x+\beta z)-(\alpha Tx+\beta Tz)\|_Y\\
&\qquad\le |\alpha|\|T_nx-Tx\|_Y+|\beta|\|T_nz-Tz\|_Y
\longrightarrow 0.
\end{aligned}
$$
而 $T_n(\alpha x+\beta z)$ 按定义也收敛到 $T(\alpha x+\beta z)$。同一序列的两个极限由三角不等式必有零距离，所以 $T$ 是线性的。

给定 $\varepsilon>0$，由算子范数下的柯西条件，存在 $N$，使得 $m,n\ge N$ 时 $\|T_n-T_m\|<\varepsilon/2$。固定 $n\ge N$ 和任意 $x\in X$，对上面的差值估计令 $m$ 趋于无穷。由三角不等式推出的 $|\|u\|_Y-\|v\|_Y|\le\|u-v\|_Y$，可在范数中取此极限，得到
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
各段在拼接处取值相同，且 $\|f\|_\infty=1$。因为 $(E_s-E_t)(f)=2$，定义 3.3 给出 $\|E_s-E_t\|_*=2$。

对任意固定的 $f\in C([0,1];\mathbb F)$，由 $f$ 在 $0$ 处连续，$E_{1/n}(f)=f(1/n)\to f(0)=E_0(f)$。然而对每个 $n$ 都有 $\|E_{1/n}-E_0\|_*=2$。若这列泛函有对偶范数极限，由命题 3.4，范数收敛会推出每个输入上的读数收敛到该极限的读数。因此范数极限只能是 $E_0$，与距离恒为 $2$ 矛盾。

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

为了求范数，先固定 $N$。对每个 $n\le N$，规定 $f_N(t_n)=\overline{c_n}/|c_n|$（当 $c_n\ne0$），或 $f_N(t_n)=0$（当 $c_n=0$）。这些点互不相同，所以可以按位置排序，在相邻点之间作线性插值，在最左点和最右点之外延续各自的端点值。若只有一个点，就取常值函数。插值段上的值是两个模不超过 $1$ 的标量的凸组合，模仍不超过 $1$，故 $f_N$ 连续且 $\|f_N\|_\infty\le1$。于是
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
左段斜率非正，右段斜率非负，故最小值在 $s=-1/2$ 处达到，为 $(1+a)/2$。所求数对恰为
$$
-1\le a\le 1,\qquad -\frac{1+a}{2}\le c\le \frac{1+a}{2}.
$$
区间只有一个点当且仅当 $a=-1$，此时 $c=0$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** $K$ 对加法封闭，所以当两个向量都在 $K$ 中时，次可加不等式两边都是 $0$。若有一个不在 $K$ 中，右端是 $+\infty$，不等式仍成立。正倍缩放不改变一个向量是否属于 $K$，所以正倍齐次性成立。倍数为零时，按题中的约定，两端都是 $0$。

在 $M$ 的原点处，$f=p=0$；在 $M$ 的非零点处，$p=+\infty$，故 $f\le p$。若有线性延拓 $F$，记 $c=F(0,1)$，则 $F(s,1)=s+c$。因所有 $(s,1)$ 都在 $K$ 中，控制条件要求 $s+c\le 0$ 对每个实数 $s$ 成立，没有实数 $c$ 能做到。具体地，引理 4.2 中上界端点的公式在这里给出 $U=\inf_{s\in\mathbb R}(-s)=-\infty$，并不是一个实数。原证明中用来为上界集合提供实数下界的 $-p(-x_0)$，在这里也是 $-\infty$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 对 $x_0\ne 0$，在 $\mathbb R x_0$ 上定义 $f_0(t x_0)=t\|x_0\|$。表示中的 $t$ 唯一，故 $f_0$ 定义良好且实线性。对每个 $t$ 都有
$$
|f_0(t x_0)|=|t|\|x_0\|=\|t x_0\|.
$$
因此 $f_0$ 有界，并在 $x_0/\|x_0\|$ 处达到单位球上的界 $1$，所以 $\|f_0\|=1$。由推论 4.7，它有范数为 $1$ 的延拓 $F\in X^*$，且 $F(x_0)=\|x_0\|$。

对任意 $\|F\|\le 1$ 的 $F\in X^*$，推论 4.7 证明中重述的算子范数估计给出 $|F(x)|\le\|x\|$。当 $x\ne0$ 时，上述构造以 $x$ 为 $x_0$ 就能取到等号。若 $x=0$，所有线性泛函都取值 $0$，而零泛函也在所取的集合中，所以此时最大值仍存在。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 若有界线性泛函 $F$ 在 $M$ 上为零，则对每个 $m\in M$，由算子范数估计，
$$
|F(x_0)|=|F(x_0-m)|\le \|F\|\,\|x_0-m\|.
$$
取下确界得 $|F(x_0)|\le\|F\|d$。若 $d=0$，这就证明了任意这样的 $F$ 在 $x_0$ 处都为零，等式右端的最大值由零泛函达到。

若 $d>0$，则 $x_0\notin M$。在 $M+\mathbb R x_0$ 上令 $f_0(m+t x_0)=td$。由引理 4.2 证明开头的唯一表示论证，这一定义无歧义，且 $f_0$ 实线性。若 $t\ne0$，因为 $-m/t\in M$，有
$$
\|m+t x_0\|=|t|\,\|x_0+m/t\|\ge |t|d=|f_0(m+t x_0)|.
$$
$t=0$ 时估计也成立。因此 $\|f_0\|\le1$。由推论 4.7，$f_0$ 有有界延拓 $F$，满足 $\|F\|\le1$、$F|_M=0$ 和 $F(x_0)=d$。先前的估计给出 $d\le\|F\|d$，故 $\|F\|=1$，而且 $F$ 达到了所求最大值。

特别地，若 $M$ 闭且 $x_0\notin M$，则 $x_0$ 有一个与 $M$ 不交的正半径开球，因而 $d>0$。这时构造出的泛函在 $M$ 上取零，在 $x_0$ 处取正值。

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

为了控制模长，若 $F(x)\ne 0$，取 $\lambda=\overline{F(x)}/|F(x)|$。于是 $|\lambda|=1$，且由复线性，$F(\lambda x)=|F(x)|$ 是非负实数。由于 $\operatorname{Re}F=u$，有
$$
|F(x)|=u(\lambda x)\le C\|\lambda x\|=C\|x\|.
$$
若 $F(x)=0$，同一估计直接成立。故 $\|F\|\le C$；又由 $F|_M=f$ 和单位球公式，$\|F\|\ge\|f\|=C$，所以范数保持。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1**

标准内积诱导的范数下，$\mathbb R^3$ 中的 Cauchy 序列逐坐标都是实数 Cauchy 序列。三个坐标各有极限，三个坐标的误差平方和因而趋于零，所以 $\mathbb R^3$ 满足定义 5.3 的完备性。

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
这个距离的最小值为 $1$，恰在 $|t|\le1$ 时取到。因此所有最近点是 $(t,0)$，其中 $-1\le t\le1$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3**

由命题 5.7，$M^\perp$ 是闭线性子空间，因而可以对它应用定理 5.8。任取 $x\in H$，写成 $x=m+r$，其中 $m=P_Mx\in M$、$r\in M^\perp$。由内积的对称性，$m$ 与 $M^\perp$ 中的每个向量正交。于是对闭子空间 $M^\perp$ 使用定理 5.5 的最近点判据，得到 $P_{M^\perp}x=r=x-P_Mx$，所以 $P_{M^\perp}=I_H-P_M$。

对称性也给出 $M\subseteq(M^\perp)^\perp$。反过来，若 $x\in(M^\perp)^\perp$，在上述分解中 $r\in M^\perp$，故
$$
0=\langle x,r\rangle=\langle m,r\rangle+\|r\|^2=\|r\|^2.
$$
所以 $r=0$，$x=m\in M$。两边的包含关系给出 $(M^\perp)^\perp=M$。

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
第一项在 $N^\perp$ 中，第二项在 $N$ 中。由命题 5.2 的勾股等式，总误差的平方是这两项的范数平方和。由定理 5.8，第一项的范数是 $d(x,N)$；又因 $P_Mx=P_M(P_Nx)$，第二项的范数是 $d(P_Nx,M)$。代入即得所求等式。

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

令 $u=v/\sqrt2$。对任意单位向量 $x$，置 $\lambda=\langle x,u\rangle$、$w=x-\lambda u$。由于 $\langle w,u\rangle=0$，展开内积得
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
第一项的读数为零，第二项在 $M^\perp$ 中。第五章的闭子空间投影定理适用于 Hilbert 空间 $H$ 和闭线性子空间 $M$，所以第一项是 $P_Mx$，也是 $M$ 中的唯一最近点。于是
$$
\operatorname{dist}(x,M)=\|x-P_Mx\|=\frac{|f(x)|}{\|y\|}.
$$

令 $x_*=y/\|y\|^2$，则 $f(x_*)=1$。所有满足 $f(x)=1$ 的向量恰为 $x_*+m$，其中 $m\in M$。因 $x_*\in M^\perp$，有
$$
\|x_*+m\|^2=\|x_*\|^2+\|m\|^2.
$$
因此唯一的最小范数向量是 $x_*$，范数为 $1/\|y\|=1/\|f\|$。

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

任意 $x\in\ell^2(\mathbb F)$ 的截断都在 $c_{00}(\mathbb F)$ 中，并按 $\|\cdot\|_2$ 收敛到 $x$，因为平方误差是平方可和级数的尾和。两个有界线性延拓在每个截断上取值相同，由连续性，它们在 $x$ 上也取值相同。这证明了唯一性。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4　解答。** $M$ 中的 Cauchy 列先在 $H$ 中有极限，而 $M$ 闭，故极限仍在 $M$ 中。因此 $M$ 带继承的内积是 Hilbert 空间。对 $M$ 应用定理 6.2，得到唯一的 $v\in M$ 使 $g(m)=\langle m,v\rangle$ 对所有 $m\in M$ 成立，且 $\|v\|=\|g\|$。

对 $H$ 应用同一定理，每个有界线性延拓必形如 $\widetilde g(x)=\langle x,y\rangle$，其中 $y\in H$。它在 $M$ 上等于 $g$，当且仅当 $\langle m,y-v\rangle=0$ 对所有 $m\in M$ 成立，也就是 $y-v\in M^\perp$。所以所有延拓的表示向量恰为 $v+w$，其中 $w\in M^\perp$。由定理 6.2 的范数等式和 $v$、$w$ 的正交性，
$$
\|\widetilde g\|^2=\|v+w\|^2=\|g\|^2+\|w\|^2.
$$
因此等范当且仅当 $w=0$。第五章的闭子空间投影定理适用于 $H$ 和 $M$，给出 $x-P_Mx\in M^\perp$。于是唯一的等范延拓为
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
这给出了 $h$ 在 $V$ 中的表示向量，与反例 6.5 矛盾。因此 $M^\perp=\{0\}$。

再设某个 $x\in V\setminus M$ 有最近点 $m_0\in M$，记 $r=x-m_0$。任取非零 $v\in M$，置 $t=\langle r,v\rangle/\|v\|_2^2$，则 $\langle r-tv,v\rangle=0$。由于 $m_0+tv\in M$，由正交时的平方范数公式得到
$$
\|x-(m_0+tv)\|_2^2
=\|r-tv\|_2^2
=\|r\|_2^2-|t|^2\|v\|_2^2.
$$
最近点的性质迫使 $t=0$。这对每个非零 $v\in M$ 成立，故 $r\in M^\perp=\{0\}$。于是 $x=m_0\in M$，矛盾。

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

这个范数不能取到。若 $\|f\|_\infty\le 1$ 且 $|A_nf-f(0)|=2$，则 $A_nf$ 与 $f(0)$ 必须分别取 $[-1,1]$ 的两个端点。必要时用 $-f$ 替换 $f$，可设 $f(0)=1$、$A_nf=-1$。由连续性，可取 $0<b<1/n$，使 $f$ 在 $[0,b]$ 上非负；其余地方也有 $f\ge -1$。于是 $A_nf\ge -1+nb>-1$，矛盾。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 趋零的序列有界，且逐项相加或数乘仍趋零。上确界范数的范数性质来自逐坐标应用实数绝对值的范数性质。

设 $(x^{(j)})$ 是 $c_0$ 中的 Cauchy 序列。因为
$$
|x_k^{(j)}-x_k^{(\ell)}|\le \|x^{(j)}-x^{(\ell)}\|_\infty,
$$
每个坐标都在 $\mathbb R$ 中收敛，记极限为 $x_k$。给定 $\varepsilon>0$，取 $J$，使 $j,\ell\ge J$ 时上式右端小于 $\varepsilon/2$。固定 $j\ge J$，对每个 $k$ 令 $\ell\to\infty$，得 $|x_k^{(j)}-x_k|\le\varepsilon/2$。因为这个固定的 $x^{(j)}$ 属于 $c_0$，当 $k$ 足够大时，$|x_k^{(j)}|<\varepsilon/2$，于是 $|x_k|<\varepsilon$。这证明 $x=(x_k)$ 属于 $c_0$。再对所有 $k$ 取上确界，得到 $\|x^{(j)}-x\|_\infty\le\varepsilon/2$ 对 $j\ge J$ 成立，故 $c_0$ 完备。

对任意 $x\in c_0$，保留前 $m$ 项、把其余项置零，得到一个属于 $c_{00}$ 的序列。它与 $x$ 的距离是 $\sup_{k>m}|x_k|$，随 $m\to\infty$ 趋于零，所以 $c_{00}$ 稠密。

$T_n$ 线性，且 $|T_nx|\le n\|x\|_\infty$。例 7.7 中的 $e_n$ 仍在 $c_0$ 的闭单位球中，因此 $\|T_n\|=n$。对 $x_k=k^{-1/2}$，有 $x\in c_0$，但 $T_nx=\sqrt n$ 无界。对比之下，每个 $x\in c_{00}$ 的读数最终都是零。这说明即便定义域是 Banach 空间，只在稠密子集上有点态界，也不能推出一致有界。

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
右端小于 $\varepsilon$，且与 $x$ 无关。对 $x\in K$ 取上确界，即得所求收敛。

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

若 $y\in T(B_X(0,r))$，就有某个原像的范数小于 $r$，于是 $p(y)<r$。反过来，若 $p(y)<r$，按下确界的定义，原像范数不可能全都大于或等于 $r$。因此 $y\in T(B_X(0,r))$。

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

恒等映射是线性双射，且 $\|f\|_1\le\|f\|_\infty$，所以它有界。取 $f_n(t)=t^n$，则 $\|f_n\|_\infty=1$，而 $\|f_n\|_1=1/(n+1)\to0$。这排除了逆映射的任何有限范数界。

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
于是 $\|z_n\|_X<1/n$，而 $\|Tz_n\|_Y=1$。由《数学分析》引理 10.3，有限维空间的范数与坐标最大范数等价（复空间可先看作实向量空间）。因此单位球面在实坐标下是闭有界集，故紧。于是 $(Tz_n)$ 有收敛子列，极限 $y$ 满足 $\|y\|_Y=1$。对应的输入子列仍趋向零，由零点判据应有 $y=0$，矛盾。因此 $T$ 有界。若 $Y=\{0\}$，则 $T$ 本来就是有界的零算子。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** $\|x\|_T$ 非负，且若它为零，则 $\|x\|_X=0$，从而 $x=0$。由 $T$ 线性，$\|\alpha x\|_T=|\alpha|\|x\|_T$；对 $x,z\in M$，将三角不等式分别用在 $x+z$ 和 $Tx+Tz$ 上，得到 $\|x+z\|_T\le\|x\|_T+\|z\|_T$。因此这是范数。

映射 $x\mapsto(x,Tx)$ 是从 $M$ 到 $\Gamma(T)$ 的线性双射，且乘积范数下 $\|(x,Tx)\|_\times=\|x\|_T$，所以它保持两点间的距离。若图像闭合，由引理 9.3，在 $X,Y$ 都是 Banach 空间的条件下，图像完备；于是 $(M,\|\cdot\|_T)$ 也完备。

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
若它在目标空间中有极限 $g$，则它也一致收敛到 $g$，所以 $g=0$。这与 $\|u_n\|_\ast\ge1$ 矛盾。由此直接看出目标空间不完备，而定义域仍是 Banach 空间。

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
后一项当 $N\to\infty$ 时趋于零，与 $n$ 无关。选定 $N$ 后，第一项由前 $N$ 个坐标的收敛性趋于零。这给出对任意 $h$ 的内积极限，由式 (10.2) 得弱收敛。

对于 $n e_n$，沿任何子列的固定坐标仍趋于零，因此若有弱极限，该极限的每个坐标都为零。可是固定 $h=(1/j)_{j\ge1}\in\ell^2(\mathbb F)$，有 $\langle n e_n,h\rangle=1$ 对所有 $n$ 成立，不可能在子列上收敛到 $\langle 0,h\rangle=0$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 由 $\|Du\|_2\le(\sup_j|s_j|)\|u\|_2$，$D$ 确实有定义且有界线性。假设 $s_j\to0$，令 $u^{(n)}\rightharpoonup0$。由命题 10.3，取有限 $R$ 使 $\|u^{(n)}\|_2\le R$。固定 $N$ 后，
$$
\|Du^{(n)}\|_2^2
\le \sum_{j=1}^{N}|s_j|^2|u_j^{(n)}|^2
    +R^2\sup_{j>N}|s_j|^2.
$$
共同上界保证先选 $N$ 可以使第二项任意小；其后令 $n\to\infty$，第一项趋于零，因为每个坐标是连续线性泛函。故 $\|Du^{(n)}\|_2\to0$。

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

**练习 11.5 解。** 若 $X^*=\{0\}$，由引理 10.2 有 $X=\{0\}$。否则，由 $X^*$ 可分，取单位球面上的稠密列 $(g_j)$（用引理 11.6 中对原稠密列作归一化的办法）。因 $\|g_j\|=1$，按上确界的定义存在 $\|x_j\|=1$ 使 $|g_j(x_j)|>1/2$：先在闭单位球中取读数大于 $1/2$ 的点，再把这个非零点归一化。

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

在 $X=c_0(\mathbb F)$ 中取第十一章的 $f(x)=\sum_{j\ge1}2^{-j}x_j$，视为从 $c_0$ 到 $\mathbb F$ 的算子。它非零，值域是一维，故由命题 12.4 紧。它的范数是 $1$，却没有任何 $\|x\|_\infty\le1$ 能使 $|f(x)|=1$，证明已见第十一章推论 11.8 后的算例。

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

现在取 $x^{(N)}=(\underbrace{1,\ldots,1}_{N\ \text{项}},0,\ldots)$，则 $\|x^{(N)}\|_\infty=1$。$y^{(N)}=T(x^{(N)})$ 在 $\ell^2$ 中收敛到 $y=(1/j)_{j\ge1}$，所以它在继承 $\ell^2$ 范数的 $Y$ 中是 Cauchy 列。可是若 $y\in Y$，应有 $y_j=x_j/j$ 对某个 $x\in c_0$ 成立，迫使 $x_j=1$ 对每个 $j$ 成立，不可能。由于任何 $Y$ 中的范数极限也是 $\ell^2$ 中的极限，$(y^{(N)})$ 在 $Y$ 中没有收敛子列，特别地它不在 $Y$ 中收敛。由命题 12.2，$T$ 不紧。这个例子中 $X$ 本身完备，失效的是值域的完备性。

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
所有系数都在 $[-1,1/2]$，且这两个端点分别在 $j=1$ 与 $j=2$ 取到。所以 $q_D$ 的下确界是 $-1$，上确界是 $1/2$，分别由 $e_1,e_2$ 实现。只取最大正读数无法得到 $\|D\|$。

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

若改为 $\operatorname{span}\{e_1,\ldots,e_n\}$，则 $n=1$ 时已纳入因子 $1$ 的方向，只漏掉因子 $1/2$ 的方向，范数误差为 $1/2$；从 $n=2$ 起两个方向都在其中，压缩的零延拓等于 $T$，误差为零。这里仅增加维数没有用，关键是增加的方向是否包含算子实际作用的部分。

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

这里 $K=\min$ 对最大坐标距离是 $1$-Lipschitz：若两个坐标各改变至多 $h$，它们的最小值也改变至多 $h$。所以 (13.6) 给出范数误差不超过 $1/m$。而谱分解及上面的 $\lambda_j>0$ 说明 $q_T$ 非负、其单位向量最大读数为 $\lambda_1=4/\pi^2$。$A_m$ 在 $H_m$ 的二次型与 $T$ 相同，故它的最大特征值不超过 $\lambda_1$。另一方面，$P_mTP_m$ 也非负，所以其范数是有限矩阵的最大特征值；由算子范数误差得 $0\le 4/\pi^2-\lambda_{\max}(A_m)\le1/m$。有限矩阵的计算因此可和连续问题直接比较。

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
即使右端为零，也只能把 $w_n$ 放在 $E_\lambda$ 里。比如在 $\mathbb R^2$ 中取 $T=I$、$H_n=\mathbb R^2$、$\lambda=\mu_n=1$。可以让 $w_n$ 在两根坐标轴的单位向量之间交替，距离始终为零，却没有单一的向量极限。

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
只对核与变动的上限求导，不对 $f$ 求导，因此连续 $f$ 足以使 $w$ 连续可微且满足所需的方程。由 $w(0)=0$、$w'=u$ 知 $w=Vu$，故候选确实给出唯一解。该公式也直接有界，因为 $\sup_{0\le s\le t\le1}|e^{\alpha(t-s)}|\le e^{|\alpha|}$。它对 $\alpha=0$ 同样有效。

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
这解释了右移算子为什么在圆周上一定有近似特征向量，而这条一般结论并不管圆盘内部。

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
这个向量趋于零，尽管某些方向在头一步明显被放大。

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

**练习 16.2 解。** 在三个对角值 $-2,0,3$ 上，$g$ 都为零，故命题 16.3 给出 $\|g(A)\|=0$。所以 $g(A)=0$，而 $f(A)=I+g(A)=I$。虽然 $g$ 在区间内其他点可以不为零，但差 $f-1$ 在整个谱上为零，这才是控制算子范数的集合。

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

**解。** 令 $y\in D(A^*)$，取标准基向量 $e_n$ 作测试，得到 $(A^*y)_n=ny_n$。故 $y$ 必须在题设的最大对角域内；反之若 $(ny_n)\in\ell^2$，用 Cauchy–Schwarz 在伴随定义中即可得到表示。因此 $A^*=A$。$u_n=n^{-s}$ 属于该域恰在 $\sum n^{2-2s}<\infty$，即 $s>3/2$。逆算子逐项乘 $1/(n-i)$，范数是 $\sup_{n\ge1}|n-i|^{-1}=1/\sqrt2$，在第一基向量上取到。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 对任意 $u\in D(A)$，截到第 $N$ 项的 $u^{(N)}$ 与 $Au^{(N)}$ 分别在平方和中趋于 $u,Au$，故最大对角图的每个点都在限制图的闭包内。反过来，若有限支撑序列在图中趋于 $(u,w)$，则每个坐标的极限给 $w_n=nu_n$，所以 $u\in D(A)$、$w=Au$。如 $u_n=n^{-2}$ 就在最大域但不在 $c_{00}$，故限制图不闭。闭图像定理要求算子定义在一个 Banach 空间上并有闭图；在原 $\ell^2$ 口径，限制图不闭且 $c_{00}$ 不完备，最大闭算子也不定义在全部 $\ell^2$ 上。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 在 $H^1$ 内解 $-iv'=\pm iv$。对正号给 $v'=-v$，故 $\ker(A^*-iI)=\operatorname{span}\{e^{-x}\}$；对负号给 $v'=v$，故 $\ker(A^*+iI)=\operatorname{span}\{e^{x}\}$。由（17.1）它们分别是 $\operatorname{ran}(A+iI)$、$\operatorname{ran}(A-iI)$ 的正交补。原算子闭且对称，平方范数下界使这两个值域闭（同定理 17.2 的闭值域论证），故各有余维一。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 紧支撑光滑测试仍给伴随向量在 $H^1$，其作用是 $-iv'$。对一般 $u$ 积分分部，边界项是 $-i u(0)(e^{i\theta}\overline{v(1)}-\overline{v(0)})$。测试函数的 $u(0)$ 可任取，所以它恒消失当且仅当 $v(1)=e^{i\theta}v(0)$，恰与原定义域相同。解 $-iu'=\lambda u$ 得 $u(x)=u(0)e^{i\lambda x}$，端点关系给 $\lambda=\theta+2\pi k$、$k\in\mathbb Z$。相应向量 $e^{i(\theta+2\pi k)x}$ 是标准 Fourier 基乘一个模为一的函数，故为完备正交基。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 若 $\delta=\inf_n|a_n-z|>0$，给定 $f\in\ell^2$，逐项解 $u_n=f_n/(a_n-z)$。它是 $L^2$ 意义下的平方可和序列，且 $|a_n/(a_n-z)|\le1+|z|/\delta$ 保证 $u$ 在算子域；逆有界且唯一。若 $\delta=0$，要么某个 $a_n=z$ 直接给非零核，要么找标准基向量序列使 $\|(A-zI)e_n\|\to0$，与有界逆的下界矛盾。故谱是序列值的闭包。若实聚点 $z$ 不等于任一 $a_n$，逐项本征方程只容许零向量，例如 $a_n=1/n$ 时的 $z=0$。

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

**解。** 两者的内部方程都是 $-u''+u=1$。Dirichlet 条件下取 $u(x)=1-\cosh(x-1/2)/\cosh(1/2)$，直接代入满足方程与两端零值；由定理 18.1 的唯一性就是结果。Neumann 条件下 $u\equiv1$ 满足方程与两端零导数，也由同一定理唯一。内部同一个方程允许加上齐次解，而不同的型域确定不同的端点要求，因此消去的是不同的齐次自由度。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** $b\ge0$ 给非负性；两端迹由第十七章的 $|u(x)|\le\|u\|_2+\|u'\|_2$ 控制。新型范数在 $H^1$ 范数之上，又被其常数倍控制，故完备。用内部测试函数见 $Au=-u''$、$u\in H^2$。积分分部后附加边界项为
$$
(u'(1)+bu(1))\bar v(1)+(-u'(0)+bu(0))\bar v(0).
$$
$v\in H^1$ 的两个迹可独立取值，所以要求 $u'(0)=bu(0)$ 且 $u'(1)=-bu(1)$。反过来任何满足这两式的 $H^2$ 函数使边界项消失，故属于算子域。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 定理给 $R:H\to V$ 有界，和紧包含 $V\hookrightarrow H$ 复合后在 $H$ 上为紧算子。它自伴非负且 $\ker R=\{0\}$，故第十三章给一组完备的正交特征向量，对应特征值 $\mu_j>0$；在无限维时这些值按重数计趋于零。对每个 $R e_j=\mu_j e_j$，有 $e_j=R(e_j/\mu_j)\in D(A)$，所以 $Ae_j=(\mu_j^{-1}-1)e_j$。反之 $Ae=\lambda e$ 时 $R e=(\lambda+1)^{-1}e$，故没有额外的特征值；完备性来自 $R$ 的特征基已张成 $H$。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解答 19.1。** 对连续 $f$，$\langle f(A)x,x\rangle$ 是四个对角值按 $|x_j|^2$ 加权的和，$\langle f(A)x,y\rangle$ 则按 $x_j\bar y_j$ 加权。合并两个零坐标得
$$
\mu_x=\delta_{-2}+5\delta_0+9\delta_3,\qquad
\mu_{x,y}=2\delta_{-2}+3\delta_0-3\delta_3.
$$
$(-1,3]$ 含 $0$ 与 $3$ 而不含 $-2$，所以 $E((-1,3])x=(0,2,i,3)$。这里两个零坐标的贡献一起落在同一个谱点，单点质量并不代表该谱空间只有一维。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解答 19.2。** $E([1/3,2/3])$ 乘以该区间的指标，故
$$
\|E([1/3,2/3])x\|^2
=\int_{1/3}^{2/3}(1+t)^2dt
=\left[t+t^2+\frac{t^3}{3}\right]_{1/3}^{2/3}
=\frac{61}{81}.
$$
另外两区间不交，它们的投影和是中区投影的正交补。因此第二个平方范数是 $\|x\|^2-61/81=7/3-61/81=128/81$，不是把两个向量的长度直接相加。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解答 19.3。** 因 $B\subseteq B_n$，有 $E(B_n)-E(B)=E(B_n\setminus B)$。后一个集合列递减到空集，各 $\mu_x$ 有限，故
$$
\|(E(B_n)-E(B))x\|^2=\mu_x(B_n\setminus B)\longrightarrow0.
$$
这给出强收敛。在 $L^2([0,1])$ 的 $M_t$ 模型中，取 $B_n=(0,1/n)$，则 $B=\varnothing$，但每个 $B_n$ 有正测度，故其投影非零、算子范数为 $1$。对每个固定向量质量趋零，与能按 $n$ 选择不同单位向量取到范数，并不矛盾。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解答 19.4。** 令 $B=\{|t-s|\ge\delta\}$。由 (19.5)，
$$
\|(A-sI)x\|^2
=\int |t-s|^2\,d\mu_x
\ge\delta^2\mu_x(B)=\delta^2\|E(B)x\|^2.
$$
取平方根即得。若 $H=\mathbb C$ 且 $A=(s+\delta)I$，则整个谱恰落在 $B$ 的阈值上，$E(B)=I$，而 $\|(A-sI)x\|=\delta\|x\|$。非零 $x$ 达到等号，所以对全部算子不能统一降低常数 $\delta^{-1}$。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解答 19.5。** 令 $B=K\cap(\lambda-\varepsilon,\lambda+\varepsilon)$，取连续函数 $f(t)=\max(0,1-|t-\lambda|/\varepsilon)$。它在 $K\setminus B$ 为零，在 $\lambda$ 为一。若 $E(B)=0$，由 (19.5) 每个 $x$ 均有 $f(A)x=0$，但连续演算的等距性说 $\|f(A)\|=\|f\|_K=1$，矛盾。故可在 $E(B)$ 的值域取单位向量 $x_\varepsilon$；其谱质量集中于 $B$，于是 $\|(A-\lambda I)x_\varepsilon\|^2=\int |t-\lambda|^2\,d\mu_{x_\varepsilon}\le\varepsilon^2$。这只用了每个邻域都有谱质量，没有要求单点 $\{\lambda\}$ 的投影非零；例如 $M_t$ 没有这样的单点特征向量。

</div>

[返回第十九章习题](19_spectral_measures_and_bounded_borel_calculus.md#习题)

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解答 20.1。** 在乘法模型，$\mu_x(B)=\int_B|x(t)|^2dt$，所以 $\mu_x$ 就是 Lebesgue 测度限制在 $[0,1/2]$。$f(A)x=f\mathbf1_{[0,1/2]}$；连续函数在这一测度的 $L^2$ 中稠密，故 $H_x$ 是所有支撑在 $[0,1/2]$ 内（按几乎处处理解）的函数。取另一个向量 $y=\mathbf1_{(1/2,1]}$，同理生成支撑在另一半的空间。这两个空间彼此正交，分解任意函数成两半相加就得到整个 $L^2([0,1])$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解答 20.2。** $f(A)1=f$，而连续函数在 $L^2(\mu)$ 中稠密，所以 $1$ 循环。$T_g=M_g$：在质量 $1/3$ 的原子上取值 $2$，在其余部分取值单位圆。$2$ 的每个小邻域因原子而有正质量；单位圆每点的任一邻域的逆像包含正长度的弧参数区间，因而也有正质量。反之，离开紧集 $\{2\}\cup\mathbb T$ 就有一个邻域的逆像为空。故
$$
\|T_g\|=2,\qquad \sigma(T_g)=\{2\}\cup\mathbb T.
$$
乘法的特征向量只能支撑在对应的水平集上；对单位圆上每个值，水平集至多有限个参数点、Lebesgue 测度为零。只有 $\lambda=2$ 持有原子，是唯一的特征值，对应原子方向。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解答 20.3。** 由 (20.3)，$f_\beta$ 属于 $A^{-1}$ 的定义域恰在
$$
\int_0^1 t^{2\beta-2}\,dt<\infty,
$$
也就是 $2\beta-2>-1$，即 $\beta>1/2$。此条件当然已保证 $f_\beta\in L^2$；等号时仍是对数发散。取 $u_n=\mathbf1_{[1/n,1]}$，它除以 $t$ 后仍平方可积，所以在 $\operatorname{ran}A$。但 $\|u_n-1\|_2^2=1/n\to0$，而 $1/t$ 在 $(0,1)$ 上不平方可积，故 $1$ 不在 $\operatorname{ran}A$。这里的逆有稠密定义域，但该定义域并不闭。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解答 20.4。** $\mu(\{0\})=0$，而每个 $0$ 的邻域都包含某个 $1/n$ 并有正质量；对坐标乘法用 (20.2) 得 $0\in\sigma(A)$。直接地，单位向量 $2^{n/2}\mathbf1_{\{1/n\}}$ 被 $A$ 乘以 $1/n$，也见到 $A$ 不可能有有界逆。但 $t f(t)=0$ 几乎处处迫使 $f$ 支撑在零质量的 $\{0\}$，所以 $0$ 不是特征值。$T_g=M_g$ 只看见原子上的 $(-1)^n$，两个符号都有正质量，故谱为 $\{-1,1\}$。改动 $g(0)$ 不改动任何等价类上的乘法，不会把 $17$ 带进谱。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解答 20.5。** 对非零 $x=(u,v)$，令 $y=(-\bar v,\bar u)$。它仍在同一个 $L^2$ 直和，且 $\|y\|=\|x\|>0$。对任意连续 $f$，
$$
\langle (fu,fv),y\rangle
=\int_0^1\bigl(-fuv+fvu\bigr)\,dt=0.
$$
因而 $y$ 垂直于 $x$ 生成的循环子空间，该子空间不可能等于整个空间。零向量当然不循环。另一方面，$(1,0)$ 与 $(0,1)$ 各自循环生成一个标准分量，因为连续函数在各自的 $L^2([0,1])$ 中稠密。这里的障碍是同一段谱有两个独立分量，不是谱集里缺了点。

</div>

[返回第二十章习题](20_cyclic_spectral_representation_and_unbounded_multipliers.md#习题)

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 各坐标的相位模为一，故给出酉群。对任意 $x\in\ell^2$，平方和中的每一项 $|(e^{ita_n}-1)x_n|^2$ 趋于零，并由 $4|x_n|^2$ 支配，所以强连续。若 $(a_nx_n)\in\ell^2$，由 $|(e^{ita_n}-1)/t|\le |a_n|$ 及平方和支配收敛，差商趋于 $(ia_nx_n)$。反过来差商若强收敛，每个坐标的极限都是 $ia_nx_n$，故必须平方可和。因此 $Gx=(ia_nx_n)$，定义域为 $\{x:(a_nx_n)\in\ell^2\}$。选 $|a_{n_j}|\to\infty$ 及 $t_j=\pi/|a_{n_j}|$，则 $U_{t_j}e_{n_j}=-e_{n_j}$，给 $\|U_{t_j}-I\|\ge2$；酉性给反向上界，故等号成立。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 平移平均区间后取差商，得到 $G x_a=(U_a x-x)/a$，故 $\|G x_a\|\le2\|x\|/a$。当 $a_n=n$、$x_n=1/n$ 时，$x$ 平方可和，而 $(n x_n)$ 恒为一，不在 $\ell^2$。直接积分给 $(x_a)_n=(e^{ina}-1)/(i n^2a)$，所以 $n(x_a)_n$ 由 $2/(an)$ 控制且平方可和，即 $x_a$ 确在生成元定义域。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 有 $R_\pm(\lambda)x$ 的第 $n$ 个坐标为 $x_n\int_0^\infty e^{-(\lambda\mp in)t}\,dt=x_n/(\lambda\mp in)$。因此算子范数为 $\sup_{n\ge1}(\lambda^2+n^2)^{-1/2}=(\lambda^2+1)^{-1/2}$，由 $e_1$ 取到。它严格小于一般估计的 $1/\lambda$；后者只使用酉性，没有读出该算子的频谱离零有多远。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 若 $c\ne0$，令 $s=ct$，则 $(U_{ct}x-x)/t=c(U_sx-x)/s$。由于 $s$ 可从两侧趋零，极限存在恰当且仅当 $x\in D(H)$，新差商生成元为 $ciH$、自伴生成元为 $cH$，定义域不变。若 $c=0$，全体算子恒为 $I$，差商在全空间为零，所以自伴生成元为定义在全空间的零算子；不能保留原来的可能较小定义域。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 若 $\|U_t-I\|\to0$，则 $\|J_a-I\|\le\sup_{0\le s\le a}\|U_s-I\|\to0$，且 $\operatorname{ran}J_a\subseteq D(G)$。充分小的 $a$ 使 $J_a$ 由 Neumann 级数可逆，于是 $D(G)=\mathcal H$。$G$ 是闭算子，闭图像定理给它有界，故 $H=-iG$ 有界。反过来若 $H$ 有界且定义在全空间，(21.2) 对每个 $x$ 都成立，因 $\|U_s\|=1$ 得 $\|(U_t-I)x\|\le |t|\|H\|\|x\|$，即算子范数连续。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 有限支撑向量在 $D(A)$ 且稠密；若 $x_j\to x$ 与 $Ax_j\to y$ 于 $\ell^2$，逐坐标极限给 $y_n=-nx_n$，证明闭性。逐坐标求逆得 $(R_\lambda x)_n=x_n/(\lambda+n)$，它确映入定义域，因为 $n/(\lambda+n)\le1$。逆单值且全满对应 $\lambda I-A$ 双射。准确范数 $1/(\lambda+1)$ 由 $e_1$ 取到，并不超过 $1/\lambda$。半群为 $(T(t)x)_n=e^{-nt}x_n$，由平方和支配知强连续与收缩；在最大定义域上用 $(1-e^{-tn})/t\le n$ 支配差商的平方和，得生成元是 $A$；反过来用逐坐标极限排除更多向量。故由定理唯一。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** $J_\lambda$ 的第 $n$ 个对角元为 $\lambda/(\lambda+n)$，所以 $\|J_\lambda-I\|=\sup_{n} n/(\lambda+n)=1$。$A_\lambda$ 的第 $n$ 个对角元为 $-\lambda n/(\lambda+n)$，故 $T_\lambda(t)$ 的对应对角元是 $e^{-t\lambda n/(\lambda+n)}$，真实半群是 $e^{-tn}$。对每个固定 $\lambda,t>0$，令 $n\to\infty$，二者之差趋于 $e^{-t\lambda}$，所以算子范数差至少此数。在时间窗 $[0,T]$ 中取 $t=1/\lambda$（$\lambda$ 足够大时落入其中），下界为 $e^{-1}$，故并非算子范数一致收敛。正文的结论是对**每个固定向量**一致。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 解 $u'+\lambda u=f$、$u(0)=0$ 得
$$
u(x)=\int_0^x e^{-\lambda(x-s)}f(s)\,ds .
$$
将 $f$ 延零到负半轴，右侧是与 $e^{-\lambda t}\mathbf1_{t>0}$ 的卷积；由卷积 $L^1*L^2$ 界，$\|u\|_2\le\|f\|_2/\lambda$。局部原函数求导给 $u'=f-\lambda u\in L^2$，且 $x\downarrow0$ 时 $\lvert u(x)\rvert\le\sqrt x\,\|f\|_{L^2(0,x)}\to0$。乘 $e^{\lambda x}$ 可知零边界的齐次解只有零，所以所给公式确为逆。

$C_c^\infty(0,\infty)$ 使定义域稠密；图收敛保留弱导数，而对绝对连续的 $w\in H^1(0,\infty)$，取 $R_j\to\infty$ 使 $w(R_j)\to0$，对 $|w|^2$ 积分分部可得 $|w(0)|^2\le2\|w\|_2\|w'\|_2$，所以零迹也保留，$A$ 闭。最后 $S(t)f(x)=\mathbf1_{\{x>t\}}f(x-t)$ 显然是半群且保持范数，由延零后的平移连续性得强连续。其 Laplace 积分即上述逆公式；因此 $S$ 的生成元与 $A$ 有同一个预解，定义域都是预解的值域，算子相同。这验证了右移与左侧补零的结论。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** $e^{tA}=e^{-t}\left(\begin{smallmatrix}1&bt\\0&1\end{smallmatrix}\right)$。对解 $x'=Ax$，
$$
\frac{d}{dt}\|x\|_2^2=-2(x_1^2+x_2^2)+2b x_1x_2
\le (|b|-2)\|x\|_2^2 .
$$
所以 $|b|\le2$ 时欧氏范数不增，给收缩半群。若 $|b|>2$，从 $x_1=\operatorname{sgn}(b)x_2\ne0$ 的初值出发，零时刻的平方范数导数为正，故不能收缩。所有这些矩阵的特征值都是 $-1$；谱告诉轨道最终衰减，却不排除非正规耦合造成的短时放大。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 第 $n$ 项为 $(1+t/n)^{-n}I$，准确极限为 $e^{-t}I$。展开指数，
$$
-n\log(1+t/n)=-t+\frac{t^2}{2n}+O(n^{-2}),
\qquad
(1+t/n)^{-n}-e^{-t}=\frac{e^{-t}t^2}{2n}+O(n^{-2}).
$$
因此固定 $t$ 时具体误差为 $O(1/n)$，优于仅由时间波动方差与轨道 Lipschitz 界所得的一般 $O(1/\sqrt n)$。这里的更快速度利用了这一个标量指数的二阶展开，不能只由一般半群假设推出同样误差常数。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 若 $\|g_n\|_\infty\le M$，且 $g_n(k)\to g(k)$，则 $|g(k)|\le M$。对 $x\in\ell^1$，
$$
\left|\sum_{k\ge1}(g_n(k)-g(k))x_k\right|
\le\sum_{k\le K}|(g_n(k)-g(k))x_k|+2M\sum_{k>K}|x_k|.
$$
先取 $K$ 使尾项小，再取 $n$ 使有限和小，得到弱星收敛。无共同范数界时，取 $g_n=2^n e_n$，每个固定坐标最终为零。但对 $x=(2^{-k})_{k\ge1}$，有 $g_n(x)=1$，所以不能弱星趋于逐坐标极限 $0$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 对任意 $x\in\ell^1$，$g_n(x)=\sum_{k\ge n}x_k\to0$，所以 $g_n$ 弱星趋零。收敛序列空间 $c$ 中的极限泛函 $L_0(a)=\lim_{k\to\infty}a_k$ 线性且范数为一，按 Hahn–Banach 可延为 $\ell^\infty$ 上的范数一线性泛函 $L$。每个固定 $g_n$ 本身是趋于一的收敛序列，故 $L(g_n)=1$。弱拓扑要求所有这类 $\ell^\infty$ 的连续线性泛函读数均趋零，因此没有弱收敛到零。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 对每个 $n$，定义 $h_n(A)=1$ 若 $n\in A$，否则为 $0$，这里 $A\in I$。它定义范数不超过一的泛函 $x\mapsto\sum_{A\in I}x_A h_n(A)$，该和绝对收敛。给任一子列 $(n_j)$，取 $A=\{n_2,n_4,n_6,\ldots\}$，再用只在坐标 $A$ 为一的 $\ell^1(I)$ 向量测试，所得读数在 $0,1$ 间交替。故子列不弱星收敛。定理 23.1 给一般弱星紧性，而它的序列紧结论另有可分性假设；这里两两距离为二的单位坐标向量有不可数个，空间不可分。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 选 $N$ 使 $\sum_{k>N}|f_i(k)|<\epsilon$ 对每个 $i$ 同时成立；有限多个绝对可和数列各有这样的阈值，取其中最大者。$s_N$ 的范数为一，而 $|f_i(s_N)-\mathbf1(f_i)|\le\sum_{k>N}|f_i(k)|$。若 $s_N$ 在 $c_0$ 弱趋于 $s$，用坐标向量 $e_k\in\ell^1$ 测试，须有 $s_k=1$ 对所有 $k$ 成立；这样的 $s$ 不属于 $c_0$。所以有限读数总能逐步通过，但原空间没有同时实现它们的点。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 若 $\Lambda$ 弱星连续，在零附近存在由 $x_1,\ldots,x_m$ 与某 $\epsilon>0$ 指定的基本邻域，使其中 $|\Lambda(f)|<1$。令 $T(f)=(f(x_1),\ldots,f(x_m))$。当 $Tf=0$，任意实倍数 $tf$ 都在此邻域，故 $|\Lambda(tf)|=|t|\,|\Lambda(f)|<1$ 对所有 $t$ 成立，推出 $\Lambda(f)=0$。因此可在 $\operatorname{im}T$ 上良定义 $\lambda(Tf)=\Lambda(f)$。这是有限维线性泛函，延拓到 $\mathbb R^m$ 可写为 $\lambda(y)=\sum_i\alpha_i y_i$，于是 $\Lambda(f)=f(\sum_i\alpha_i x_i)$。反之，单个向量上的评估按弱星拓扑定义连续。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 若有坐标绝对值小于一，沿这个坐标作相同大小的正负小扰动，得到两个不同的球内点以所选点为中点，因而它不是极点。若每个坐标是 $\pm1$，在任意非平凡凸分解中，该坐标取到区间的端值只能两端都等于它，故所选点是极点。$x_1-x_2$ 最大值为 $2$，达到当且仅当 $x_1=1,x_2=-1$，故这些条件定义一个面，其余坐标任在 $[-1,1]$。同样的逐坐标论证给出该面的极点：前两坐标固定，其余各取 $\pm1$。$r=2$ 时它只剩一个点。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 若有坐标 $|a_k|<1$，只改这一项作正负对称的小扰动，得到非平凡分解；若所有 $|a_k|=1$，任何凸分解的每个坐标都被区间端值强制相同。所以极点正是符号序列。两条符号序列等权平均在第一坐标只能取 $-1,0,1$，无法在单个坐标读数下以误差小于 $1/2$ 近似 $a=\frac12 e_1$。式 (24.1) 则允许任意有限个极点与非负权重；对每份有限读数列表和容差，都能找出一组凸组合同时逼近，并不要求固定只用两个等权项。比如第一坐标的 $1/2$ 已可由 $1,-1$ 按 $3/4,1/4$ 得到。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 由三角不等式 $\|\mu-\nu\|\le2$。令 $A$ 为 $\nu$ 的有限支撑，取 $g_\delta(x)=\min(1,\operatorname{dist}(x,A)/\delta)$，再令 $f_\delta=2g_\delta-1$。它连续且范数至多一，在 $A$ 上为 $-1$，距 $A$ 至少 $\delta$ 处为 $1$。射到 $[0,1]$ 的全部 $\delta$ 邻域长度至多 $2|A|\delta$，所以 $\mu(f_\delta)\ge1-4|A|\delta$，且 $\nu(f_\delta)=-1$。令 $\delta\downarrow0$，得到算子范数至少 $2$。有限矩求积只匹配预先指定的有限个测试函数；这里用于区分的 $f_\delta$ 可以随 $\nu$ 的支撑改变，因此并无矛盾。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 取两点 $s=\pm1/\sqrt3$，各给权重 $1/2$，一阶与三阶矩因对称性为零，二阶矩为 $1/3$，与 $\frac12\int_{-1}^1 s^2\,ds=1/3$ 相符。若仅一个点，一阶矩零迫使它是 $0$，而这给二阶矩零，故不可能。指定的两点给四阶矩 $1/9$，真正的均匀测量四阶矩为 $1/5$，所以这一组不匹配四阶矩。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 对二维点 $(j,j^2)$，$j=0,1,2,3$，取 $\beta=(1,-3,3,-1)$。直接相加有 $\sum\beta_j=\sum j\beta_j=\sum j^2\beta_j=0$。正分量在 $0,2$ 号，故 $t=\min(1/4,1/12)=1/12$。新权重为 $(1/6,1/2,0,1/3)$，确实只用三点且和为一。新一阶矩 $1/2+3(1/3)=3/2$，二阶矩 $1/2+9(1/3)=7/2$；原一阶、二阶矩分别为 $(0+1+2+3)/4$ 和 $(0+1+4+9)/4$，吻合。这一步必须在达到第一个零权时停止；再往同一方向走会给 $j=2$ 负权。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**习题 25.1 解。** 对 $\lambda\ge0$ 写 $r=(1+\lambda)^{-1}$，则 $(\alpha+\lambda)^{-1}=g_\alpha(r)$，其中
$$
 g_\alpha(r)=\frac{r}{1+(\alpha-1)r},\qquad g_\alpha(0)=0 .
$$
对每个 $\alpha>0$，分母在 $[0,1]$ 上有正下界，故引理 25.1 可用于 $g_\alpha$，得逐参数的强收敛。若 $\alpha,\beta\ge a>0$，则 $|(\alpha+\lambda)^{-1}-(\beta+\lambda)^{-1}|\le a^{-2}|\alpha-\beta|$，和 $\lambda$ 无关。因而在任何正紧区间可以先核对有限参数网格上的强收敛，再用这条统一界控制其余点，得到对固定向量的参数一致性。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**习题 25.2 解。** $P_n$ 在第 $n$ 个轴上本征值为一，其他方向为零。记 $u_n$ 为 $u$ 的第 $n$ 个坐标，则
$$
 (T_n(t)-T(t))u=-(1-e^{-t})u_n e_n .
$$
在 $0\le t\le T_*$ 上，固定初值的最大范数是 $(1-e^{-T_*})|u_n|\to0$。若还取所有单位初值的上确界，则取 $u=e_n$ 即得 $1-e^{-T_*}$，在 $T_*>0$ 时不趋于零。失败的是允许初值跟着 $n$ 改变的算子范数收敛。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**习题 25.3 解。** 给定一处时间读数 $r=e^{-t_0\lambda}$，则
$$
 (1+\lambda)^{-1}=g(r),\qquad g(r)=\frac{1}{1-t_0^{-1}\log r}\quad(0<r\le1).
$$
将 $g(0)$ 定为零后，它在 $[0,1]$ 上连续。热算子是正压缩，把引理 25.1 用于 $e^{-t_0A_n}$ 这列算子，得到 $g(e^{-t_0A_n})\to g(e^{-t_0A})$ 强收敛。谱演算把左右两侧识别为 $R_n$ 和 $R$，再用定理 25.2 就得到包括零时刻在内的热半群收敛。中间过程没有对接近零的热特征值取一个无界逆算子。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**习题 25.4 解。** 写 $P_n=\mathbf1_{[\eta,1]}(R_n)$，$P=\mathbf1_{[\eta,1]}(R)$。取连续函数 $g_\varepsilon$，在 $\eta-\varepsilon$ 以下为零，$\eta+\varepsilon$ 以上为一，中间线性连接。再取连续 $0\le h_\varepsilon\le1$，在 $[\eta-\varepsilon,\eta+\varepsilon]$ 上等于一，支撑在 $[\eta-2\varepsilon,\eta+2\varepsilon]$。于是
$$
 \|(P_n-g_\varepsilon(R_n))u\|^2\le
 \langle h_\varepsilon(R_n)u,u\rangle.
$$
固定 $\varepsilon$，由连续谱演算的强收敛，右端趋于极限谱测度下的 $\int h_\varepsilon\,d\mu_u$。$R$ 在 $\eta$ 处无本征向量，故 $\mu_u(\{\eta\})=0$，这个积分随 $\varepsilon\downarrow0$ 而趋零。对 $R$ 有同样的 $g_\varepsilon$ 逼近，三角不等式给出 $P_nu\to Pu$。反例取 $R_n=(1-\frac1{n+1})\eta I$、$R=\eta I$，则 $P_n=0$、$P=I$；它们确实可以写成相应非负标量算子的预解算子。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**习题 25.5 解。** $(I+A_n)^{-1}=(n+1)^{-1}I\to0$，甚至按算子范数收敛。零算子不是非零 $\mathcal H$ 上任何非负自伴算子的一处预解算子，因为这样的预解算子必须单射且值域稠密。对 $t>0$，$e^{-nt}I\to0$，而在 $t=0$ 每项仍是 $I$。对非零 $u$，极限在正时刻恒为零，不能在零时刻接成始于 $u$ 的强连续轨道，所以没有定理 25.2 所需的极限生成元。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**习题 26.1 解。** 由定理的证明，$J_n(u_n)\to J_\infty(u_\infty)$，又 $u_n\to u_\infty$ 强成立，所以
$$
 a_n[u_n]=J_n(u_n)-\|u_n-f\|^2
 \longrightarrow J_\infty(u_\infty)-\|u_\infty-f\|^2=a_\infty[u_\infty].
$$
(26.2) 的右端是两个非负项之和且趋零，因而 $a_n[u_n-u_\infty]\to0$。但 $u_n$ 不一定在 $D_\infty$；例如例 26.3 若 $f_k=1/k$，则 $f\in\ell^2$ 而每个固定 $n$ 的解在 $k>n$ 时等于 $1/((n+1)k)$，其 $\sum_k k|u_{n,k}|^2$ 发散。因此不能用 $a_\infty[u_n]$ 代替这里的 $a_n[u_n]$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**习题 26.2 解。** 在 $k\le n$ 上两算子相同。在 $k>n$ 上，预解乘子之差为 $(1+n)^{-1}-(1+k)^{-1}$，随 $k$ 增加到上确界 $(1+n)^{-1}$；所以这正是差的算子范数。同理，在固定 $t>0$，热乘子差的上确界为 $e^{-nt}$，也就是热算子之差的算子范数。若 $T>0$，对 $0<t\le T$ 取上确界却得到 $1$，与 $n$ 无关；$t=0$ 时差为零并不修复这个结论。这与定理对每个固定初值都能统一到零时刻不矛盾。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**习题 26.3 解。** 两阶逆矩阵直接给出
$$
 (I+A_n)^{-1}=\frac1{3n+8}
 \begin{pmatrix}n+3&-1\\-1&3\end{pmatrix}
 \longrightarrow \begin{pmatrix}1/3&0\\0&0\end{pmatrix}.
$$
它与极限的差为 $(3n+8)^{-1}\begin{pmatrix}1/3&-1\\-1&3\end{pmatrix}$，是迹为 $10/[3(3n+8)]$ 的非负秩一矩阵，因此范数误差恰为这个量，属于 $O(n^{-1})$。形式是 $2x^2+2xy+(2+n)y^2$，有限极限要求 $y=0$。在保留下来的水平轴上极限算子乘以 $2$，压回原空间后得到 $(x,y)\mapsto(x/3,0)$。这个压回来的算子有非零核，不能是整个二维空间上一只非负自伴算子的真正预解算子。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**习题 26.4 解。** 将 $u_n$ 放入预解方程测试并取实部，记 $r_n=\|u_n\|_{L^2(1/2,1)}$，得到
$$
 \|u_n\|_{L^2}^2+\|u_n'\|_{L^2}^2+n r_n^2
 =\operatorname{Re}\langle f,u_n\rangle
 \le\|f\|_{L^2}r_n .
$$
原因是输入只在右半区有支撑。若 $r_n=0$，原式也使 $u_n=0$；否则除以 $r_n$ 得 $r_n\le\|f\|_{L^2}/n$。代回同式，舍掉非负的梯度项及惩罚项，得到 $\|u_n\|_{L^2}^2\le\|f\|_{L^2}^2/n$。极限在这里必为零，因为源在被强罚的一侧。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**习题 26.5 解。** 令 $P_{\le n}$ 为到前 $n$ 个坐标的正交投影。$A_n=P_{\le n}$、$a_\infty[u]=\|u\|^2$ 在整个 $\ell^2$ 上有限，所以 $A_\infty=I$。预解算子 $I-P_{\le n}/2$ 强趋 $I/2$，其差为 $(I-P_{\le n})/2$，算子范数始终为 $1/2$。热算子 $I+(e^{-t}-1)P_{\le n}$ 与极限 $e^{-t}I$ 的差为 $(1-e^{-t})(I-P_{\le n})$，固定正时刻的范数为 $1-e^{-t}$。所以形式单调是强收敛的来源，却不把收敛提升到算子范数。

</div>

## 第二十七章

[返回章末习题](27_compact_convex_barycenters_and_extreme_probability_measures.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 区间的连续仿射函数只由一次函数和常数生成，因此重心正是一次矩：
$$
b(\mu)=\int_0^1 x\,(2x)\,dx=\tfrac23,\qquad
\int x^2\,d\mu=\int_0^1 2x^3\,dx=\tfrac12.
$$
于是 Jensen 差为 $1/2-(2/3)^2=1/18$。概率不是点质量，因此得到严格正差，与严格凸的 Jensen 不等式一致。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 对有限支撑概率直接逐坐标加权。第一份所给两点相对角，重心为 $(1/2,1/2)$。第二份重心为 $\frac14(0,1)+\frac34(1,0)=(3/4,1/4)$。由重心映射的仿射性，混合概率的重心是
$$
\tfrac23(1/2,1/2)+\tfrac13(3/4,1/4)=(7/12,5/12).
$$
亦可将混合概率按四个顶点依次读出质量后逐个加权；两种算法相同是因为一次坐标积分本身是线性的。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 重心为 $x=(1/2,1/4)$，其平方读数 $g(x)=1/4+1/16=5/16$。三点上的 $g$ 值分别是 $0,1,1$，故 $\int g\,d\mu=3/4$，差为 $7/16$。若要重心仍为 $x$ 且取得 Jensen 等号，因为 $g$ 在这个三角形上严格凸，必须改用点质量 $\delta_{(1/2,1/4)}$；它的均值确是 $x$，又因为只取这一个点，凸函数读数不会增加。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 取弱连续仿射函数 $u(y)=\langle x,y\rangle$。由 $\|x\|=1$ 与 $\|y\|\le1$，$u(y)\le1$；若 $u(y)=1$，则
$$
\|y-x\|^2=\|y\|^2+1-2u(y)\le0,
$$
所以等号集只有 $x$。具有重心 $x$ 的概率满足 $\int u\,d\mu=u(x)=1$，故非负函数 $1-u$ 的积分为零，得到 $u(y)=1$ 几乎处处。于是概率全集中在 $\{x\}$，即 $\delta_x$。这里使用的单项测试直接暴露出了该极点。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 命题 27.4 给唯一的极点表示为 $\delta_*\sigma$，也就是先从 $S$ 取 Lebesgue 样本 $s$，再将其送为 $\delta_s$。因为 $\delta:S\to K$ 单射，任意单点 $\{\delta_s\}$ 的质量是 $\sigma(\{s\})=0$。测试 $\eta\mapsto\int t^2\,d\eta(t)$ 在 $\eta=\delta_s$ 时读到 $s^2$，故该测试的平均为 $\int_0^1 s^2\,ds=1/3$。集中在极点并不要求概率在单个极点上有原子。

</div>

## 第二十八章

[返回章末习题](28_metrizable_choquet_representation_and_nonclosed_extreme_points.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 设顶点 $(1,1)$ 质量为 $t$。由第一、第二坐标的重心方程，$(1,0)$ 与 $(0,1)$ 各自质量必须是 $p-t$ 与 $q-t$，剩下 $(0,0)$ 的质量则为 $1-p-q+t$。四份非负等价于
$$
\max(0,p+q-1)\le t\le\min(p,q).
$$
每个允许的 $t$ 都直接满足总质量和两条重心方程，所以没有别的限制。中心 $p=q=1/2$ 的允许区间为 $[0,1/2]$，有无穷多份表示；两个端点相当于分别使用两条对角线的端点。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 基本权重是给 $e_1$ 以 $1/2$、给 $-e_2$ 以 $1/4$，总质量 $3/4$，向量平均已是 $x$。余下的 $1/4$ 可分别给 $e_3,-e_3$ 各 $1/8$，得到第一份；也可给 $e_4,-e_4$ 各 $1/8$，得到第二份。这两份总和都是 $1/2+1/4+1/8+1/8=1$，新增两端权重相等，其向量平均互抵，所以仍是 $x$。但第一份给 $e_3$ 正质量，第二份不给，因而确实不同。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 每个坐标在弱拓扑中连续，单位球上 $|y_j|\le1$，故以 $\sum_j2^{-j}$ 控制的级数一致收敛，$\Phi$ 弱连续。逐坐标展开平方有
$$
\frac{\Phi(y)+\Phi(z)}2-\Phi\left(\frac{y+z}2\right)
=\frac14\sum_{j\ge1}2^{-j}(y_j-z_j)^2.
$$
当 $y\ne z$ 时至少一项严格为正。类似地，任意 $0<t<1$ 的凸组合的差为 $t(1-t)$ 乘同一个正平方和，故严格凸。另一方面 $e_j$ 对任一 $\ell^2$ 泛函的读数趋零，即 $e_j$ 弱趋零，但 $\|e_j\|_2^2=1$ 不趋 $\|0\|_2^2=0$。因此不能把范数平方当成弱连续函数，来保证概率上的积分读数回到定理 28.2 所用的弱星连续最大化论证。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 所有 $e_j$ 是极点，而对任意 $a\in c_0$，$\langle e_j,a\rangle=a_j\to0$，故 $e_j$ 弱星趋于非极点零。反过来 $(1-1/n)e_1$（$n\ge2$）的范数小于一，所以是非极点；它范数趋于 $e_1$，也弱星趋于极点 $e_1$，故非极点集也不闭。对给定的 $\mu$，零的每个弱星邻域都含某个 $e_j$，从而有正 $\mu$ 质量，所以零属于闭支撑；但 $\mu(\{0\})=0$，其原因是所有原子都在 $e_j$，没有一个等于零。这展示了闭支撑的定义并不要求支撑上的每个点有正单点质量。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 在正方形上 $a^2+b^2\le a+b$，且等号恰在四个角点。对重心为 $(1/2,1/2)$ 的任意概率，有 $\int(a+b)=1$，故 $\int\Phi\le1$。中心可以由对角两点各一半得到，而它们都取等号，故最大值是一。若某份概率取得它，非负函数 $a+b-\Phi(a,b)$ 的积分为零，因此概率全在四角；反过来任一四角概率只要重心正确，就取到一。由练习 28.1，它们的权重在 $(0,0),(1,0),(0,1),(1,1)$ 顺序下为 $(t,1/2-t,1/2-t,t)$，其中 $0\le t\le1/2$。$\Phi$ 对点是严格凸的，但 $\mu\mapsto\int\Phi\,d\mu$ 对概率是线性的；这两个层面的性质不能混为一谈。

</div>
