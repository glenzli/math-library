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
