# 第五十章　Hermite–Fejér 的振荡偏差与饱和

若一个正插值算子连直线也不能再现，首项误差就不可能只由二阶导数决定。对光滑函数，更实用的目标是把一次误差和二次余项拆开，并保留节点引起的振荡。这样可以解释：为什么同一函数在一串次数上误差接近零，在另一串次数上却有稳定的 $1/n$ 级偏差；也能说明除了常数，谁能在整个区间上比这个速度一直更快。

## 50.1 一次函数的误差是精确的

沿用 [上一章](49_hermite_fejer_interpolation_at_chebyshev_nodes.md) 的记号。令 $q(x)=(x-H_n(t)(x))/T_n(x)$，其中 $t$ 表示作为输入的一次函数。因分子在各节点都为零，$q$ 是次数不超过 $n-1$ 的多项式。在 $x_j$，对 $T_n q$ 求导，可得 $q(x_j)=1/T_n'(x_j)$。而

$$
T_{n-1}(x_j)
=\cos((n-1)\theta_j)
=\sin(n\theta_j)\sin\theta_j,\qquad
T_n'(x_j)=\frac{n\sin(n\theta_j)}{\sin\theta_j}.
$$

因为 $\sin^2(n\theta_j)=1$，得到 $q(x_j)=T_{n-1}(x_j)/n$。两边次数至多 $n-1$，同有 $n$ 个节点值，于是

$$
H_n(t)(x)-x=-\frac1n T_n(x)T_{n-1}(x).
$$

这个精确的非零一阶矩告诉我们，不能只套用依赖方差的 Taylor 误差公式。

## 50.2 把光滑误差分成两个部分

设 $f\in C^2[-1,1]$。定义连续余项函数

$$
R_f(x,t)=
\begin{cases}
\bigl(f(t)-f(x)-f'(x)(t-x)\bigr)/(t-x)^2,&t\ne x,\\
f''(x)/2,&t=x.
\end{cases}
$$

确切地说，$R_f(x,t)=\int_0^1(1-s)f''(x+s(t-x))\,ds$。将此 Taylor 展开代入插值和，用一次矩与 $h_j(x)(x_j-x)^2=(1-x x_j)T_n(x)^2/n^2$，得到恒等式

$$
n(H_nf(x)-f(x))
=-f'(x) T_n(x)T_{n-1}(x)
+T_n(x)^2\,\frac1n\sum_{j=1}^n(1-x x_j)R_f(x,x_j).
$$

余项和不带快速振荡的权重，正好是角度网格上的中点 Riemann 和。令

$$
A_f(x)=\frac1\pi\int_0^\pi(1-x\cos\theta)R_f(x,\cos\theta)\,d\theta.
$$

被积函数在 $(x,\theta)$ 的紧矩形上一致连续，故中点和对所有 $x$ 一致趋于 $A_f$。结合 $|T_n|\le1$，得到

$$
n(H_nf-f)=-f'T_nT_{n-1}+A_f T_n^2+o(1)
$$

在 $[-1,1]$ 上一致成立。$o(1)$ 是余项，右侧两个显式主项一般没有点态极限。例如 $f(t)=t^2$、$x=0$ 时，左侧在偶数 $n$ 为一，在奇数 $n$ 为零。

## 50.3 振荡主项可以平均，但不能直接抹去

把 $x=\cos\theta$ 代入，并记 $c=\cos(n\theta)$、$s=\sin(n\theta)$，显式主项变为

$$
\bigl(A_f(x)-x f'(x)\bigr)c^2
-f'(x)\sin\theta\,cs.
$$

后一项在两个相反的相位上异号；前一项非负因子 $c^2$ 的平均为 $1/2$。具体地，对任意连续测试函数 $w$，

$$
\lim_{n\to\infty}\int_{-1}^1 w(x)n(H_nf(x)-f(x))\,dx
=\frac12\int_{-1}^1 w(x)\bigl(A_f(x)-x f'(x)\bigr)\,dx.
$$

证明是用 $\cos^2(n\theta)=(1+\cos(2n\theta))/2$、$cs=\sin(2n\theta)/2$，换元后以 $\sin\theta$ 计入 $dx$。系数在 $[0,\pi]$ 上连续，故其高频平均趋于零；例如可先用阶梯函数一致逼近，再直接积分每段指数。这个结论是积分意义下的平均，不把偶奇振荡改写成逐点收敛。

## 50.4 为什么光滑非恒定函数不能全局更快

假设 $f\in C^2[-1,1]$ 且 $\|H_nf-f\|_\infty=o(1/n)$。固定 $\theta_0\in(0,\pi)$，分别选择 $\theta_n^+,\theta_n^-\to\theta_0$，使

$$
n\theta_n^+\equiv \pi/4\pmod\pi,\qquad
n\theta_n^-\equiv-\pi/4\pmod\pi.
$$

每一支都可以取最接近 $\theta_0$ 的格点，误差不超过 $\pi/(2n)$。在这两个序列上，$c^2=1/2$、$cs=\pm1/2$。由主项的统一误差界和系数连续性，令 $n\to\infty$ 时两套结果都必须为零。相减给出 $f'(\cos\theta_0)\sin\theta_0=0$，所以每个内点的导数都为零，$f$ 是常数。反过来常数被精确再现。

这就是这里的饱和结论：对 $C^2$ 数据，$O(1/n)$ 由主项公式保证；如果要求整个区间的误差是 $o(1/n)$，只剩常数。它不排除一些特殊点或某个子序列上的误差更小。

## 50.5 习题

<div data-mb-exercise="ch50-ex01">

对 $f(t)=t^2$，写出 $H_n f(x)$ 的精确式子，检查 $x=0$ 处的奇偶差异。

</div>

<div data-mb-exercise="ch50-ex02">

对 $f(t)=t^3$，求 $R_f(x,t)$ 与 $A_f(x)$。当 $n\ge2$ 时，用 Chebyshev 节点的前两个矩证明这个余项中点平均已经恰等于 $A_f(x)$，并求两端点的精确误差。

</div>

<div data-mb-exercise="ch50-ex03">

在 50.3 取 $w\equiv1$，分别算 $f(t)=t$、$f(t)=t^2$ 的误差积分乘 $n$ 的极限。说明哪一个零极限来自对称性。

</div>

<div data-mb-exercise="ch50-ex04">

对 $f(t)=t$，固定 $x=1/2$。按照 $n$ 模 $3$ 的取值，写出 $n(H_nf(x)-f(x))$。这个例子在非端点也有几种极限值？

</div>

<div data-mb-exercise="ch50-ex05">

若进一步假设 $f\in C^3[-1,1]$，证明 50.2 右侧的 $o(1)$ 可替换为 $O_f(1/n)$。只需利用 $f''$、$f'''$ 的一致界和角度中点求积的 Lipschitz 估计。

</div>

[本章习题解答](SOLUTIONS.md#第五十章)
