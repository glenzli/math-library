# 第一百一十六章 Poincaré 谱隙的指数集中与乘积两级尾界

Poincaré 控制方差，但方差并非集中理论的终点。将谱隙不等式用于指数函数，可以递归地控制 Laplace 变换，得到对小偏差近似高斯、对大偏差指数衰减的非线性尾界。对独立坐标进一步利用各坐标的敏感度，可以把两种尺度分离。本章还用双边指数分布明确证实谱隙并不蕴涵次高斯运输集中。

## 116.1 指数函数的一步递推

设 $\mu$ 在 $\mathbb R^d$ 上满足第115章的 Poincaré 不等式，常数为 $C>0$。令 $g$ 为有界光滑实函数，导数至二阶有界，$\|\nabla g\|_\infty\le L$，并令
$$
Z=g-\mu g,\qquad M(t)=\mu e^{tZ},\qquad a(t)=C L^2t^2/4.
$$
对 $e^{tZ/2}$ 使用 Poincaré，链式法则给
$$
M(t)-M(t/2)^2
\le\frac{Ct^2}{4}\mu(e^{tZ}|\nabla g|^2)
\le a(t) M(t).
$$
故 $a(t)<1$ 时
$$
\log M(t)\le2\log M(t/2)-\log(1-a(t)).
$$
不等式对正负 $t$ 均成立，因为只出现平方。沿二进尺度迭代 $m$ 次：
$$
\log M(t)\le 2^m\log M(t/2^m)
+\sum_{j=0}^{m-1}2^j\left[-\log\left(1-\frac{a(t)}{4^j}\right)\right].
$$
由于 $Z$ 有界且中心化，小参数 $v$ 附近有 $\log M(v)=O(v^2)$，故第一项趋零。又对 $0\le z\le a<1$，有 $-\log(1-z)=\int_0^z(1-s)^{-1}ds\le z/(1-a)$。整个级数于是至多
$$
\frac{a(t)}{1-a(t)}\sum_{j\ge0}2^{-j}
=\frac{2a(t)}{1-a(t)}.
$$
特别当 $L>0, |t|\le1/(\sqrt C L)$，得到简单一致的界
$$
\boxed{\log M(t)\le C L^2t^2.}
$$
这与对数 Sobolev 推导出的全参数次高斯界不同：这里只能得到一个有限的参数区间。大偏差时所需的最优 Markov 参数超过这个区间，正是指数尾出现的原因。

若 $\mu$ 具有有限一阶矩，则可推广至任意实 $L$-Lipschitz 函数（允许无界）。先将 $g$ 截为 $[-R,R]$，再与紧支撑光滑概率核卷积；光滑后仍有 Lipschitz 常数至多 $L$，二阶导数有界，而且在卷积半径趋零时一致收敛到截断函数。指数界可先传给截断函数。再随 $R\to\infty$，因 $g$ 绝对可积，截断函数均值趋于 $\mu g$，对 $e^{t(g_R-\mu g_R)}$ 用 Fatou 即得到原函数的指数界。这也证明所涉及有限参数范围内的指数确实可积。

## 116.2 从有限参数区间得到两级尾界

令 $v=CL^2>0$。由 Markov，对 $r\ge0$ 和 $0\le t\le1/\sqrt v$，
$$
\mu(Z\ge r)\le\exp(-tr+vt^2).
$$
若 $0<r\le2\sqrt v$，取 $t=r/(2v)$，指数为 $-r^2/(4v)$。若 $r>2\sqrt v$，取 $t=1/\sqrt v$，则 $-tr+vt^2=1-r/\sqrt v\le-r/(2\sqrt v)$。对负偏差同理（测试 $-g$）。因此
$$
\boxed{\mu\{|g-\mu g|\ge r\}\le2\exp\left[-\min\left\{\frac{r^2}{4CL^2},\frac{r}{2\sqrt C L}\right\}\right].}
$$
$r=0$ 不等式也自然成立；$L=0$ 时 $g$ 是常函数，无须使用分母。若 $\mu$ 为具有相同 Poincaré 常数的独立积测度，第115章张量化保持相同常数。因此对积空间的 Euclidean 1-Lipschitz 函数，上述两级尾界不依赖因子数。

仅由方差配合 Chebyshev 可得 $CL^2/r^2$；指数递推给出了远更丰富的尾部信息。但 $r^2$ 项只负责小尺度；大尺度的 $r$ 项不会因张量化自动变为平方。下一节利用坐标敏感度改善某些乘积函数的大偏差尺度。

## 116.3 各坐标敏感度与条件指数合成

设独立随机向量 $X_i\sim\mu_i$，$i=1,\ldots,n$。因子具有 Poincaré 常数 $C_i>0$ 及有限一阶矩。令 $F$ 为实函数，各坐标 Lipschitz 常数独立于其他坐标的取值，分别为 $L_i$，即
$$
|F(x_1,\ldots,x_i,\ldots,x_n)-F(x_1,\ldots,x_i',\ldots,x_n)|
\le L_i|x_i-x_i'|.
$$
这些界使 $F$ 联合连续并可积（相对于固定原点 $|F(x)-F(0)|\le\sum_i L_i|x_i|$）。记
$$
V=\sum_i C_iL_i^2,\qquad A=\max_i\sqrt{C_i}L_i.
$$
假设 $A>0$。对任意固定已揭示的 $x_1,\ldots,x_{i-1}$，把未来坐标积分掉：
$$
G_i(x_1,\ldots,x_i)=\int F(x_1,\ldots,x_i,y_{i+1},\ldots,y_n)\prod_{j>i}d\mu_j(y_j).
$$
因积分未来坐标不增大 Lipschitz 常数，$G_i$ 作为第 $i$ 块的函数仍为 $L_i$-Lipschitz。且按独立性有 $G_{i-1}=\int G_i\,d\mu_i$。定义鞅差 $D_i=G_i(X_1,\ldots,X_i)-G_{i-1}(X_1,\ldots,X_{i-1})$，于是 $F-\mathbb EF=\sum_{i=1}^nD_i$。第1节适用于每个固定过去，因此
$$
\mathbb E\left(e^{tD_i}\mid X_1,\ldots,X_{i-1}\right)\le e^{C_i L_i^2t^2}\qquad(|t|\le1/A).
$$
若 $L_i=0$，该差为零，同样成立。依次从最后一项向前取条件期望，非负积分可用 Tonelli，得到
$$
\mathbb E e^{t(F-\mathbb EF)}\le e^{Vt^2}\qquad (|t|\le1/A).
$$
对正偏差取 $t=\min\{r/(2V),1/A\}$；当 $r>2V/A$ 时指数 $\le-r/(2A)$，负偏差同理。故
$$
\boxed{\mathbb P(|F-\mathbb EF|\ge r)\le2\exp\left[-\min\left\{\frac{r^2}{4V},\frac{r}{2A}\right\}\right].}
$$
例如若所有因子常数同为 $C$、$F=n^{-1/2}\sum_i g_i(X_i)$ 且每个 $g_i$ 都是 1-Lipschitz，那么 $V=C$、$A=\sqrt{C/n}$，高斯型区间延伸到 $r\le2\sqrt{Cn}$，而指数尾的衰减尺度相应变快。对于一般非分离函数，我们不应总以坐标常数之和代替更好的全局 Euclidean Lipschitz 常数；本节与第2节可分别适用，取两者较强的结果。若所有 $L_i=0$，则 $F$ 常数。

## 116.4 双边指数分布的锐谱隙与非高斯尾

令 $\mu(dx)=\tfrac12 e^{-|x|}dx$。对有界光滑 $g$ 及有界导数，令 $h(x)=g(x)-g(0)$。在正半轴积分分部，$h(0)=0$、$h$ 有界，故
$$
\int_0^\infty h(x)^2e^{-x}dx
=2\int_0^\infty h(x)h'(x)e^{-x}dx
\le2\left(\int_0^\infty h^2e^{-x}\right)^{1/2}
\left(\int_0^\infty (h')^2e^{-x}\right)^{1/2}.
$$
由此得到正半轴常数 $4$ 的能量界。负半轴令 $x=-y$ 作同一计算。相加再除以二，并使用方差是所有常数中心二次偏差的最小值，
$$
\operatorname{Var}_\mu g\le\int (g-g(0))^2d\mu\le4\int|g'|^2d\mu.
$$
为证明 $4$ 是锐常数，定义有界奇函数
$$
g_R(x)=\operatorname{sgn}(x)(e^{\min\{|x|,R\}/2}-1),\quad R>0
$$
（在零点取零）。它对每个固定 $R$ 都是 Lipschitz，分段光滑；经卷积反复用光滑测试逼近，函数收敛一致，导数几乎处处收敛且有统一界，因 $\mu$ 绝对连续可支配收敛。故它也可作为谱隙的试验函数。奇性使均值为零，直接积分得
$$
\operatorname{Var}_\mu g_R=R-2+2e^{-R/2},\qquad
\int|g_R'|^2d\mu=R/4.
$$
两者比值趋于 $4$，证明锐性。然而坐标函数 $x$ 是 1-Lipschitz，均值零，且
$$
\mu(|x|\ge r)=e^{-r},\qquad
\mu e^{tx}=
\begin{cases}
(1-t^2)^{-1},& |t|<1,\\
+\infty,& |t|\ge1 .
\end{cases}
$$
所以不可能有任何有限的统一次高斯常数。若有 $T_1(C')$，对有界 Lipschitz 截断函数的中心化指数界可通过有界指数倾斜及耦合的 Lipschitz 上界直接推出；再以 Fatou 推广至 $x$，将要求所有实参数的指数矩有限，矛盾。因此 $\mu$ 不满足任何有限常数的 $T_1$，更不满足 $T_2$。此例也说明利用 Poincaré 常数推出的尾部虽可改进常数，但在一般性下不能把大偏差的指数幂由一次改为二次。

## 习题

<div data-mb-exercise="ch116-ex01">

从 $e^{tZ/2}$ 的 Poincaré 界取得参数二分的递推，严格求和并推广至有限一阶矩下的无界 Lipschitz 函数。

</div>
<div data-mb-exercise="ch116-ex02">

优化有限区间内的 Chernoff 参数得到两级尾界，并给出 Euclidean 积空间维数无关的版本。

</div>
<div data-mb-exercise="ch116-ex03">

证明独立坐标揭示鞅的每项条件 Laplace 界，推出 $\min\{r^2/(4V),r/(2A)\}$ 的两级尾界。

</div>
<div data-mb-exercise="ch116-ex04">

证明双边指数测度的 Poincaré 常数至多四，并计算 $g_R$ 的方差和能量，证明常数锐性。

</div>
<div data-mb-exercise="ch116-ex05">

计算双边指数测度的尾概率和指数矩，证明不满足任何有限常数的一次或平方运输熵。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十六章)
