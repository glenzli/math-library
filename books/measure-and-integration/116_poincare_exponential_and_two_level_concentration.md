# 第一百一十六章　Poincaré 不等式蕴含的两级集中不等式

本章将 Poincaré 不等式应用于指数函数，通过递推控制 Laplace 变换，导出小偏差的高斯型估计和大偏差的指数型估计。对于独立积测度，进一步由各坐标的 Lipschitz 常数得到两种偏差尺度的估计。双边指数分布说明 Poincaré 不等式一般不蕴含次高斯运输集中。

## 116.1 Laplace 变换的二分递推

设 $\mu$ 在 $\mathbb R^d$ 上满足第115章的 Poincaré 不等式，常数为 $C>0$。令 $g$ 为有界实值光滑函数，一、二阶导数有界，$\|\nabla g\|_\infty\le L$，并令
$$
Z=g-\mu g,\qquad M(t)=\mu e^{tZ},\qquad a(t)=C L^2t^2/4.
$$
对 $e^{tZ/2}$ 应用 Poincaré 不等式，由链式法则得
$$
M(t)-M(t/2)^2
\le\frac{Ct^2}{4}\mu(e^{tZ}|\nabla g|^2)
\le a(t) M(t).
$$
故 $a(t)<1$ 时
$$
\log M(t)\le2\log M(t/2)-\log(1-a(t)).
$$
不等式对正负 $t$ 均成立，因为只出现平方。按参数减半迭代 $m$ 次：
$$
\log M(t)\le 2^m\log M(t/2^m)
+\sum_{j=0}^{m-1}2^j\left[-\log\left(1-\frac{a(t)}{4^j}\right)\right].
$$
由于 $Z$ 有界且中心化，当 $u\to0$ 时，由 $\mu Z=0$ 及有界性，$M(u)=1+O(u^2)$，故 $\log M(u)=O(u^2)$，故第一项趋零。又对 $0\le z\le a<1$，有 $-\log(1-z)=\int_0^z(1-s)^{-1}ds\le z/(1-a)$。记 $a=a(t)$，令迭代次数趋无穷，故所得级数不超过
$$
\frac{a(t)}{1-a(t)}\sum_{j\ge0}2^{-j}
=\frac{2a(t)}{1-a(t)}.
$$
特别地，当 $L>0, |t|\le1/(\sqrt C L)$，得到以下统一估计
$$
\boxed{\log M(t)\le C L^2t^2.}
$$
与对数 Sobolev 不等式导出的全参数次高斯指数矩估计不同，此处的估计只在有限参数区间成立。当偏差较大时，无约束的最优 Chernoff 参数可能超出该区间，因此须使用区间端点。

若 $\mu$ 具有有限一阶矩，则可推广至任意实值 $L$-Lipschitz 函数（允许无界）。先将 $g$ 截断至 $[-R,R]$，再与紧支撑光滑概率核卷积；卷积后仍有 Lipschitz 常数至多 $L$，二阶导数有界，而且在卷积半径趋零时一致收敛到截断函数。指数界先推广至截断函数。随后令 $R\to\infty$，因 $g$ 绝对可积，截断函数均值趋于 $\mu g$，对 $e^{t(g_R-\mu g_R)}$ 应用 Fatou 引理即得到原函数的指数界。这也证明所涉及有限参数范围内的指数函数可积。

## 116.2 Chernoff 方法与两级尾概率估计

令 $v=CL^2>0$。由指数 Markov 不等式，对 $r\ge0$ 和 $0\le t\le1/\sqrt v$，
$$
\mu(Z\ge r)\le\exp(-tr+vt^2).
$$
若 $0<r\le2\sqrt v$，取 $t=r/(2v)$，指数为 $-r^2/(4v)$。若 $r>2\sqrt v$，取受约束区间的端点 $t=1/\sqrt v$，则 $-tr+vt^2=1-r/\sqrt v\le-r/(2\sqrt v)$。对负偏差同理（测试 $-g$）。因此
$$
\boxed{\mu\{|g-\mu g|\ge r\}\le2\exp\left[-\min\left\{\frac{r^2}{4CL^2},\frac{r}{2\sqrt C L}\right\}\right].}
$$
$r=0$ 时不等式仍成立；$L=0$ 时 $g$ 是常函数，直接讨论即可。若 $\mu$ 为各因子均具有有限一阶矩且具有相同 Poincaré 常数的有限积测度，第115章张量化保持相同常数。因此对积空间的欧氏度量下的 1-Lipschitz 函数，上述两级尾界不依赖因子数。

由方差估计及 Chebyshev 不等式可得 $CL^2/r^2$；式中的指数界则给出更快的尾部衰减。不过，$r^2$ 项仅适用于小偏差；大偏差的 $r$ 项在张量化后仍为一次指数。下一节利用各坐标的 Lipschitz 常数给出大偏差的进一步估计。

![二次和一次 Chernoff 衰减指数的交接](assets/figures/ch116-two-level-chernoff.svg)

图116.1　横轴为归一化偏差 s=r/√v。蓝线是有限参数区间中优化所得的精确指数（s≤2 时 s²/4，s≥2 时 s−1），橙线是正文双侧尾界采用的较简便指数 min(s²/4,s/2)。此图只比较上界的指数，并不表示真实尾概率。

## 116.3 坐标 Lipschitz 常数与条件指数矩估计

设独立随机向量 $X_i\sim\mu_i$，$i=1,\ldots,n$。因子具有 Poincaré 常数 $C_i>0$ 及有限一阶矩。令 $F$ 为实函数，各坐标 Lipschitz 常数独立于其他坐标的取值，分别为 $L_i$，即
$$
|F(x_1,\ldots,x_i,\ldots,x_n)-F(x_1,\ldots,x_i',\ldots,x_n)|
\le L_i|x_i-x_i'|.
$$
这些条件保证 $F$ 联合连续并可积（相对于坐标原点 $|F(x)-F(0)|\le\sum_i L_i|x_i|$）。记
$$
V=\sum_i C_iL_i^2,\qquad A=\max_i\sqrt{C_i}L_i.
$$
假设 $A>0$。固定任意前序坐标 $x_1,\ldots,x_{i-1}$，对其余坐标积分：
$$
G_i(x_1,\ldots,x_i)=\int F(x_1,\ldots,x_i,y_{i+1},\ldots,y_n)\prod_{j>i}d\mu_j(y_j).
$$
由于对后续坐标积分不增大 Lipschitz 常数，$G_i$ 关于第 $i$ 个坐标分量仍为 $L_i$-Lipschitz。由独立性可得 $G_{i-1}=\int G_i\,d\mu_i$。定义鞅差 $D_i=G_i(X_1,\ldots,X_i)-G_{i-1}(X_1,\ldots,X_{i-1})$，故 $F-\mathbb EF=\sum_{i=1}^nD_i$。对每组固定的前序坐标应用第116.1节，因此
$$
\mathbb E\left(e^{tD_i}\mid X_1,\ldots,X_{i-1}\right)\le e^{C_i L_i^2t^2}\qquad(|t|\le1/A).
$$
若 $L_i=0$，该鞅差为零，同样成立。由最后一个坐标开始逐次取条件期望，非负积分的交换由 Tonelli 定理保证，得到
$$
\mathbb E e^{t(F-\mathbb EF)}\le e^{Vt^2}\qquad (|t|\le1/A).
$$
对于 $r\ge0$，由于 $A>0$ 蕴含 $V>0$，对正偏差取 $t=\min\{r/(2V),1/A\}$；当 $r>2V/A$ 时指数 $\le-r/(2A)$，负偏差同理。故
$$
\boxed{\mathbb P(|F-\mathbb EF|\ge r)\le2\exp\left[-\min\left\{\frac{r^2}{4V},\frac{r}{2A}\right\}\right].}
$$
例如若所有因子常数同为 $C$、$F=n^{-1/2}\sum_i g_i(X_i)$ 且每个 $g_i$ 都是 1-Lipschitz，那么 $V=C$、$A=\sqrt{C/n}$，高斯型估计适用的区间扩大至 $r\le2\sqrt{Cn}$，大偏差指数的衰减率相应提高。对于一般非分离函数，全局欧氏 Lipschitz 常数给出的估计可能优于各坐标常数合成所得的估计；本节与第116.2节可分别适用，取两者较强的结果。若所有 $L_i=0$，则 $F$ 常数。

## 116.4 双边指数分布的最优 Poincaré 常数与运输熵反例

令 $\mu(dx)=\tfrac12 e^{-|x|}dx$。对有界光滑 $g$ 及有界导数，并要求一、二阶导数有界（从而属于第115章的测试类），令 $h(x)=g(x)-g(0)$。在正半轴分部积分，$h(0)=0$、$h$ 有界，故
$$
\int_0^\infty h(x)^2e^{-x}dx
=2\int_0^\infty h(x)h'(x)e^{-x}dx
\le2\left(\int_0^\infty h^2e^{-x}\right)^{1/2}
\left(\int_0^\infty (h')^2e^{-x}\right)^{1/2}.
$$
由此得到正半轴上常数 $4$ 的梯度能量估计。负半轴令 $x=-y$ 重复上述计算。相加再除以二，并使用方差是以常数为中心的二次偏差积分的最小值，
$$
\operatorname{Var}_\mu g\le\int (g-g(0))^2d\mu\le4\int|g'|^2d\mu.
$$
为证明 $4$ 为最优常数，定义有界奇函数
$$
g_R(x)=\operatorname{sgn}(x)(e^{\min\{|x|,R\}/2}-1),\quad R>0
$$
（在零点取零）。它对每个固定 $R$ 都是 Lipschitz，分段光滑；固定 $R$ 后与紧支撑光滑概率核卷积，所得函数及一、二阶导数均有界；卷积半径趋零时函数一致收敛，导数几乎处处收敛且统一有界，由于 $\mu$ 绝对连续，可以应用支配收敛定理。故它也可作为 Poincaré 不等式的测试函数。奇性使均值为零，直接积分得
$$
\operatorname{Var}_\mu g_R=R-2+2e^{-R/2},\qquad
\int|g_R'|^2d\mu=R/4.
$$
两者比值趋于 $4$，因此常数最优。然而坐标函数 $x$ 是 1-Lipschitz，均值零，且
$$
\mu(|x|\ge r)=e^{-r},\qquad
\mu e^{tx}=
\begin{cases}
(1-t^2)^{-1},& |t|<1,\\
+\infty,& |t|\ge1 .
\end{cases}
$$
所以不可能有任何有限的统一次高斯常数。若存在有限正的 $C'$ 使 $T_1(C')$ 成立，对有界 Lipschitz 截断函数的中心化指数矩不等式可通过有界指数倾斜测度及耦合的 Lipschitz 上界直接推出；再由 Fatou 引理推广至 $x$，从而要求所有实参数的指数矩有限，产生矛盾。因此 $\mu$ 不满足任何有限常数的 $T_1$，更不满足 $T_2$。因此一般不能将 Poincaré 不等式导出的指数型大偏差估计改为高斯型估计。

## 116.5 习题

<div data-mb-exercise="ch116-ex01">

对 $e^{tZ/2}$ 应用 Poincaré 不等式，推导参数二分的递推，估计所得级数并推广至有限一阶矩下的无界 Lipschitz 函数。

</div>
<div data-mb-exercise="ch116-ex02">

在有限区间内选择最优 Chernoff 参数得到两级尾界，并给出各因子具有有限一阶矩及相同 Poincaré 常数的欧氏积空间维数无关的版本。

</div>
<div data-mb-exercise="ch116-ex03">

证明按独立坐标逐次条件化所得鞅差的条件 Laplace 变换估计，推出 $\min\{r^2/(4V),r/(2A)\}$ 的两级尾界。

</div>
<div data-mb-exercise="ch116-ex04">

证明双边指数测度的 Poincaré 常数至多四，并计算 $g_R$ 的方差和能量，证明常数的最优性。

</div>
<div data-mb-exercise="ch116-ex05">

计算双边指数测度的尾概率和指数矩，证明不满足任何有限常数的一次或平方运输熵。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十六章)
