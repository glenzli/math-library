# 第一百一十章 曲率对数 Sobolev 界的超收缩与 Herbst 集中

上一章将正曲率条件转化成对数 Sobolev 不等式。它不只控制概率熵，还能控制半群如何从一种积分指数转移到更大的指数，以及观测函数相对于均值的概率尾部。本章从同一个不等式精确计算变指数范数导数，并通过指数倾斜得到 Herbst 集中界。前一个结论连接不同积分指数之间的半群范数，后一个结论则把指数矩的控制变成尾概率的估计。

## 110.1 正半群的 $L^p$ 延拓

沿用第109章实 Hilbert 谱半群，$V$ 光滑且 $V''\ge\kappa>0$。由正性和 $P_t1=1$，对有界实 $f$ 有 $|P_tf|\le P_t|f|$。对 $p\ge1$，凸函数 $u\mapsto|u|^p$ 是其仿射支撑线的上包络；对每条仿射下界，由正性及保常数得到 $P_t(|f|^p)\ge aP_tf+b$。用可数稠密支撑线取共同满测集，可得
$$
|P_tf|^p\le P_t(|f|^p).
$$
保质量遂给 $\|P_tf\|_p\le\|f\|_p$。有界函数在有限 $L^p(\gamma)$ 指数中稠密，故可定义对整个 $L^p$ 的收缩延拓，与原 $L^2$ 半群在交集上相容（有界截断共同逼近）。对于下面的计算先取有界正下界的初值，正时间正则性与下界由第109章给出，再延拓。

## 110.2 变指数范数的微分

设 $p_0>1$，令 $p(t)>1$ 光滑，$u_t=P_t f$，其中初值 $0<c\le f\le C$。记
$$
Z(t)=\int u_t^{p(t)}d\gamma,\qquad
\log\|u_t\|_{p(t)}=\frac{\log Z(t)}{p(t)}.
$$
对 $t>0$ 求导，$\partial_tu_t=Lu_t$，由全空间保质量和 Neumann 分部积分，
$$
Z'(t)=p'\int u_t^p\log u_t\,d\gamma
+p\int u_t^{p-1}Lu_t\,d\gamma
=p'\int u_t^p\log u_t\,d\gamma-p(p-1)\int u_t^{p-2}(u_t')^2d\gamma .
$$
此处最后的 $u_t'$ 表示空间导数，而 $p'$ 为时间导数。代回对数范数导数，
$$
\boxed{
\frac d{dt}\log\|u_t\|_{p(t)}
=\frac{p'}{p^2 Z}\operatorname{Ent}_\gamma(u_t^p)
-\frac{p-1}{Z}\int u_t^{p-2}(u_t')^2d\gamma .
}
$$
上一章的对数 Sobolev 不等式，以 $u_t^{p/2}$ 作测试，给
$$
\operatorname{Ent}_\gamma(u_t^p)
\le\frac2\kappa\int|(u_t^{p/2})'|^2d\gamma
=\frac{p^2}{2\kappa}\int u_t^{p-2}(u_t')^2d\gamma.
$$
若 $p'\ge0$，导数上界是
$$
\frac1Z\left(\frac{p'}{2\kappa}-(p-1)\right)
\int u_t^{p-2}(u_t')^2d\gamma .
$$
因此选择 $p'(t)=2\kappa(p(t)-1)$，即 $p(t)=1+(p_0-1)e^{2\kappa t}$，便保证对数范数非递增。若取初值有界且正，$P_tf\to f$ 在 $L^2$，以及 $u_t,p(t)$ 的共同有界性给变指数积分在 $t\downarrow0$ 收敛至 $\int f^{p_0}$。于是
$$
\boxed{\|P_t f\|_{q(t)}\le\|f\|_{p_0},\qquad
q(t)=1+(p_0-1)e^{2\kappa t}.}
$$
对任意有界非负初值，先加正量，再令它趋零，由保常数和有界性取极限。对实值初值使用 $|P_tf|\le P_t|f|$；随后用有界截断逼近任意 $L^{p_0}$ 初值，所得输出在 $L^{q(t)}$ Cauchy，同时在 $L^{p_0}$ 收敛到第110.1节的延拓。因 $q(t)\ge p_0$ 且 $\gamma$ 为概率，两个极限同一，因此上式成立于所有实值 $L^{p_0}$。若复值，可由 $|P_tf|=\sup_{\theta\in\mathbb Q\cap[0,2\pi]} \operatorname{Re}(e^{i\theta}P_tf)\le P_t|f|$ 得同样估计。由于概率范数随指数增大非递减，任何 $p_0\le q\le q(t)$ 均有 $\|P_tf\|_q\le\|f\|_{p_0}$。这是曲率证书给出的超收缩（hypercontractivity）曲线，而非断言该特定区间上的最佳曲线。

例如从 $p_0=2$ 出发，经过 $t=(\log 3)/(2\kappa)$，即可控制 $\|P_tf\|_4\le\|f\|_2$。这种范数增益是整个概率空间的积分控制，而非简单的点态幅度压缩。

## 110.3 超收缩曲线与熵不等式的反推

反过来，假设某正、保质量的同类 Neumann 谱半群满足
$$
\|P_tf\|_{1+e^{2\kappa t}}\le\|f\|_2,\qquad t\ge0
$$
（此处并不预设曲率条件）。对光滑且严格正的 Neumann 初值 $f$，在 $t=0$ 右微分变指数范数是合法的：$f\in\operatorname{dom}L$，谱导数 $\partial_tP_tf|_{t=0}=Lf$ 在 $L^2$ 存在，正性保常数给共同正上下界，对复合幂和对数的差分可用一致有界的导数控制。由上节公式，取 $p(0)=2,p'(0)=2\kappa$，右导数非正给
$$
0\ge\frac{\kappa}{2\int f^2d\gamma}\operatorname{Ent}_\gamma(f^2)
-\frac{\int(f')^2d\gamma}{\int f^2d\gamma}.
$$
所以重新得到 $\operatorname{Ent}_\gamma(f^2)\le(2/\kappa)\int(f')^2d\gamma$。

任意实 $H^1$ 函数可由光滑 Neumann 函数逼近：第108章的有限谱张成在 $H^1$ 稠密，势能光滑时这些本征函数光滑且满足边界。对一般正性，可将逼近 $f_j$ 替换为 $\sqrt{f_j^2+\epsilon^2}$，仍光滑正且 Neumann，导数平方至多 $(f_j')^2$；先令 $\epsilon\downarrow0$，再取 $j\to\infty$，由 $H^1$ 到一致范数的连续嵌入和熵连续性得全体 $H^1$ 不等式。这解释两种描述的等价在反射区间中的明晰常数关系。

## 110.4 Herbst 指数倾斜与集中

设 $F:I\to\mathbb R$ 为 Lipschitz 函数，常数至多 $K$。在区间上绝对连续且 $|F'|\le K$ 几乎处处。设 $Y=F-\gamma(F)$，定义 $M(s)=\int e^{sY}d\gamma$，$H(s)=\log M(s)$。因 $Y$ 有界，$M,H$ 可任意阶求导，$H(0)=H'(0)=0$。将对数 Sobolev 应用于 $e^{sY/2}\in H^1$，得到
$$
\operatorname{Ent}_\gamma(e^{sY})\le\frac{s^2K^2}{2\kappa}M(s).
$$
但
$$
\operatorname{Ent}_\gamma(e^{sY})=sM'(s)-M(s)\log M(s)=M(s)(sH'(s)-H(s)).
$$
除以正 $M(s)$，当 $s>0$ 得
$$
\frac d{ds}\left(\frac{H(s)}s\right)
=\frac{sH'(s)-H(s)}{s^2}\le\frac{K^2}{2\kappa}.
$$
由于 $H(s)/s\to0$ 于零端，积分给 $H(s)\le K^2s^2/(2\kappa)$。对 $-Y$ 同理，故全部实 $s$ 都满足
$$
\int e^{s(F-\gamma(F))}d\gamma\le
\exp(K^2s^2/(2\kappa)).
$$
若 $K>0$，对 $b>0$，指数 Markov 不等式给 $\gamma(Y\ge b)\le e^{-sb+K^2s^2/(2\kappa)}$；优化取 $s=\kappa b/K^2$，并对相反尾重复，得到
$$
\boxed{\gamma(|F-\gamma(F)|\ge b)\le
2\exp(-\kappa b^2/(2K^2)).}
$$
若 $K=0$，$F$ 恒定，正阈值的尾概率为零。这个尾界是曲率给出的可核验上界，并不要求观测变量服从 Gaussian 分布。

## 110.5 与方差控制的相容性

由 $H''(0)=\operatorname{Var}_\gamma(F)$，对 $H(s)\le K^2s^2/(2\kappa)$ 取二阶小参数展开，可得 Lipschitz 变量的方差上界 $K^2/\kappa$。若希望恢复适用于一般 $H^1$ 函数的能量型 Poincaré，直接在对数 Sobolev 不等式中取 $f=1+\varepsilon G$，$G\in H^1$ 且 $\gamma(G)=0$，$|\varepsilon|$ 足够小以保证正性。利用 $G$ 有界、$\int f^2=1+\varepsilon^2\int G^2$，Taylor 展开得
$$
\operatorname{Ent}_\gamma((1+\varepsilon G)^2)
=2\varepsilon^2\int G^2d\gamma+O_G(|\varepsilon|^3).
$$
右侧能量上界为 $(2/\kappa)\varepsilon^2\int(G')^2d\gamma$。除以 $2\varepsilon^2$ 并令 $\varepsilon\to0$，
$$
\operatorname{Var}_\gamma(G)\le\kappa^{-1}\int(G')^2d\gamma.
$$
这与第107章的正曲率 Poincaré 下界一致。Herbst 尾部估计则是超越二阶矩的指数集中控制，不能仅凭这个方差不等式就自动得到同样的 Gaussian 型尾部。

## 习题

<div data-mb-exercise="ch110-ex01">

从保正、保常数、保质量推出 $L^p$ 收缩，并推导变指数范数的导数公式。

</div>
<div data-mb-exercise="ch110-ex02">

应用对数 Sobolev 界证明超收缩曲线，计算由 $L^3$ 到 $L^9$ 的充分传播时间，并处理一般 $L^3$ 初值。

</div>
<div data-mb-exercise="ch110-ex03">

从 $L^2\to L^{1+e^{2\kappa t}}$ 超收缩的右导数反推对数 Sobolev 界，并说明如何从光滑正 Neumann 初值推广。

</div>
<div data-mb-exercise="ch110-ex04">

证明 Herbst 指数矩与双侧集中估计，指出中心化和正负参数的作用。

</div>
<div data-mb-exercise="ch110-ex05">

从对数 Sobolev 的小振幅展开证明曲率 Poincaré 不等式，并从 Herbst 矩母函数的二阶展开核对 Lipschitz 方差界。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十章)
