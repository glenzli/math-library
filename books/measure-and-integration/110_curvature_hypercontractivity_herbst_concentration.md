# 第一百一十章　对数 Sobolev 不等式、超收缩与 Herbst 集中

本章从正曲率下的对数 Sobolev 不等式出发，研究加权扩散半群在不同积分指数间的范数估计及 Lipschitz 函数的集中性质。计算随时间改变积分指数时的范数导数，建立超收缩（hypercontractivity）不等式；再对中心化函数的指数矩应用 Herbst 方法，导出次高斯尾概率上界。

## 110.1 Markov 半群的 $L^p$ 收缩延拓

沿用第109章的实 Hilbert 空间谱半群，$V$ 光滑且 $V''\ge\kappa>0$。利用正性及 $P_t1=1$，对有界实 $f$ 有 $|P_tf|\le P_t|f|$。对固定的 $1\le p<\infty$，凸函数 $u\mapsto|u|^p$ 是其仿射支撑线的逐点上确界；对每条仿射支撑线，由正性及保持常数函数得到 $P_t(|f|^p)\ge aP_tf+b$。当 $p>1$ 时取有理接触点处的切线；$p=1$ 时取斜率为正负一的两条直线，从而以可数条支撑线的上确界表示该凸函数，并取相应不等式的共同满测集，可得
$$
|P_tf|^p\le P_t(|f|^p).
$$
由质量守恒得 $\|P_tf\|_p\le\|f\|_p$。有界函数在指数有限的 $L^p(\gamma)$ 空间中稠密，故得到对整个 $L^p$ 空间的收缩延拓，与原 $L^2$ 半群在交集上相容（有界截断共同逼近）。下文先对有界且具有正下界的初值论证，由第109章可得正时间的正则性和正下界，再推广至一般初值。

## 110.2 变指数范数导数及超收缩不等式

设 $p_0>1$，令 $p(t)>1$ 关于时间光滑且 $p(0)=p_0$，$u_t=P_t f$，其中初值满足 $0<c\le f\le C$。记
$$
Z(t)=\int u_t^{p(t)}d\gamma,\qquad
\log\|u_t\|_{p(t)}=\frac{\log Z(t)}{p(t)}.
$$
对 $t>0$ 求导，$\partial_tu_t=Lu_t$，并利用 Neumann 边界条件下的分部积分公式，
$$
Z'(t)=p'\int u_t^p\log u_t\,d\gamma
+p\int u_t^{p-1}Lu_t\,d\gamma
=p'\int u_t^p\log u_t\,d\gamma-p(p-1)\int u_t^{p-2}(u_t')^2d\gamma .
$$
其中 $u_t'$ 表示空间导数， $p'$ 为时间导数。代回对数范数导数，
$$
\boxed{
\frac d{dt}\log\|u_t\|_{p(t)}
=\frac{p'}{p^2 Z}\operatorname{Ent}_\gamma(u_t^p)
-\frac{p-1}{Z}\int u_t^{p-2}(u_t')^2d\gamma .
}
$$
上一章的对数 Sobolev 不等式，取 $u_t^{p/2}$ 作为测试函数，得到
$$
\operatorname{Ent}_\gamma(u_t^p)
\le\frac2\kappa\int|(u_t^{p/2})'|^2d\gamma
=\frac{p^2}{2\kappa}\int u_t^{p-2}(u_t')^2d\gamma.
$$
若 $p'\ge0$，可得以下导数上界
$$
\frac1Z\left(\frac{p'}{2\kappa}-(p-1)\right)
\int u_t^{p-2}(u_t')^2d\gamma .
$$
因此选择 $p'(t)=2\kappa(p(t)-1)$，即 $p(t)=1+(p_0-1)e^{2\kappa t}$，从而对数范数单调不增。对于上述有界且有正下界的初值，$P_tf\to f$ 在 $L^2$，以及 $u_t,p(t)$ 在零附近的共同有界性、依测度收敛及幂函数在共同紧值域上的一致连续性可得变指数积分在 $t\downarrow0$ 收敛至 $\int f^{p_0}$。于是
$$
\boxed{\|P_t f\|_{q(t)}\le\|f\|_{p_0},\qquad
q(t)=1+(p_0-1)e^{2\kappa t}.}
$$
对任意有界非负初值，先加正数，利用保持常数函数的性质和有界性令正数趋零。对实值初值使用 $|P_tf|\le P_t|f|$；随后用有界截断逼近任意 $L^{p_0}$ 初值，将不等式应用于截断输入的差并利用线性性，所得输出在 $L^{q(t)}$ 中为 Cauchy 列，同时在 $L^{p_0}$ 收敛到第110.1节的延拓。因 $q(t)\ge p_0$ 且 $\gamma$ 为概率，两个极限相同，因此上式对所有实值 $L^{p_0}$ 函数成立。若初值为复值函数，可由 $|P_tf|=\sup_{\theta\in\mathbb Q\cap[0,2\pi]} \operatorname{Re}(e^{i\theta}P_tf)\le P_t|f|$ 得同样估计。由于概率范数随指数增大非递减，任何 $p_0\le q\le q(t)$ 均有 $\|P_tf\|_q\le\|f\|_{p_0}$。该超收缩曲线由正曲率下界导出，不涉及特定区间上最优指数曲线的确定。

例如从 $p_0=2$ 出发，经过 $t=(\log 3)/(2\kappa)$，即得到 $\|P_tf\|_4\le\|f\|_2$。此处改善的是积分指数意义下的范数估计，不是点态误差估计。

![超收缩曲线：无量纲时间与积分指数](assets/figures/ch110-hypercontractivity-exponents.svg)

图110.1　超收缩曲线的无量纲时间表示。两条曲线分别对应初始指数 2 和 3，标出的点是由本定理得到的充分时间，曲线下方的积分指数也可取；不代表最佳曲线。

## 110.3 由超收缩反推对数 Sobolev 不等式

反之，给定 $\kappa>0$，假设同类保持非负性、常数及质量的 Neumann 谱半群满足
$$
\|P_tf\|_{1+e^{2\kappa t}}\le\|f\|_2,\qquad t\ge0
$$
（此处并不预设曲率条件）。对光滑、严格正且满足 Neumann 边界条件的初值 $f$，在 $t=0$ 可对变指数范数取右导数：由 Neumann 分部积分，$\langle Lf,\phi_j\rangle_\gamma=-\lambda_j\langle f,\phi_j\rangle_\gamma$，故 $\sum_j\lambda_j^2|\langle f,\phi_j\rangle_\gamma|^2=\|Lf\|_2^2<\infty$，即 $f\in\operatorname{dom}L$；谱导数 $\partial_tP_tf|_{t=0}=Lf$ 在 $L^2$ 存在，由保持非负性和常数函数可得共同正上下界，在共同严格正的紧值域及参数 $p(t)$ 的紧邻域内，函数 $(z,p)\mapsto z^p$ 的二阶偏导连续有界，因此一阶 Taylor 余项的积分除以 $t$ 后趋于零（$\|P_tf-f\|_2=O(t)$，$p(t)-p(0)=O(t)$）。由上节公式，取 $p(0)=2,p'(0)=2\kappa$，由右导数非正可得
$$
0\ge\frac{\kappa}{2\int f^2d\gamma}\operatorname{Ent}_\gamma(f^2)
-\frac{\int(f')^2d\gamma}{\int f^2d\gamma}.
$$
故得到 $\operatorname{Ent}_\gamma(f^2)\le(2/\kappa)\int(f')^2d\gamma$。

任意实值 $H^1$ 函数可用满足 Neumann 条件的光滑函数逼近：第108章的特征函数的有限线性组合在 $H^1$ 稠密，势能光滑时这些特征函数光滑且满足边界。为使用仅对严格正函数已证明的不等式，可将逼近 $f_j$ 替换为 $\sqrt{f_j^2+\epsilon^2}$，所得函数仍光滑、严格正且满足 Neumann 边界条件，导数平方至多 $(f_j')^2$；先令 $\epsilon\downarrow0$，再取 $j\to\infty$，由 $H^1$ 到一致范数的连续嵌入和熵连续性得全体 $H^1$ 不等式。由此证明反射区间上的两种不等式在所述常数下等价。

## 110.4 Herbst 指数矩方法及集中不等式

设 $F:I\to\mathbb R$ 为 Lipschitz 函数，常数至多 $K$。因而在区间上绝对连续，且 $|F'|\le K$ 几乎处处。设 $Y=F-\gamma(F)$，定义 $M(s)=\int e^{sY}d\gamma$，$H(s)=\log M(s)$。由于 $Y$ 有界，$M,H$ 均可作任意阶微分，$H(0)=H'(0)=0$。将对数 Sobolev 应用于 $e^{sY/2}\in H^1$，得到
$$
\operatorname{Ent}_\gamma(e^{sY})\le\frac{s^2K^2}{2\kappa}M(s).
$$
另一方面，
$$
\operatorname{Ent}_\gamma(e^{sY})=sM'(s)-M(s)\log M(s)=M(s)(sH'(s)-H(s)).
$$
两边同除以严格正的 $M(s)$，当 $s>0$ 得
$$
\frac d{ds}\left(\frac{H(s)}s\right)
=\frac{sH'(s)-H(s)}{s^2}\le\frac{K^2}{2\kappa}.
$$
由于 $H(s)/s\to0$ 当参数趋于零时，由积分得 $H(s)\le K^2s^2/(2\kappa)$。对 $-Y$ 同理，故任意实数 $s$ 都满足
$$
\int e^{s(F-\gamma(F))}d\gamma\le
\exp(K^2s^2/(2\kappa)).
$$
若 $K>0$，对 $b>0$，指数 Markov 不等式给 $\gamma(Y\ge b)\le e^{-sb+K^2s^2/(2\kappa)}$；令指数上界的指数部分最小，取 $s=\kappa b/K^2$，对下尾重复论证，得到
$$
\boxed{\gamma(|F-\gamma(F)|\ge b)\le
2\exp(-\kappa b^2/(2K^2)).}
$$
若 $K=0$，$F$ 恒定，正阈值的尾概率为零。此集中界由曲率下界导出，不要求该随机变量具有高斯分布。

## 110.5 由对数 Sobolev 不等式导出 Poincaré 不等式

由 $H''(0)=\operatorname{Var}_\gamma(F)$，对 $H(s)\le K^2s^2/(2\kappa)$ 在零处作二阶 Taylor 展开，可得 Lipschitz 变量的方差上界 $K^2/\kappa$。为得到适用于一般 $H^1$ 函数的能量型 Poincaré 不等式，在对数 Sobolev 不等式中取 $f=1+\varepsilon G$，$G\in H^1$ 且 $\gamma(G)=0$，$|\varepsilon|$ 足够小以保证正性。利用 $G$ 有界、$\int f^2=1+\varepsilon^2\int G^2$，Taylor 展开得
$$
\operatorname{Ent}_\gamma((1+\varepsilon G)^2)
=2\varepsilon^2\int G^2d\gamma+O_G(|\varepsilon|^3).
$$
右侧能量上界为 $(2/\kappa)\varepsilon^2\int(G')^2d\gamma$。除以 $2\varepsilon^2$ 并令 $\varepsilon\to0$，
$$
\operatorname{Var}_\gamma(G)\le\kappa^{-1}\int(G')^2d\gamma.
$$
这与第107章的正曲率 Poincaré 不等式一致。Herbst 集中不等式提供指数矩估计，不能仅由该方差估计直接得到相同的高斯型尾界。

## 110.6 习题

<div data-mb-exercise="ch110-ex01">

从保持非负性、常数及质量的性质推导 $L^p$ 收缩，并推导变指数范数的导数公式。

</div>
<div data-mb-exercise="ch110-ex02">

利用对数 Sobolev 不等式推导超收缩曲线，计算由 $L^3$ 到 $L^9$ 的充分的时间下界，并处理一般 $L^3$ 初值。

</div>
<div data-mb-exercise="ch110-ex03">

在 $\kappa>0$ 时，从 $L^2\to L^{1+e^{2\kappa t}}$ 超收缩的右导数反推对数 Sobolev 不等式，并说明如何从光滑、严格正且满足 Neumann 边界条件的初值推广。

</div>
<div data-mb-exercise="ch110-ex04">

证明 Herbst 指数矩与双侧集中估计，指出中心化和正负参数的作用。

</div>
<div data-mb-exercise="ch110-ex05">

从对数 Sobolev 的小参数 Taylor 展开证明曲率 Poincaré 不等式，并从 Herbst 矩母函数的二阶展开推导相应的 Lipschitz 方差界。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十章)
