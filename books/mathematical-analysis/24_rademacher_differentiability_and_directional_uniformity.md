# 第二十四章　Rademacher 可微定理与方向一致性

一元 Lipschitz 函数几乎处处可导，但这一事实不能直接推出多元 Lipschitz 函数几乎处处全微分存在。首先需要证明各固定方向的方向导数几乎处处由同一组偏导数线性表示；然后需要证明相对于方向的一致余项估计。本章据此证明 Rademacher 定理。

## 24.1　固定方向导数与弱导数

本章使用勒贝格测度的正交不变性，以及《测度与积分》的[积测度与富比尼定理](../measure-and-integration/08_fubini_for_integrable_functions.md)、[一维绝对连续函数的勒贝格积分基本定理](../measure-and-integration/18_singular_measure_derivatives_and_absolute_continuity.md)以及[紧支撑连续函数在 $L^1$ 中的稠密性](../measure-and-integration/19_lusin_continuous_approximation_and_lp_density.md)。以下欧氏空间均具有标准范数，且 $n,m$ 为正整数。取实值 Lipschitz 函数 $f:\mathbb R^n\to\mathbb R$，记其 Lipschitz 常数为 $L$。对固定单位向量 $v$，定义 $D_v f(x)=\lim_{t\to0}[f(x+tv)-f(x)]/t$，在极限不存在处规定其值为零。它可测：记 $q_t(x)=[f(x+tv)-f(x)]/t$。极限存在的点集由可数个有理步长的柯西条件刻画，即对每个正整数 $k$，存在正整数 $N$，使所有满足 $0<|s|,|t|<1/N$ 的有理 $s,t$ 均有 $|q_s(x)-q_t(x)|\le1/k$。由于对固定非零步长的差商连续于 $x$，该点集为 Borel 集；对固定 $x$，差商分别连续于正、负非零步长，故上述柯西条件也控制任意实步长。极限函数在存在集上等于 $q_{1/j}$ 的点态极限，其余点定义为零，因而可测。函数在每条直线上的限制仍为 $L$-Lipschitz 函数。对任一有界参数区间、任一有限族内部互不相交的小区间，函数增量绝对值之和至多为 $L$ 乘以总长度，故沿直线的限制局部绝对连续。由一维绝对连续函数的微积分基本定理，它在直线参数下几乎处处可微；在正交分解 $x=y+sv$（$y\in v^\perp$）下利用勒贝格测度的正交不变性和富比尼定理，得到 $\mathbb R^n$ 中的几乎处处存在性与 $|D_v f|\le L$。

**引理 24.1（固定方向导数的线性相容性）。** 令 $g_i=D_{e_i}f$，$g=(g_1,\ldots,g_n)$。对每个固定单位向量 $v$，
$$
 D_v f(x)=v\cdot g(x)\qquad\text{几乎处处}.
 \tag{24.1}
$$

**证明。** 对任意光滑紧支撑的测试函数 $\varphi$，在直线 $y+\mathbb Rv$ 上作一维分部积分，再用富比尼定理，得到
$$
 \int_{\mathbb R^n}D_v f\,\varphi
       =-\int_{\mathbb R^n}f\,v\cdot\nabla\varphi.
$$
相同公式对每个 $e_i$ 成立。按 $v_i$ 加权，等式右边恰等于 $-\int f\,v\cdot\nabla\varphi$，因此 $D_v f-v\cdot g$ 对全部测试函数积分为零。局部可积函数 $h$ 若对所有这类测试函数积分为零，则 $h=0$ 几乎处处。为说明这一点，取非负、支撑于闭单位球且积分为 $1$ 的光滑函数 $\rho$（可由第二十二章的平坦函数构造，例如将 $\zeta(1-|x|^2)$ 归一化），令 $\rho_\varepsilon(x)=\varepsilon^{-n}\rho(x/\varepsilon)$。对于每个 $x$，$\rho_\varepsilon(x-\cdot)$ 是测试函数，故卷积 $(h*\rho_\varepsilon)(x)=0$。在任意紧集 $K$ 上，取 $H=h\mathbf1_{K_1}\in L^1$，其中 $K_1=\{x:\operatorname{dist}(x,K)\le1\}$；当 $0<\varepsilon<1$ 时，$h$ 与 $H$ 的卷积在 $K$ 上相同。由 $C_c$ 函数在 $L^1$ 中的稠密性、它们的一致连续性以及平移保持 $L^1$ 范数，得 $\|H(\cdot-z)-H\|_1\to0$ 当 $z\to0$。再由富比尼定理和三角不等式，
$$
\|H*\rho_\varepsilon-H\|_1
\le\sup_{|z|\le\varepsilon}\|H(\cdot-z)-H\|_1\longrightarrow0.
$$
因此 $\int_K|h|=0$；用递增的闭球穷尽全空间，得到所述唯一性。于是有 (24.1)。$\square$

方向导数存在性本身不保证其关于方向的线性相容性。固定方向对应的零测例外集可以依赖于方向；下节将利用可数个方向得到同一个满测度集。

## 24.2　有限方向网与全微分

**定理 24.2（Rademacher 可微定理）。** 若 $U\subset\mathbb R^n$ 为开集，$f:U\to\mathbb R^m$ 局部 Lipschitz，则 $f$ 在 $U$ 上关于勒贝格测度几乎处处 [弗雷歇可微](10_multivariate_differentiability.md)。若 $f$ 在 $U$ 上满足 Lipschitz 不等式且常数为 $L$，在每个可微点有 $\|Df(x)\|_{\rm op}\le L$；标量情形的一阶弱导数与普通导数几乎处处相同。

**证明。** 先证定义在 $\mathbb R^n$ 上的标量情形。固定单位球面上的可数稠密集 $\mathcal V$。对 $v\in\mathcal V$，方向导数存在且 (24.1) 成立的共同点集仍具有满测度，因为这里只取可数次交。固定其中一点 $x$。对 $r>0$ 和单位向量 $u$，记
$$
 R_r(u)=\frac{f(x+ru)-f(x)}{r}-g(x)\cdot u.
$$
对任意单位向量 $u,v$，
$$
 |R_r(u)-R_r(v)|\le (L+|g(x)|)|u-v|.
 \tag{24.2}
$$
由球面紧性，对每个 $\delta>0$ 可以从 $\mathcal V$ 取有限个方向，使任意单位向量 $u$ 到其中某个方向的距离小于 $\delta$。对这一固定的有限方向网，取 $r$ 充分小即可使各网点处的 $|R_r(v)|$ 同时小于任意给定的正数。再用 (24.2)，先取小 $\delta$、再取小 $r$，得 $\sup_{|u|=1}|R_r(u)|\to0$。写任意非零 $h=ru$，这正是 $f(x+h)=f(x)+g(x)\cdot h+o(|h|)$。取方向差商并用 Lipschitz 界得 $\|Df(x)\|_{\rm op}\le L$。

对开集上的局部 Lipschitz 函数，$U$ 中每点的某邻域上具有有限 Lipschitz 常数。选取中心、半径均为有理数（中心各坐标为有理数）的闭球，使每个球包含于这样一个邻域；这类球可数，其内部覆盖 $U$，且各球上的限制为 Lipschitz 函数。对定义在每个闭球上的实值函数，McShane 公式
$$
 F(x)=\inf_{y\in B}\bigl(f(y)+L_B|x-y|\bigr)
$$
给出与它在闭球 $B$ 上相等的全空间 $L_B$-Lipschitz 函数：延拓在 $B$ 上与原函数相等，由 Lipschitz 不等式及取 $y=x$ 得到，Lipschitz 由对每个固定 $y$ 作比较后取下确界得到。对每个延拓函数在相应闭球内部应用上述结论，再合并可数个零测例外。向量值的有限维情形逐个分量证明，取有限次交即可；算子范数界直接来自原向量值 Lipschitz 不等式。标量情形，式 (24.1) 证明中的坐标方向分部积分说明 $g_i$ 是第 $i$ 个弱导数；在满测度的可微点集上，$g_i$ 同时等于经典偏导数。对一般开集，令 $g_i$ 为局部的坐标偏导数（不存在时取零），由可数闭球内部覆盖及前述可测性论证，$g_i$ 可测，并且局部有界，因而局部可积。对任意 $\varphi\in C_c^\infty(U)$，乘积 $f\varphi$ 在 $U$ 外延拓为零后是局部 Lipschitz 函数且具有紧支撑：在支撑邻域内由局部 Lipschitz 性和局部有界性得到，支撑外局部恒零。沿坐标线应用一维绝对连续函数的积分公式，得 $\int\partial_i(f\varphi)=0$；乘积求导公式及富比尼定理给出 $\int_U g_i\varphi=-\int_U f\partial_i\varphi$。故局部情形亦成立。$\square$

## 24.3　可微、方向可导及 Lipschitz 性的区别

连续函数可以有全部方向导数，且都等于同一个线性形式，却仍不弗雷歇可微。例如令
$$
 f(x,y)=\begin{cases}
 x^4y/(x^6+y^2),&(x,y)\ne(0,0),\\
 0,&(x,y)=(0,0).
 \end{cases}
$$
因为 $2|x^3y|\le x^6+y^2$，有 $|f(x,y)|\le|x|/2$。它在原点连续。固定沿 $(a,b)$ 的直线，若 $b\ne0$，则 $f(ta,tb)=O(t^3)$；若 $b=0$ 则恒零。所以各方向导数在原点均为零。然而沿 $y=x^3$ 有 $f(x,x^3)=x/2$，余项不满足 $o(\sqrt{x^2+y^2})$ 条件。该反例不满足局部 Lipschitz 条件，从而不能应用 (24.2) 的一致估计。例如 $x\ne0$ 时 $\partial_y f(x,0)=1/x^2$，故不存在对原点某邻域统一的 Lipschitz 常数。

反过来，几乎处处可微并不意味着每个点可微：$|x_1|$ 在超平面 $x_1=0$ 处没有全微分。可微亦不蕴涵导数连续。下一章将研究在适当选择的紧集上，使函数值和导数与某个 $C^1$ 函数同时一致的条件。

原始结果见 [Rademacher 关于部分与全微分的论文](https://doi.org/10.1007/BF01498415)。

## 习题

<div data-mb-exercise="ch24-ex01">

**习题 24.1（固定方向的弱导数）。** 令 $v=(1,1)/\sqrt2$ 并假定 $f:\mathbb R^2\to\mathbb R$ Lipschitz。利用以 $v$ 为一个坐标方向的正交坐标写出对 $\varphi\in C_c^\infty(\mathbb R^2)$ 的分部积分，并推出 $D_v f=(D_1f+D_2f)/\sqrt2$ 几乎处处。

</div>

<div data-mb-exercise="ch24-ex02">

**习题 24.2（坐标最大值函数的可微点）。** 设 $f(x)=\max_{1\le j\le n}x_j$。证明它是 $1$-Lipschitz，并精确说明其可微点与导数。检验不可微处是否为零测集。

</div>

<div data-mb-exercise="ch24-ex03">

**习题 24.3（有限方向网的误差估计）。** 设 $f$ 为 $L$-Lipschitz，$g\in\mathbb R^n$。对于单位球面的有限 $\delta$ 网中每个 $v$，设同一步长 $r>0$ 下有 $|(f(x+rv)-f(x))/r-g\cdot v|\le\eta$。求全方向的统一上界，并解释若只知道每个不同方向最终各自达到某个阈值，为什么先固定有限网很重要。

</div>

<div data-mb-exercise="ch24-ex04">

**习题 24.4（方向可导而非全微分的反例）。** 对 24.3 节的函数，算出其沿 $(1,1)$ 的方向导数、沿曲线 $(x,x^3)$ 的归一化余项的绝对值极限，以及 $\partial_y f(x,0)$（$x\ne0$）。

</div>

<div data-mb-exercise="ch24-ex05">

**习题 24.5（取值于 $L^1$ 的 Lipschitz 函数反例）。** 定义 $T(t)=\mathbf1_{(0,t)}\in L^1(0,1)$，$0<t<1$。证明 $T$ 是 $1$-Lipschitz，但在任何内部点都没有 $L^1$ 值域中的导数。提示：比较正向步长 $h$ 与 $h/2$ 的差商。

</div>

[本章习题解答](SOLUTIONS.md#第二十四章)
