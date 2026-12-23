# 第十一章　沿一条方向积分，会留下哪些奇性

想象把一根细线的质量投到桌面的一条坐标轴。一段不折返的线给出平缓密度，到了回折点，同样长的一段线被压进更短的投影区间，密度就可能突然变大。这不是所有曲线奇性的普遍命运：沿被忽略的方向带有非零频率的奇性通常被平均掉。本章从一个精确的切片恒等式出发，区分「被积分滤掉」和「投影以后确实产生一维尖峰」，以及为什么不能凭空忽略远处的支撑。

## 11.1 测试函数怎样沿着纤维拉回来

设 $X\subset\mathbb R^n,Y\subset\mathbb R^m$ 为开集，$p:X\times Y\to X$ 是 $p(x,y)=x$。假设 $u\in\mathcal D'(X\times Y)$，且 $p$ 在 $\operatorname{supp}u$ 上正合：对每个紧 $K\subset X$，
$$
\operatorname{supp}u\cap(K\times Y)
$$
是 $X\times Y$ 的紧子集。这里不要求 $u$ 在整个 $X\times Y$ 上有紧支撑，只要求一段固定的观测区间不会看见从纤维无穷远逃出或进入的支撑。

**命题 11.1（正合支撑上的投影）。** 对 $\phi\in C_c^\infty(X)$，可定义
$$
\langle p_*u,\phi\rangle=\langle u,\phi(x)\theta(y)\rangle,
$$
其中 $\theta\in C_c^\infty(Y)$ 在 $\operatorname{supp}u\cap(\operatorname{supp}\phi\times Y)$ 的第二坐标投影的一个开邻域内恒为 $1$。此定义与合法 $\theta$ 无关，并给出分布。如果 $u$ 是光滑函数，$p_*u$ 由 $x\mapsto\int_Y u(x,y)\,dy$ 表示，且此函数光滑。

**证明。** 正合性使要包住的第二坐标集合紧。两个合法选择之差乘以 $\phi$ 后，在 $\operatorname{supp}u$ 附近为零：位于 $\operatorname{supp}\phi$ 上方的支撑点由两窗皆为 $1$ 保证，其余支撑点由 $\phi$ 的支撑条件保证。因此分布的配对一致。对任意固定紧测试支撑 $K$，可对所有这些测试函数用同一 $\theta$，所以连续性由 $u$ 对 $K\times\operatorname{supp}\theta$ 上测试函数的有限阶界直接得到。对光滑函数可用 Fubini；在每一个相对紧的 $x$ 邻域中，$y$ 变量可限在共同紧支撑，逐阶对 $x$ 求导可移入积分，给出光滑性。

取 $\chi\in C_c^\infty(X)$，选与 $\operatorname{supp}\chi$ 对应的 $\theta$。按本书 Fourier 约定，对所有 $\xi\in\mathbb R^n$，有精确的关系
$$
\widehat{\chi\,p_*u}(\xi)
=\widehat{\chi(x)\theta(y)u}(\xi,0).
$$
这是把 $\chi(x)e^{-ix\cdot\xi}$ 当测试函数代入上式。在全空间的频率中只看 $(\xi,0)$，而不是把所有 $\eta$ 频率自由投影到 $\xi$。

## 11.2 波前只能来自纤维上的水平协向量

**定理 11.2（投影的波前包含）。** 在命题 11.1 的假设下，
$$
\operatorname{WF}(p_*u)
\subset
\bigl\{(x,\xi):\xi\ne0,\;\exists y\in Y,\
           (x,y;\xi,0)\in\operatorname{WF}(u)\bigr\}.
$$

**证明。** 固定右端集合之外的 $(x_0,\xi_0)$。选 $K\subset X$ 紧且 $x_0$ 在其内部，并令 $F\subset Y$ 是 $\operatorname{supp}u\cap(K\times Y)$ 的第二坐标投影，仍为紧集。若 $F$ 为空，则 $p_*u$ 在 $K$ 的内部为零，结论成立。否则，对每个 $y\in F$，$(x_0,y;\xi_0,0)$ 不在 $\operatorname{WF}(u)$。按定义可找小的乘积位置窗 $O_y\times V_y$ 和一个包含 $(\xi_0,0)$ 的频率锥，使原见证截断在这个位置窗为 $1$。若 $(x_0,y)$ 不在 $\operatorname{supp}u$，也可用任意频率锥和一个看不见支撑的位置窗。

从 $V_y$ 中选有限个覆盖 $F$，在这些 $V_y$ 内取紧支撑光滑函数 $\theta_1,\ldots,\theta_N$，和在 $F$ 附近为 $1$（有限开覆盖上的光滑分解）。取共同的 $\chi$，支撑含在所有对应 $O_y$ 与 $K$ 内部的交，在 $x_0$ 附近等于 $1$。对每项 $\chi(x)\theta_k(y)u$，用[第五章](05_wavefront_sets_and_conical_localization.md)推论 5.2 把快降传到一个较小的锥。有限个这样的锥仍有一个共同邻域含 $(\xi_0,0)$。把这些局部快降量相加，并在 $(\xi,0)$ 切片，得到 $\widehat{\chi p_*u}$ 在 $\xi_0$ 的锥邻域中快降，排除了该波前方向。

包含不一定等号。来自不同 $y$ 位置的同向波前可以在投影时抵消；只有「无候选则无奇性」，没有「有候选则一定有奇性」。

## 11.3 一个横截面为什么会在投影时形成尖峰

**例 11.3（非临界的纤维交点）。** 取 $u=\delta(y-h(x))a(x)$（此处 $m=1$），按 $\langle u,\phi\rangle=\int a(x)\phi(x,h(x))\,dx$ 定义，$a,h$ 光滑、$h(X)\subset Y$。图像支撑在每个紧 $x$ 区间上正合，$p_*u=a$。由曲面密度的波前结论，非零密度处法向为 $(-\lambda\,dh(x),\lambda)$，$\lambda\ne0$，没有 $(\xi,0)$ 的方向。投影去掉了这份横穿 $y$ 方向的奇性。

**例 11.4（折叠处的平方根尖峰）。** 取 $u\in\mathcal D'(\mathbb R^2)$ 给定为
$$
\langle u,\phi\rangle=\int_{\mathbb R} a(y)\phi(y^2,y)\,dy,
\qquad a\in C_c^\infty(\mathbb R),\quad a(0)>0.
$$
在 $y^2=x$ 的正、负两支分别作变量替换，得 $p_*u$ 是 $x>0$ 处
$$
\frac{a(\sqrt x)+a(-\sqrt x)}{2\sqrt x},
$$
并在 $x<0$ 为零的局部可积函数。它在 $x=0+$ 的首项是 $a(0)x^{-1/2}$，没有原点的 Dirac 质量，因为单点 $y=0$ 在原积分中测度零。$x=0$ 是真正的奇点：局部不可被光滑函数表示。取实值 $a$ 时，实截断的 Fourier 变换在相反方向互为共轭，故两个非零方向都在波前中（若一个方向快降，另一个也快降，于是第五章定理 5.4 会推出光滑）。

几何上，原曲线为 $x-y^2=0$，对应法向 $\lambda(1,-2y)$。其第二分量只有在 $y=0$ 时才为零，这恰好也是沿曲线观察 $x=y^2$ 失去非零导数的位置。尖峰不是任一曲线点都会留下的影子，而来自纤维相切处。

**反例 11.5（没有正合性，光滑性也可能丢失）。** 取 $\rho\in C_c^\infty(\mathbb R)$，$\int\rho=1$。令 $u(x,y)=\rho(y-1/x)$ 对 $x>0$，对 $x\le0$ 令 $u=0$。在每个 $(0,y_0)$ 附近，只要 $x>0$ 足够小，$1/x$ 超出该邻域中所有 $y$ 加上 $\rho$ 的支撑尺度，所以 $u$ 在该邻域恒零；因此 $u$ 在平面上光滑。但逐点的纤维积分是 $H(x)$。此积分碰巧定义了一个分布，仍违背了若漏写正合性会得到的波前结论。原因不是有限位置的波前，而是支撑逃往 $y$ 的无穷远。

## 习题

<div data-mb-exercise="ch11-ex01">

**习题 11.1。** 在例 11.3 中，用 $\beta(x,y)\in C^\infty(X\times Y)$ 乘曲面密度后再投影，算出 $p_*(\beta u)$，并核对正合性不因乘 $\beta$ 而丢失。

</div>

<div data-mb-exercise="ch11-ex02">

**习题 11.2。** 设 $u$ 满足命题 11.1 的假设。证明 $p_*(\partial_{x_\ell}u)=\partial_{x_\ell}(p_*u)$，而 $p_*(\partial_{y_k}u)=0$。用 $u=\delta(x)\rho(y)$、$\rho\in C_c^\infty(\mathbb R)$ 非常值，举一个定理 11.2 的包含严格的例子。

</div>

<div data-mb-exercise="ch11-ex03">

**习题 11.3。** 令例 11.4 中的密度改为 $a(y)=y\rho(y)$，其中 $\rho$ 是偶的紧支撑光滑函数，且在零附近等于 $1$。证明 $p_*u=0$，但是源波前仍含 $(0,0;1,0)$。

</div>

<div data-mb-exercise="ch11-ex04">

**习题 11.4。** 将例 11.4 的曲线改为 $x=y^3$，且密度 $a$ 为紧支撑光滑函数、实值、$a(0)>0$。求投影密度与原点的波前方向，指出它和平方折叠在分支数及奇性指数上的不同。

</div>

<div data-mb-exercise="ch11-ex05">

**习题 11.5。** 构造平面上的一个非负光滑函数，其每条纤维积分有限且等于 $\mathbf1_{\{x<1\}}$。证明它不具有正合支撑，并解释为什么把 $\mathbf1_{\{x<1\}}$ 当作积分函数不与命题 11.1 的光滑性结论矛盾。

</div>
