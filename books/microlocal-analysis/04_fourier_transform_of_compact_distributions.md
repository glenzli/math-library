# 第四章　紧支撑分布的 Fourier 变换

局部化后的台阶可以直接作 Fourier 积分，点质量的 Fourier 变换却不是用同一种积分定义的。本章给出一套共同的计算规则：只要分布有紧支撑，就可让它作用于平面波；所得的是一个光滑的频率函数，增长至多为多项式。反过来，若这个频率函数在所有方向都快降，原分布其实是普通的光滑函数。

沿用[第一章](01_microlocal_analysis_foundations.md)的分布配对，测试函数不取共轭，并固定
$$
\widehat f(\xi)=\int_{\mathbb R^n}f(x)e^{-ix\cdot\xi}\,dx .
$$
反演时的系数相应为 $(2\pi)^{-n}$。

## 4.1 紧支撑使分布可以作用在平面波上

**定义 4.1（分布的支撑与光滑乘子）。** 对开集 $\Omega\subseteq\mathbb R^n$ 上的分布 $T$，若在某个开集 $V\subseteq\Omega$ 上，对所有 $\phi\in C_c^\infty(V)$ 都有 $\langle T,\phi\rangle=0$（测试函数向 $\Omega$ 零延拓），就称 $T$ 在 $V$ 上为零。它的支撑 $\operatorname{supp}T$ 是所有这类开集的并在 $\Omega$ 中的补集。称 $T$ 紧支撑，若其支撑是 $\Omega$ 内的紧集。对 $a\in C^\infty(\Omega)$，定义 $\langle aT,\phi\rangle=\langle T,a\phi\rangle$。对第 $j$ 个坐标的分布导数，沿用 $\langle D_j T,\phi\rangle=-\langle T,\partial_j\phi\rangle$。

支撑的定义保证：只要 $\phi$ 的支撑离开 $\operatorname{supp}T$，就有 $\langle T,\phi\rangle=0$。为验证这点，对 $\operatorname{supp}\phi$ 的每一点，在一个 $T$ 为零的开集内选择一扇附近恒为 $1$ 的光滑窗；第一章中的截断构造可用在任意小的球内。取有限个这样的窗 $\theta_1,\ldots,\theta_q$，使它们等于 $1$ 的邻域覆盖 $\operatorname{supp}\phi$。则
$$
\sum_{j=1}^{q}\theta_j\prod_{k<j}(1-\theta_k)=1-\prod_{j=1}^q(1-\theta_j)=1
$$
在 $\operatorname{supp}\phi$ 附近成立。把 $\phi$ 乘入左侧，将其分成各自支撑在相应开集内的测试函数，逐项配对为零。乘法和求导仍给出分布，因为在固定紧集上的测试函数估计可由乘积求导公式或多取一阶导数得到；也有 $\operatorname{supp}(aT)\subseteq\operatorname{supp}T\cap\operatorname{supp}a$、$\operatorname{supp}(D_jT)\subseteq\operatorname{supp}T$，直接在分布或系数恒零的开集内测试即可。

**命题 4.2（紧支撑分布可作用在任意光滑函数上）。** 设 $T$ 是 $\mathbb R^n$ 上的紧支撑分布。取 $\rho\in C_c^\infty(\mathbb R^n)$ 在 $\operatorname{supp}T$ 的一个邻域上恒等于 $1$，对任意 $h\in C^\infty(\mathbb R^n)$ 令 $\langle T,h\rangle=\langle T,\rho h\rangle$。此值不依赖 $\rho$，且存在非空紧集 $K$、整数 $m\ge0$ 和常数 $C$，使
$$
|\langle T,h\rangle|\le C\max_{|\alpha|\le m}\sup_{x\in K}|\partial^\alpha h(x)|.
$$
若 $u$ 是 $\Omega$ 上的分布、$\chi\in C_c^\infty(\Omega)$，则 $\chi u$ 可定义为全空间上的紧支撑分布：$\langle\chi u,\phi\rangle=\langle u,\chi(\phi|_\Omega)\rangle$。

**证明。** 要取这样的 $\rho$，可在支撑上选有限个局部窗，再取上文的 $1-\prod_j(1-\theta_j)$。两种 $\rho$ 的差在支撑附近为零，所以它们与 $h$ 的积之差与 $T$ 配对为零；当 $h$ 自身是测试函数时，新定义同样与原配对一致。取一个包含 $\operatorname{supp}\rho$ 的非空紧集 $K$。对 $\rho h$ 用该紧集上的分布连续性估计，再用乘积求导公式，将 $\rho$ 的有限阶导数上界并入 $C$，即得公式。对最后一项，$\chi(\phi|_\Omega)$ 的支撑被固定在 $\operatorname{supp}\chi$ 内，故同样的估计验证了分布连续性；在 $\operatorname{supp}\chi$ 外任何测试函数都与 $\chi$ 的乘积为零，故所得分布紧支撑。

## 4.2 高频增长受到有限阶估计控制

**定理 4.3（Fourier 变换及其多项式界）。** 设 $T$ 是 $\mathbb R^n$ 上的紧支撑分布。定义
$$
\widehat T(\xi)=\langle T,e^{-ix\cdot\xi}\rangle,\qquad \xi\in\mathbb R^n.
$$
则 $\widehat T$ 光滑，且对于每个多重指标 $\beta$，
$$
\partial_\xi^\beta\widehat T=\widehat{(-ix)^\beta T},
\qquad
|\partial_\xi^\beta\widehat T(\xi)|\le C_\beta(1+|\xi|)^m .
$$
这里指数 $m$ 可统一选为命题 4.2 的有限阶估计中的 $m$，常数 $C_\beta$ 可以随 $\beta$ 改变。另有 $\widehat{D_x^\alpha T}=(i\xi)^\alpha\widehat T$。

**证明。** 在命题 4.2 的紧集 $K$ 上，对平面波的 $\xi_j$ 差商先作不超过 $m$ 阶的 $x$ 导数；每项都在 $K$ 上一致收敛到相应的 $\xi_j$ 导数。这由这些混合导数在 $K$ 与一个闭频率邻域的乘积上连续、一致连续得到。用命题 4.2 的估计就可将 $\xi_j$ 导数传入配对，作用在平面波上产生 $-ix_j$；反复应用得到任意 $\beta$ 的公式。对 $(-ix)^\beta e^{-ix\cdot\xi}$ 作最多 $m$ 阶的 $x$ 导数时，落在 $x^\beta$ 上的因子在 $K$ 上有界，落在指数上的每一阶至多产生一个 $|\xi|$ 因子。故有多项式界，且阶数不必随 $\beta$ 改变。

计算 $D_jT$ 的 Fourier 变换时，取同一扇在 $\operatorname{supp}T$ 附近为 $1$ 的窗。弱求导移到测试函数上后，落在窗上的导数在支撑附近为零，与 $T$ 的配对消失。落在平面波上的导数乘以 $-i\xi_j$，再乘分布导数定义中的负号，即得到 $i\xi_j$。迭代时每次的分布支撑仍在原支撑内，得多重指标公式。

**例 4.4（点导数的频率函数）。** 在 $\mathbb R^2$ 中，$T=(D_2^2+2D_1)\delta_p$ 的支撑包含于 $\{p\}$，而 $\widehat{\delta_p}(\xi)=e^{-ip\cdot\xi}$。故
$$
\widehat T(\xi)=(-\xi_2^2+2i\xi_1)e^{-ip\cdot\xi}.
$$
这是普通光滑函数，却在 $|\xi_2|\to\infty$ 且 $\xi_1=0$ 时二次增长。紧支撑所保证的是光滑和多项式界，不是频率衰减。

## 4.3 在测试函数上反演，再把等式传给分布

**引理 4.5（测试函数的 Fourier 反演）。** 若 $\phi\in C_c^\infty(\mathbb R^n)$，则
$$
\phi(x)=(2\pi)^{-n}\int_{\mathbb R^n}\widehat\phi(\xi)e^{ix\cdot\xi}\,d\xi .
$$
用有界频率立方体截断右端，当边长趋于无穷时，各个固定阶数的 $x$ 导数都一致趋向对应导数。

**证明。** 取 $\epsilon>0$，先在右端乘 $e^{-\epsilon|\xi|^2}$。代入 $\widehat\phi$ 后，绝对值由 $|\phi(y)|e^{-\epsilon|\xi|^2}$ 控制，可以用 Fubini 定理。由《Fourier 分析与调和分析》第六章例 6.7 的一维高斯变换，按这里的归一化换元并逐坐标相乘，
$$
(2\pi)^{-n}\int_{\mathbb R^n}e^{-\epsilon|\xi|^2}e^{iz\cdot\xi}\,d\xi
=(4\pi\epsilon)^{-n/2}e^{-|z|^2/(4\epsilon)} .
$$
右端是积分为 $1$ 的非负核：令 $z=2\sqrt{\epsilon}\,w$，可见它在每个固定半径以外的质量随 $\epsilon\downarrow0$ 趋零。于是加权反演积分成为 $\phi$ 与该核的卷积，由 $\phi$ 的一致连续性趋于 $\phi(x)$：近处的平移误差任意小，远处由 $2\|\phi\|_\infty$ 与尾质量控制。另一方面，命题 1.2 给出 $\widehat\phi$ 快降，由支配收敛可去掉频率权重。每个固定阶导数只会在反演积分中添上 $(i\xi)^\alpha$，其与 $\widehat\phi$ 的积仍可积；同一个绝对积分的尾部给出有界频率截断的统一误差界。

**定理 4.6（配对公式与全方向快降判据）。** 设 $T$ 是 $\mathbb R^n$ 上的紧支撑分布，则对 $\phi\in C_c^\infty(\mathbb R^n)$，
$$
\langle T,\phi\rangle=(2\pi)^{-n}
       \int_{\mathbb R^n}\widehat T(\xi)\widehat\phi(-\xi)\,d\xi .
$$
特别地，$\widehat T$ 唯一确定 $T$。且 $T$ 可由紧支撑光滑函数表示，当且仅当 $\widehat T$ 在全空间快降，即对所有整数 $N\ge0$ 存在 $C_N$ 使 $|\widehat T(\xi)|\le C_N(1+|\xi|)^{-N}$。

**证明。** 将引理 4.5 的有限频率积分与 $T$ 配对。有限积分可以传入配对：在命题 4.2 的紧集 $K$ 上，积分的 Riemann 和连同至多 $m$ 阶的 $x$ 导数一致收敛，因为各阶被积函数在两个紧变量的乘积上连续。于是
$$
\left\langle T,(2\pi)^{-n}\int_{[-R,R]^n}\widehat\phi(\xi)e^{ix\cdot\xi}\,d\xi\right\rangle
=(2\pi)^{-n}\int_{[-R,R]^n}\widehat\phi(\xi)\widehat T(-\xi)\,d\xi.
$$
令 $R\to\infty$，左边由引理的导数收敛及命题 4.2 通过极限，右边绝对收敛（一个因子快降，另一个至多多项式增长）。换 $\xi$ 为 $-\xi$ 后得到公式。若两变换相同，则两分布在每个测试函数上配对相同，故相等。

若 $\widehat T$ 全方向快降，定义
$$
v(x)=(2\pi)^{-n}\int\widehat T(\xi)e^{ix\cdot\xi}\,d\xi.
$$
所有 $|\xi|^k|\widehat T(\xi)|$ 都可积，所以可逐阶传入导数，得到光滑函数。对测试函数用 Fubini，$\int v(x)\phi(x)\,dx$ 恰等于上面的配对公式，故 $T$ 由 $v$ 表示。在 $\operatorname{supp}T$ 外，每个足够小的开球上的所有测试配对为零；若连续的 $v$ 在此球中某点非零，可乘一个定相位的常数使其在一个更小球内实部严格为正，再用非负非零的测试函数积分，得到矛盾。故 $v$ 在支撑外为零，且紧支撑。反过来，$T$ 由紧支撑光滑函数表示时，命题 1.2 已经给出全方向快降。

**推论 4.7（多乘一扇窗变成频率卷积）。** 若 $a\in C_c^\infty(\mathbb R^n)$、$T$ 紧支撑，则
$$
\widehat{aT}(\xi)
=(2\pi)^{-n}\int_{\mathbb R^n}\widehat a(\xi-\eta)\widehat T(\eta)\,d\eta .
$$

**证明。** 对测试函数 $\phi(x)=a(x)e^{-ix\cdot\xi}$ 使用定理 4.6，注意 $\widehat\phi(-\eta)=\widehat a(\xi-\eta)$。由于 $\widehat a$ 快降而 $\widehat T$ 多项式有界，对每个固定 $\xi$ 积分均绝对收敛。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（在支撑点取零不一定能消掉点导数）。** 对 $a\in C^\infty(\mathbb R^n)$、$p\in\mathbb R^n$，求 $aD_j\delta_p$ 及其 Fourier 变换。找一个 $a(p)=0$ 却使 $aD_j\delta_p\ne0$ 的例子，并说明何时该分布恰为零。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（紧支撑分布的磨光）。** 设 $T$ 为紧支撑分布，$\rho\in C_c^\infty(\mathbb R^n)$。证明 $v(x)=\langle T_y,\rho(x-y)\rangle$ 是紧支撑光滑函数，支撑包含于 $\operatorname{supp}T+\operatorname{supp}\rho$（两集合点之和构成的集合），且 $\widehat v=\widehat T\,\widehat\rho$。说明为什么此处可以把全空间的积分传到分布配对内。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（空间与频率不能同时紧支撑）。** 设 $T$ 紧支撑，且 $\widehat T$ 在某个有界闭球外为零。证明 $T=0$。可先由定理 4.6 将 $T$ 认成一个光滑函数，再对反演积分沿任一坐标方向作复变量延拓。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（分布收敛不等于频率上的全局一致收敛）。** 固定坐标单位向量 $e_j$，取实数 $h\ne0$，令 $T_h=(\delta_{h e_j}-\delta_0)/h$。证明 $T_h$ 当 $h\to0$ 时逐测试函数收敛于 $-D_j\delta_0$，并证明其 Fourier 变换在每个有界频率集上一致收敛于极限分布的变换，却没有全空间的一致收敛。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（衰减幂次读出有限阶光滑性）。** 设整数 $k\ge0$、$\varepsilon>0$，紧支撑分布 $T\in\mathcal D'(\mathbb R^n)$ 满足 $|\widehat T(\xi)|\le C(1+|\xi|)^{-n-k-\varepsilon}$。证明 $T$ 可由 $C^k$ 函数表示。再在一维对任意 $k$，用在原点附近恒等于 $1$ 的窗截断 $x_+^k$（$k=0$ 时指 $H(x)$），说明把衰减条件中的 $\varepsilon$ 去掉后结论可能失败。

</div>
