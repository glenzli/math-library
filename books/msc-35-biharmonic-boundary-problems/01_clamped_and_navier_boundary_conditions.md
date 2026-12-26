# 第一章　夹持和 Navier 边界怎样进入能量问题

让圆形薄片承受均匀载荷，边缘可以被夹紧，既不能离开原来的位置，也不能倾斜。若只规定边缘的位移和 Laplace 量，方程仍是同一个四阶方程，但圆心位移会改变。为了在求解以前识别这种差别，先把夹持条件放进能量空间，再把另一种边界拆成两次 Poisson 方程。最后用同一个圆盘上的两个多项式解，具体比较这两种固定方式。

## 1.1 夹持空间里二阶能量能控制哪些量

取有界开集 $\Omega\subset\mathbb R^2$，所有函数取实值。记 $\Delta=\partial_1^2+\partial_2^2$，$\Delta^2$ 为其复合。$H^m(\Omega)$ 由直到 $m$ 阶的弱导数均属于 $L^2(\Omega)$ 的函数组成。令 $H_0^m(\Omega)$ 为 $C_c^\infty(\Omega)$ 在 $H^m$ 中的闭包，本文取 $m=1,2$。对 $H^2$ 用范数

$$
\|u\|_{H^2}^2=\|u\|_2^2+\|\nabla u\|_2^2+\|D^2u\|_2^2,
\qquad
\|D^2u\|_2^2=\sum_{i,j=1}^2\|\partial_i\partial_j u\|_2^2 .
$$

$\|\cdot\|_2$ 指相应标量或向量在 $\Omega$ 上的 $L^2$ 范数。对边界光滑且足够光滑的函数，夹持条件是 $u=0$、$\partial_\nu u=0$，其中 $\nu$ 为外单位法向。弱夹持问题则在 $H_0^2(\Omega)$ 中定义，这样无需预先给任意开集上的边界值规定点态含义。

<a id="biharmonic-clamped-energy-equivalence"></a>

**引理 1.1（夹持能量与范数）。** 对每个 $u\in H_0^2(\Omega)$，

$$
\|\Delta u\|_2^2=\|D^2u\|_2^2,\qquad
\|u\|_{H^2}\le C_\Omega\|\Delta u\|_2,
\tag{1.1}
$$

其中 $C_\Omega$ 是只依赖于一个包含 $\Omega$ 的方框的有限常数。

**证明。** 先取 $u\in C_c^\infty(\Omega)$，把它零延拓到 $\mathbb R^2$。分部积分两次给出

$$
\int_\Omega \partial_1^2u\,\partial_2^2u
=-\int_\Omega \partial_1u\,\partial_1\partial_2^2u
=\int_\Omega (\partial_1\partial_2u)^2.
$$

展开 $(\Delta u)^2$ 后便得到第一个等式。再取 $R>0$ 使 $\overline\Omega\subset(-R,R)^2$。对于紧支撑的光滑 $w$，沿第一坐标积分 $w(x_1,x_2)=\int_{-R}^{x_1}\partial_1 w(s,x_2)\,ds$。用 Cauchy-Schwarz 再对方框积分，得 $\|w\|_2\le 2R\|\partial_1w\|_2$。对 $w=u,\partial_1u,\partial_2u$ 用此估计，可用 $\|D^2u\|_2$ 控制 $\|\nabla u\|_2$ 和 $\|u\|_2$。最后按 $H_0^2$ 的定义取极限，两个式子均保持。$\square$

在同一个方框里，把上面的一阶估计按 $H^1$ 闭包延伸，也给出 $\|w\|_2\le2R\|\nabla w\|_2$ 对 $w\in H_0^1(\Omega)$ 成立。

## 1.2 给定载荷后的两种弱问题

对 $f\in L^2(\Omega)$，弱夹持解定义为满足

$$
\int_\Omega \Delta u\,\Delta\phi=\int_\Omega f\phi
\qquad(\phi\in H_0^2(\Omega))
\tag{1.2}
$$

的 $u\in H_0^2(\Omega)$。取紧支撑试验函数就能看出，此式蕴含分布方程 $\Delta^2u=f$。

<a id="biharmonic-clamped-weak-existence"></a>

**定理 1.2（夹持弱解的存在唯一性）。** 对上述所有 $\Omega$ 和 $f$，式 (1.2) 有唯一解，并且

$$
\|\Delta u\|_2\le C_\Omega\|f\|_2,\qquad
\|u\|_{H^2}\le C_\Omega^2\|f\|_2.
$$

**证明。** 在 $H_0^2(\Omega)$ 上记

$$
\mathcal J(w)=\tfrac12\|\Delta w\|_2^2-\int_\Omega f w.
$$

由式 (1.1)，$\mathcal J(w)\ge\tfrac12\|\Delta w\|_2^2-C_\Omega\|f\|_2\|\Delta w\|_2$，故下界有限。设 $m=\inf\mathcal J$，取使 $\mathcal J(w_n)\to m$ 的序列。对任意 $w,z\in H_0^2(\Omega)$，展开二次型有

$$
\mathcal J(w)+\mathcal J(z)-2\mathcal J((w+z)/2)
=\tfrac14\|\Delta(w-z)\|_2^2.
$$

中点能量不低于 $m$，所以 $w_n$ 在 $\|\Delta\cdot\|_2$ 下是 Cauchy 序列。由 (1.1) 以及 $H_0^2$ 的完备性，得到 $H_0^2$ 中的极限 $u$，并且 $\mathcal J(u)=m$。对实参数 $\varepsilon$，在 $\mathcal J(u+\varepsilon\phi)$ 的最小值处求导便得到 (1.2)。两解相减取试验函数为差，能量恒等式与 (1.1) 迫使差为零。最后在 (1.2) 中取 $\phi=u$，用 Cauchy-Schwarz 及 (1.1) 得所述估计，$\|\Delta u\|_2=0$ 时直接成立。$\square$

另一组常用的经典边界条件是 Navier 条件 $u=0$、$\Delta u=0$。相应的弱问题可定义为寻找 $u,v\in H_0^1(\Omega)$，使 $-\Delta v=f$、$-\Delta u=v$ 都按弱 Poisson 方程成立。例如第一个方程意指 $\int_\Omega\nabla v\cdot\nabla\phi=\int_\Omega f\phi$ 对所有 $\phi\in H_0^1(\Omega)$ 成立。

<a id="biharmonic-navier-poisson-factorization"></a>

**命题 1.3（Navier 弱问题的两次 Poisson 分解）。** 对 $f\in L^2(\Omega)$，上述 $u,v$ 唯一存在。所得 $u$ 满足 $\Delta^2u=f$，且 $u$ 与 $-\Delta u$ 都在 $H_0^1(\Omega)$ 中。

**证明。** 对任意 $g\in L^2(\Omega)$，在 $H_0^1(\Omega)$ 上最小化 $\tfrac12\|\nabla w\|_2^2-\int_\Omega g w$。一阶 Poincaré 估计使这一泛函有下界，且使 $\|\nabla\cdot\|_2$ 成为等价范数。正如定理 1.2 的中点恒等式，将其中的 $\Delta$ 换成 $\nabla$ 后，最小化序列在 $H_0^1$ 中收敛，取一阶变分得唯一 Poisson 弱解。于是先用 $g=f$ 得到 $v$，再用 $g=v\in L^2(\Omega)$ 得到 $u$。两个分布方程相继代入可得 $\Delta^2 u=f$。$\square$

## 1.3 在圆盘上比较两种均布载荷解

以下令 $D=\{x\in\mathbb R^2:|x|<1\}$，$r=|x|$。对 $C^2(\overline D)$ 函数，若 $u=\partial_\nu u=0$ 在边界上成立，则 $u\in H_0^2(D)$。为看到这一点，沿边界内法向做 Taylor 估计，记边界距离为 $d=1-r$，可得 $u=O(d^2)$，$\nabla u=O(d)$，其中切向导数也在边界为零，因为边界值恒为零。乘一个在 $d\le\varepsilon$ 为零、在 $d\ge2\varepsilon$ 为一的光滑径向截断。它的一、二阶导数分别有界于常数乘 $\varepsilon^{-1},\varepsilon^{-2}$。用乘积法则可知截断前后的二阶导差在厚 $2\varepsilon$ 的环带上统一有界，低阶导差也有界。因此截断函数在 $H^2$ 中趋于 $u$。每个截断函数再以光滑卷积核逼近，因其支撑远离边界且二阶导连续，这个逼近也在 $H^2$ 中成立。类似地，若一个 $C^1(\overline D)$ 函数在边界为零，利用 $u=O(d)$ 和一阶截断估计，得到它属于 $H_0^1(D)$。

设均匀载荷 $f=1$。用 $\Delta r^2=4$、$\Delta r^4=16r^2$，可以直接核对两式

$$
u_{\mathrm C}(r)=\frac{(1-r^2)^2}{64},\qquad
u_{\mathrm N}(r)=\frac{r^4-4r^2+3}{64}
$$

都满足 $\Delta^2u=1$。前者在 $r=1$ 处位移和径向导数均为零，属于 $H_0^2(D)$。后者在 $r=1$ 位移为零，且 $\Delta u_{\mathrm N}=(r^2-1)/4$ 在该处为零，故 $u_{\mathrm N}$ 和 $-\Delta u_{\mathrm N}$ 都属于 $H_0^1(D)$。对紧支撑试验函数分部积分，再取闭包，验证它们确是前面两种弱问题的解。两种边界下圆心的位移分别为 $1/64$ 和 $3/64$。相反，若只规定 $u|_{\partial D}=0$，可以把无载荷解 $1-r^2$ 任意加到任一个解上，因此这一条边界条件无法决定解。

## 习题

<div data-mb-exercise="biharmonic-01-explicit-coercivity">

**1.1** 假设 $\overline\Omega\subset(-R,R)^2$。把引理 1.1 的证明写成明确的常数估计，证明可以取 $C_\Omega=(1+4R^2+16R^4)^{1/2}$。

</div>

<div data-mb-exercise="biharmonic-01-weak-reciprocity">

**1.2** 若 $u_f,u_g$ 分别为载荷 $f,g\in L^2(\Omega)$ 的夹持弱解，证明 $\int_\Omega f u_g=\int_\Omega g u_f$。若 $f=g$，把该量写成一个非负能量。

</div>

<div data-mb-exercise="biharmonic-01-uniform-load-states">

**1.3** 对圆盘的均匀载荷，逐式计算 $u_{\mathrm C}'(1)$、$u_{\mathrm N}'(1)$、$\Delta u_{\mathrm C}(1)$、$\Delta u_{\mathrm N}(1)$，明确两类解各保留哪一组第二边界数据。

</div>

<div data-mb-exercise="biharmonic-01-one-boundary-nonunique">

**1.4** 在单位圆盘上证明只要求 $\Delta^2u=0$ 和 $u|_{\partial D}=0$ 时，$c(1-r^2)$ 对每个 $c\in\mathbb R$ 都是解。再分别加夹持条件和 Navier 条件，判断这族中哪些函数还能使用。

</div>

<div data-mb-exercise="biharmonic-01-radial-forcing">

**1.5** 在单位圆盘取载荷 $f(r)=r^2$。利用 $\Delta r^{2k}=4k^2 r^{2k-2}$ 求形为 $A r^6+B r^2+C$ 的夹持解与 Navier 解，并比较两者圆心值。

</div>
