# 第一章　球面平均怎样辨认点源

把单位质量均匀铺在一张球壳上，球外的读数可以用一个球心点源复现。把探针推进球壳内部，读数却在整个空腔中保持常值。要同时得到这两个结果，必须知道点源的通量如何归一化，以及调和函数为何在中心取到球面平均。本章用同一个平均公式处理未碰到源、穿过源和源恰在球面上三种位置，并由薄球壳算出均匀实球的位势。

## 1.1 逐点调和与经过原点的通量

固定整数 $d\ge 3$，在 $\mathbb R^d$ 上使用标准欧氏范数 $|\cdot|$ 和 $\Delta=\sum_{i=1}^d\partial_i^2$。记 $B(a,r)=\{x:|x-a|<r\}$、$S(a,r)=\{x:|x-a|=r\}$，其中 $r>0$。令 $\omega_{d-1}$ 为 $S(0,1)$ 的表面积，$c_d=((d-2)\omega_{d-1})^{-1}$。定义牛顿核

$$
\Phi(x)=c_d|x|^{2-d}\quad(x\ne 0),\qquad \Phi(0)=+\infty.
$$

一个径向函数 $h(|x|)$ 在 $r=|x|>0$ 处的 Laplace 算子为 $h''(r)+(d-1)h'(r)/r$。这是对 $\partial_i[h(|x|)]=h'(r)x_i/r$ 再求导后求和所得。取 $h(r)=c_dr^{2-d}$，得 $\Delta\Phi=0$ 于 $\mathbb R^d\setminus\{0\}$，并且 $-h'(r)=\omega_{d-1}^{-1}r^{1-d}$。乘以 $\omega_{d-1}r^{d-1}$ 后，球面上的负径向通量恒为一。

核在原点取无穷大，仍可用体积积分检验它。由极坐标，$\int_{B(0,r)}\Phi(x)\,dx=c_d\omega_{d-1}r^2/2$。这使 $\Phi$ 成为局部可积函数。以下用 $C_c^\infty(\mathbb R^d)$ 表示实值光滑紧支函数，并把 $-\Delta v=\mu$ 的分布意义定义为 $\int v(-\Delta\psi)\,dx=\int\psi\,d\mu$ 对每个这样的 $\psi$ 成立。

**定理 1.1（单位点源）。** 牛顿核满足 $-\Delta\Phi=\delta_0$，其中 $\delta_0$ 是原点的单位点质量。

**证明。** 给定 $\psi$，取外半径 $L$ 使 $\psi$ 在 $S(0,L)$ 的邻域恒零。在 $\varepsilon<|x|<L$ 对 $\psi\nabla\Phi-\Phi\nabla\psi$ 用散度公式。外球面无贡献，内球面的外法向指向原点，故

$$
\int_{\varepsilon<|x|<L}\Phi(-\Delta\psi)\,dx
=\int_{S(0,\varepsilon)}\psi\frac{dS}{\omega_{d-1}\varepsilon^{d-1}}
  -\Phi(\varepsilon e_1)\int_{S(0,\varepsilon)}\partial_n\psi\,dS .
$$

第一项是 $\psi$ 的球面平均，随 $\varepsilon\downarrow0$ 趋于 $\psi(0)$。第二项绝对值至多 $c_d\omega_{d-1}\varepsilon\sup|\nabla\psi|$。被挖去的球内体积积分绝对值由 $\sup|\Delta\psi|\int_{B(0,\varepsilon)}\Phi\,dx$ 控制，趋于零。于是得到所需分布等式。$\square$

若把穿孔空间上的等式 $\Delta\Phi=0$ 直接延伸到全空间，就会丢掉单位点质量。例如取一个在原点邻域恒等于一的测试函数，定理左边的结果为一。点源的贡献集中在小球面内法向通量的极限上。

## 1.2 把测试球移到不同位置

记 $\sigma_{a,r}$ 为 $S(a,r)$ 上归一化到总质量一的表面积测度，$\sigma_r=\sigma_{0,r}$。对 $u\in C^2(\Omega)$，其中 $\Omega\subseteq\mathbb R^d$ 开，令 $M_ru(a)=\int u\,d\sigma_{a,r}$，适用于 $\overline{B(a,r)}\subseteq\Omega$。在单位球面写 $u(a+r\theta)$ 后对 $r$ 求导，得到

$$
\frac{d}{dr}M_ru(a)
=\frac{1}{\omega_{d-1}r^{d-1}}\int_{S(a,r)}\partial_nu\,dS
=\frac{1}{\omega_{d-1}r^{d-1}}\int_{B(a,r)}\Delta u\,dx.
$$

第一步因 $\nabla u$ 在对应闭球邻域连续而可在积分内求导，第二步用散度公式。若 $\Delta u=0$，右端恒零，且 $M_ru(a)\to u(a)$ 当 $r\downarrow0$。所以调和函数等于它的球面平均。

**定理 1.2（牛顿球壳公式）。** 对任意 $a,y\in\mathbb R^d$ 及 $r>0$，有

$$
\int_{S(a,r)}\Phi(x-y)\,d\sigma_{a,r}(x)
=c_d\max\{r,|a-y|\}^{2-d}.
$$

**证明。** 平移使 $a=0$。若 $|y|>r$，函数 $x\mapsto\Phi(x-y)$ 在 $\overline{B(0,r)}$ 的邻域调和，平均等于 $\Phi(-y)$。若 $|y|<r$，球面平均作为 $y$ 的函数在 $B(0,r)$ 内调和。确实，在任何距离球面为正的紧子球内，核和其一、二阶导数一致有界，可以逐项积分。球面平均对旋转不变。对任何 $0<s<r$ 再用中心为原点、半径为 $s$ 的球面平均，便知这个径向调和函数在半径 $s$ 处等于其原点值 $c_dr^{2-d}$。

为处理 $|y|=r$，旋转后取 $y=se_1$，其中 $e_1$ 为第一坐标单位向量。对 $s\in[r/2,3r/2]$ 与 $\theta\in S(0,1)$，

$$
|r\theta-se_1|^2=(r-s)^2+rs|\theta-e_1|^2\ge \tfrac12r^2|\theta-e_1|^2.
$$

因此被积函数受常数倍 $|\theta-e_1|^{2-d}$ 控制。这在球面上可积，因为与 $e_1$ 夹角为 $t$ 处的面积因子与 $\sin^{d-2}(t)$ 成正比，而 $|\theta-e_1|=2\sin(t/2)$，两者的乘积在 $t\downarrow0$ 时有界。除去面积为零的 $e_1$，核对 $s$ 连续。控制收敛给出 $s=r$ 处的值，等于内外两条公式的共同极限。$\square$

取 $y$ 为观察点，便得到单位球壳的位势：在闭球上始终等于 $c_dr^{2-d}$，在球外则等于球心点源的位势。球面上的可积性是这个等势结论的一部分，也将在第二章保证球壳本身具有有限能量。

## 1.3 把点源叠加成有限测度

设 $\mu$ 是 $\mathbb R^d$ 上有限、非负、紧支的 Borel 测度。定义它的牛顿位势

$$
U_\mu(x)=\int_{\mathbb R^d}\Phi(x-y)\,d\mu(y)\in[0,+\infty].
$$

该积分也允许 $\mu=0$，此时 $U_0=0$。对任意正整数 $m$，将核截断为 $\min(\Phi,m)$ 后得到有限连续的位势，由控制收敛可逐点变动 $x$。又由单调收敛，$U_\mu$ 是这些连续函数的逐点上确界，因而下半连续。

**命题 1.3（源方程与球面读数）。** 位势 $U_\mu$ 局部可积，在 $\mathbb R^d\setminus\operatorname{supp}\mu$ 上光滑且调和，并满足分布等式 $-\Delta U_\mu=\mu$。对每个 $a\in\mathbb R^d$ 及 $r>0$，平均值是有限数，且满足

$$
\int U_\mu\,d\sigma_{a,r}
=c_d\int \max\{r,|a-y|\}^{2-d}\,d\mu(y)
\le U_\mu(a).
$$

**证明。** 对任意紧集 $A\subset\mathbb R^d$，先将积分 $\int_A\Phi(x-y)\,dx$ 按 $|x-y|<1$ 和 $|x-y|\ge 1$ 拆开。近项至多 $\int_{B(0,1)}\Phi\,dx$，远项至多 $c_d$ 乘 $A$ 的 Lebesgue 测度，故界与 $y$ 无关。Tonelli 定理于是给出 $U_\mu$ 在 $A$ 上的可积性。若 $A$ 是支集补集中的紧邻域，核在 $A$ 与源支集之间距离为正的范围上有各阶有界导数，可将各阶微分移入积分，得到光滑性与调和性。零测度的位势恒为零，也满足结论。

对测试函数 $\psi$，前述局部可积估计乘以 $\sup|\Delta\psi|$ 即可用 Fubini 定理，再由定理 1.1 的平移版本得到

$$
\int U_\mu(x)(-\Delta\psi(x))\,dx
=\int \left(\int\Phi(x-y)(-\Delta\psi(x))\,dx\right)d\mu(y)
=\int\psi(y)\,d\mu(y).
$$

球面平均先用 Tonelli 定理再用定理 1.2，得到右边的积分表达式。被积函数至多 $c_dr^{2-d}$，故平均有限。又逐点有 $c_d\max(r,|a-y|)^{2-d}\le\Phi(a-y)$，因而得到不等式。$\square$

源在球内有正质量且中心值有限时，不等式严格。若源含有中心原子，中心值就是 $+\infty$，而任意正半径的球面读数仍有限。这个例子区分了位势的逐点值与它作为局部可积函数时的分布作用。

## 1.4 均匀实球的内外读数

令 $\mu_R$ 为 $B(0,R)$ 内均匀的概率测度，其中 $R>0$。极坐标把它分解为半径 $s$ 的单位球壳 $\sigma_s$，径向概率密度为 $d\,s^{d-1}/R^d$。写 $r=|x|$。对 $r\ge R$，对每一个球壳都取外场，得到 $U_{\mu_R}(x)=c_dr^{2-d}$。对 $0<r<R$，内侧球壳贡献 $c_dr^{2-d}$，外侧球壳贡献 $c_ds^{2-d}$。于是

$$
U_{\mu_R}(x)
=\frac{c_dd}{R^d}\left(r^{2-d}\int_0^r s^{d-1}\,ds+\int_r^R s\,ds\right)
=\frac{c_d}{2R^d}\bigl(dR^2-(d-2)r^2\bigr).
$$

在 $r=0$ 处直接积分各球壳的中心值，也得到同一多项式的值 $c_ddR^{2-d}/2$。在 $r=R$ 处，内外公式取同一个值 $c_dR^{2-d}$。均匀实球的中心读数是球面读数的 $d/2$ 倍。球壳在整个闭球上的读数则始终等于其球面值。第二章将用这个常值辨认球上的能量最小者。

## 习题

<div data-mb-exercise="newton-01-translated-source">

**1.1　偏离原点的点源。** 设 $d=3$、$b\in\mathbb R^3$、$m>0$。求 $U_{m\delta_b}$ 的逐点表达式和从 $S(b,r)$ 向外的负法向通量。用换元核对它在分布意义下的源。

</div>

<div data-mb-exercise="newton-01-crossing-source-means">

**1.2　球面扫过偏心源。** 在 $\mathbb R^3$ 中取 $\mu=\delta_{e_1}+2\delta_{3e_1}$。求以原点为中心、半径 $r>0$ 的球面平均，分段写出，并判断在哪些 $r$ 上它等于中心值 $U_\mu(0)$。

</div>

<div data-mb-exercise="newton-01-two-shells">

**1.3　两张同心球壳。** 在 $\mathbb R^3$ 取 $\mu=\frac13\sigma_1+\frac23\sigma_2$。写出以 $r=|x|$ 表示的位势，验证它在两张球面上连续，并求由小到大穿过每张球面时径向导数的跳量。

</div>

<div data-mb-exercise="newton-01-volume-ball">

**1.4　均匀实球的接口。** 对均匀的球内概率测度 $\mu_R$，核对两侧的径向一阶导数在 $r=R$ 处相等。直接计算 $r<R$、$r>R$ 上的 $-\Delta U_{\mu_R}$，再用分部积分说明为什么球面上没有额外的源测度。

</div>

<div data-mb-exercise="newton-01-collapsing-shell">

**1.5　缩成一点的球壳。** 令 $\varepsilon\downarrow0$。证明 $\sigma_\varepsilon$ 对有界连续测试函数弱收敛于 $\delta_0$，且在任意与原点距离为正的集合上，$U_{\sigma_\varepsilon}$ 最终等于 $\Phi$。求 $\Phi-U_{\sigma_\varepsilon}$ 的全空间 $L^1$ 范数（按几乎处处的值计算），并说明中心位势的行为。

</div>
