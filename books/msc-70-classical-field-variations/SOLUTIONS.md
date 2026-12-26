# 习题解答

## 第一章

<div data-mb-solution="wave-with-variable-spatial-coefficient-answer" data-mb-for="wave-with-variable-spatial-coefficient">

**1.1　介质系数随位置变化。** 对场值的偏导为 $-V'(\phi)$，对两个导数槽位的偏导分别为 $\phi_t$、$-a(x^1)\partial_1\phi$。因此在壳方程是

$$
\phi_{tt}-\partial_1(a\,\partial_1\phi)+V'(\phi)=0,
\qquad
\partial_1(a\,\partial_1\phi)=a\,\partial_1^2\phi+a'\partial_1\phi.
$$

空间微分是对已经代入 $x^1$ 的系数和场一起做的，所以多出含 $a'$ 的那项。

</div>

<div data-mb-solution="linearize-double-well-field-answer" data-mb-for="linearize-double-well-field">

**1.2　双阱势附近的小变分。** 场方程为 $\phi_{tt}-\Delta\phi+\lambda\phi(\phi^2-v^2)=0$。在常值场 $\phi_*$ 上，只有最后一项可能非零。其零点为 $0,v,-v$。取 $\phi=\phi_*+\epsilon h$，在 $\epsilon=0$ 求导，得到

$$
h_{tt}-\Delta h+\lambda(3\phi_*^2-v^2)h=0 .
$$

因此 $\phi_*=0$ 时线性项系数为 $-\lambda v^2$，在 $\phi_*=\pm v$ 时为 $2\lambda v^2$。

</div>

<div data-mb-solution="spatial-divergence-boundary-shift-answer" data-mb-for="spatial-divergence-boundary-shift">

**1.3　总散度在空间端点留下什么。** 链式法则给 $\widetilde L=\phi\partial_1\phi$。作用量差为

$$
\frac12\int_0^1\big[\phi(t,1)^2-\phi(t,0)^2\big]\,\mathrm dt.
$$

在变分曲线 $\phi_\epsilon=1+\epsilon x^1$ 上，两个端点的值是 $1+\epsilon,1$，故作用量差为 $\tfrac12((1+\epsilon)^2-1)=\epsilon+\epsilon^2/2$。原作用量的一阶变分为零，新作用量的一阶变分为 $1$。

</div>

<div data-mb-solution="dirichlet-standing-mode-frequency-answer" data-mb-for="dirichlet-standing-mode-frequency">

**1.4　固定弦的驻波。** 对题中乘积求两次时间导数，得 $-\omega^2\phi$；求两次空间导数，得 $-(n\pi/\ell)^2\phi$。代回 (1.7)，因为这个场并非恒零，有

$$
\omega=\sqrt{(n\pi/\ell)^2+m^2}.
$$

在 $x^1=0,\ell$，正弦因子分别取 $\sin 0$ 与 $\sin(n\pi)$，均为零。于是它满足这两个固定端点的场值要求。

</div>

<div data-mb-solution="natural-spatial-neumann-boundary-answer" data-mb-for="natural-spatial-neumann-boundary">

**1.5　允许端点自由变化。** 因为已经在壳，(1.3) 积分后只剩边界项。时间端面处 $h=0$，剩下

$$
\delta S_U[\phi](h)
=\int_0^T\big(\partial_1\phi(t,0)h(t,0)
-\partial_1\phi(t,\ell)h(t,\ell)\big)\,\mathrm dt.
$$

两端的空间导数都为零时，该一阶变分立即为零。反过来，取 $h=\chi(t)(1-x^1/\ell)$，其中 $\chi\in C_c^\infty((0,T))$，只测试左端。由连续性和局部非负试探函数，可知 $\partial_1\phi(t,0)=0$ 对每个 $0<t<T$ 成立。再取 $h=\chi(t)x^1/\ell$ 测试右端，得到 $\partial_1\phi(t,\ell)=0$。所以两个条件合在一起也为必要条件。

</div>

## 第二章

<div data-mb-solution="constant-field-shift-current-answer" data-mb-for="constant-field-shift-current">

**2.1　给场值加上同一个常数。** 无质量密度仅依赖场的导数，故常量平移使 $L$ 不变。由于 $\xi=0$、$Q=1$、$B=0$，(2.4) 给出 $j^\mu=\pi^\mu=\partial^\mu\phi$。对任意场其散度为 $\Box\phi=-\mathcal E_L(\phi)$，在无质量方程上为零。若加入 $-V(\phi)$，新的方程为 $\Box\phi+V'(\phi)=0$。同一个流在新方程上有 $\partial_\mu j^\mu=-V'(\phi)$，只有当该项在所论区域上为零时才局部守恒。

</div>

<div data-mb-solution="quasisymmetry-boundary-current-cancellation-answer" data-mb-for="quasisymmetry-boundary-current-cancellation">

**2.2　边界项也会参与计算。** 设新密度为

$$
\widetilde L=L+\alpha'(t)\phi+\alpha(t)\phi_t .
$$

常量平移保持场导数，故一阶密度变化为 $\alpha'(t)=\partial_t\alpha(t)$。可取 $B^0=\alpha(t)$、$B^i=0$。新密度的 $\widetilde\pi^0=\phi_t+\alpha(t)$、$\widetilde\pi^i=-\partial_i\phi$。将 $\xi=0$、$Q=1$ 和上述 $B$ 代入 (2.4)，得到

$$
j^0=\phi_t,\qquad j^i=-\partial_i\phi.
$$

故减去 $B$ 抵消了 $\widetilde\pi^0$ 中多出的 $\alpha(t)$。若单取 $\widetilde\pi$ 为流，它在壳的散度为 $\alpha'(t)$。

</div>

<div data-mb-solution="internal-charge-and-energy-for-plane-wave-answer" data-mb-for="internal-charge-and-energy-for-plane-wave">

**2.3　同一个波的两种密度。** 对两个场，(2.6) 的时间分量给

$$
T^0{}_0=\frac12(u_t^2+v_t^2)+\frac12(|\nabla u|^2+|\nabla v|^2)
+\frac12 m^2(u^2+v^2).
$$

分别代入圆形的两个分量，得到 $u_t^2+v_t^2=A_0^2\omega^2$、$|\nabla u|^2+|\nabla v|^2=A_0^2|\mathbf k|^2$ 和 $u^2+v^2=A_0^2$。利用色散式，得到 $T^0{}_0=A_0^2\omega^2$。例 2.1 中 $j^0=A_0^2\omega$，故两种密度之比为 $\omega$。

</div>

<div data-mb-solution="off-shell-time-translation-residual-answer" data-mb-for="off-shell-time-translation-residual">

**2.4　直接核对一个离壳例子。** 写 $x=x^1$。对 $\phi=t^2 x$，有 $\phi_t=2tx$、$\phi_x=t^2$，所以

$$
T^0{}_0=2t^2x^2+\frac12 t^4,\qquad T^1{}_0=-2t^3x.
$$

求散度，得到 $(4tx^2+2t^3)-2t^3=4tx^2$。另一方面 $\mathcal E=-\phi_{tt}+\phi_{xx}=-2x$，故 $-\mathcal E\phi_t=4tx^2$。这验证了任意场上成立的等式，同时显示这个场的能流散度可非零。

</div>

<div data-mb-solution="spatially-varying-mass-breaks-translation-answer" data-mb-for="spatially-varying-mass-breaks-translation">

**2.5　时间方向和空间方向的差别。** $L$ 不显含 $t$，故 $\partial_0^{\mathrm{exp}}L=0$。固定场值和导数槽位求偏导，有 $\partial_i^{\mathrm{exp}}L=-\tfrac12(\partial_i b)\phi^2$。因此 (2.7) 给出在壳公式

$$
\partial_\mu T^\mu{}_0=0,\qquad
\partial_\mu T^\mu{}_i=\frac12(\partial_i b)\phi^2 .
$$

若 $b$ 在一个坐标方向上保持不变，该方向的散度项就恒为零；若 $\partial_i b$ 和 $\phi$ 在某点均非零，第 $i$ 个下标对应的流在该点有非零散度。

</div>

## 第三章

<div data-mb-solution="energy-of-periodic-standing-wave-answer" data-mb-for="energy-of-periodic-standing-wave">

**3.1　周期驻波的总能量。** 时间导数为 $-A_0\omega\sin(\omega t)\cos(kx^1)$，空间导数为 $-A_0 k\cos(\omega t)\sin(kx^1)$。由于 $n\ge1$，正弦平方和余弦平方在区间 $(0,\ell)$ 上各积分为 $\ell/2$。所以

$$
E_D(t)=\frac{A_0^2\ell}{4}\big(\omega^2\sin^2(\omega t)
+(k^2+m^2)\cos^2(\omega t)\big)
=\frac{A_0^2\ell\omega^2}{4}.
$$

频率关系让时间因子合成恒等于 $1$ 的三角恒等式。

</div>

<div data-mb-solution="robin-boundary-energy-answer" data-mb-for="robin-boundary-energy">

**3.2　Robin 边界的储能。** 因无体源，(3.3) 给出

$$
\frac{\mathrm d E_D}{\mathrm dt}
=\int_{\partial D}\phi_t\partial_n\phi\,\mathrm d\sigma
=-\int_{\partial D}\beta\phi\phi_t\,\mathrm d\sigma .
$$

由于 $\beta$ 不随时间变，右边是 $-\tfrac{\mathrm d}{\mathrm dt}\tfrac12\int_{\partial D}\beta\phi^2\,\mathrm d\sigma$。交换求导和边界积分由分片 $C^1$ 的有界边界与场的正则性保证。于是 $E_D+\tfrac12\int_{\partial D}\beta\phi^2\,\mathrm d\sigma$ 恒定，边界项的变化恰好补偿场能的变化。

</div>

<div data-mb-solution="constant-source-and-canonical-energy-answer" data-mb-for="constant-source-and-canonical-energy">

**3.3　无净通量时，源仍能做功。** 该场有 $\phi_{tt}=F_0$、$\Delta\phi=0$，满足方程。由 $\phi_t=F_0t$，

$$
E_D(t)=\tfrac12|D|F_0^2t^2,\qquad
\int_D F_0\phi_t\,\mathrm d\mathbf x=|D|F_0^2t .
$$

两者正好满足 (3.3)。含耦合的正则能量则是 $E_D(t)-\int_D F_0\phi\,\mathrm d\mathbf x=0$，在所有时刻都相同，因为两项在本例中恰好相消。

</div>

<div data-mb-solution="improvement-density-and-flux-shift-answer" data-mb-for="improvement-density-and-flux-shift">

**3.4　改进量怎样通过端点流动。** 从 $K^{10}=-t x^1$ 和 (3.4) 得密度增量 $\partial_1(tx^1)=t$，通量增量 $\partial_t(-tx^1)=-x^1$。增加的积分荷为 $\ell t$，其导数为 $\ell$。两端的外法向分别是 $-1$ 与 $1$，所以通量增量的净流入量是 $(-0)-(-\ell)=\ell$。点态上新增密度的时间导数 $1$ 与新增通量的空间散度 $-1$ 也恰相消。

</div>

<div data-mb-solution="internal-rotation-charge-with-robin-data-answer" data-mb-for="internal-rotation-charge-with-robin-data">

**3.5　内部旋转荷看见怎样的边界。** 对 (2.8) 的空间部分，升指标给 $\mathbf j=-u\nabla v+v\nabla u$。故

$$
\mathbf j\cdot n=-u\partial_n v+v\partial_n u=(\beta_v-\beta_u)uv.
$$

若 $Q_D=\int_D j^0\,\mathrm d\mathbf x$，在壳的局部守恒给出

$$
\frac{\mathrm d Q_D}{\mathrm dt}=\int_{\partial D}(\beta_u-\beta_v)uv\,\mathrm d\sigma.
$$

当边界上的两个系数逐点相等时，整个外向通量逐点为零，因而荷守恒。

</div>
