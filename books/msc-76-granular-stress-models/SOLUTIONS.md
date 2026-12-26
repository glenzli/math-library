# 习题解答

## 第一章　Mohr 圆与正压下的库仑屈服

<div data-mb-solution="granular-principal-stresses-critical-friction-proof" data-mb-for="granular-principal-stresses-critical-friction">

**练习 1.1 解。** $m=3,r=2$。在 $c=0$ 时，最低可行摩擦角满足 $\sin\phi=2/3$，因此 $\cos\phi=\sqrt5/3$，摩擦系数为 $\mu=\tan\phi=2/\sqrt5$。阈值方向上 $\cos(2\theta)=-2/3$、$|\sin(2\theta)|=\sqrt5/3$，故
$$
p_\nu=3+2(-2/3)=5/3,\qquad |\tau_\nu|=2\sqrt5/3.
$$
此时剪压比 $(2\sqrt5/3)/(5/3)=2/\sqrt5$，核对了饱和条件。

</div>

<div data-mb-solution="granular-offdiagonal-minimum-cohesion-proof" data-mb-for="granular-offdiagonal-minimum-cohesion">

**练习 1.2 解。** 特征多项式为 $(4-\sigma)(2-\sigma)-1$，根为 $3\pm\sqrt2$，都为正。故 $m=3,r=\sqrt2$。本例 $\sin\phi=1/\sqrt5$，而 $\sqrt2>3/\sqrt5$，所以 $c=0$ 时不满足。最小截距就是所有切面上 $|\tau_\nu|-\mu p_\nu$ 的最大值，即
$$
c_{\min}=\sqrt2\sqrt{1+(1/2)^2}-3/2
         =(\sqrt{10}-3)/2>0.
$$

</div>

<div data-mb-solution="granular-zero-confinement-ratio-proof" data-mb-for="granular-zero-confinement-ratio">

**练习 1.3 解。** 取 $\nu=(\cos\theta,\sin\theta)$、$t=(-\sin\theta,\cos\theta)$，则 $p_\nu=2\cos^2\theta$，$\tau_\nu=-2\sin\theta\cos\theta$。只要 $\cos\theta\ne0$，剪压比便是 $|\tan\theta|$。趋近于 $\pi/2$ 时仍可每次选 $p_\nu>0$，而此比值无界，所以任何有限 $\mu$ 都不足。改变的假设是最小主应力从严格正值降为零，因而不再有统一的正夹持压力。

</div>

<div data-mb-solution="granular-cohesive-stress-scaling-proof" data-mb-for="granular-cohesive-stress-scaling">

**练习 1.4 解。** 此时 $m=3\lambda$、$r=2\lambda$。所有切面上 $|\tau_\nu|-\mu p_\nu$ 的最大值是
$$
(2\lambda)\frac{\sqrt5}{2}-\frac{3\lambda}{2}
=\lambda(\sqrt5-3/2).
$$
该值至多等于 $1/2$，故可行范围为 $0<\lambda\le1/(2\sqrt5-3)$。取上端时最大值恰为 $c$，达到屈服。严格小于上端时所有方向均留有余量。

</div>

<div data-mb-solution="granular-slope-lateral-stress-range-proof" data-mb-for="granular-slope-lateral-stress-range">

**练习 1.5 解。** 忽略正因子 $z\cos\alpha$ 后，严格正压要求 $K>t^2=1/16$，此时 $m=(K+1)/2$、$r=\sqrt{(K-1)^2+1/4}/2$。干颗粒判据给
$$
\frac{\sqrt{(K-1)^2+1/4}}{K+1}\le\frac1{\sqrt5}.
$$
两边非负，可以平方化为 $16K^2-48K+21\le0$，亦即 $16(K-3/2)^2\le15$。所以
$$
\frac32-\frac{\sqrt{15}}4\le K\le\frac32+\frac{\sqrt{15}}4 .
$$
下端大于 $1/2$，从而整个区间自动满足 $K>1/16$。两个端点恰达到屈服，$K=1$ 在区间内，$K=3$ 在区间外。

</div>

## 第二章　Janssen 平衡与部分摩擦动员

<div data-mb-solution="granular-janssen-surcharge-balance-proof" data-mb-for="granular-janssen-surcharge-balance">

**练习 2.1 解。** 饱和压强为 $w/\lambda=2$，剖面 $p(z)=2+\mathrm e^{-2z}$ 从顶面值 $3$ 向下减小。由于 $\mathrm e^{-2h}=1/2$，底面压强为 $5/2$，所以 $F_b=2(5/2)=5$。顶面力为 $F_0=6$，自重 $W=2\cdot4\cdot(\log2)/2=4\log2$。故侧边承担 $F_w=F_0+W-F_b=1+4\log2$。

</div>

<div data-mb-solution="granular-janssen-order-of-limits-proof" data-mb-for="granular-janssen-order-of-limits">

**练习 2.2 解。** $p(h)=w(1-\mathrm e^{-\lambda h})/\lambda$。固定 $h$ 对指数项作 Taylor 展开，得
$$
p(h)=wh-\tfrac12 w\lambda h^2+O(\lambda^2).
$$
若先对固定 $\lambda>0$ 令 $h\to\infty$，$p(h)$ 趋于有限的 $w/\lambda$，故 $p(h)/h\to0$，再令 $\lambda\downarrow0$ 仍为零。若先令 $\lambda\downarrow0$，则在每个固定 $h$ 上 $p(h)/h\to w$，再令 $h\to\infty$ 仍为 $w$。所以这两个迭代极限不同。

</div>

<div data-mb-solution="granular-janssen-depth-delayed-friction-proof" data-mb-for="granular-janssen-depth-delayed-friction">

**练习 2.3 解。** 第一段没有侧摩擦，方程 $p'=1$ 及 $p(0)=0$ 给 $p(z)=z$，从而 $p(2)=2$。第二段满足 $p'+p=1$，以 $p(2)=2$ 为初值，给
$$
p(z)=1+\mathrm e^{-(z-2)}\qquad(z\ge2).
$$
两段在 $z=2$ 连续，压强先增加到 $2$，后从 $2$ 减小并趋于 $1$。摩擦动员的跳变允许压力导数在过渡处跳变。

</div>

<div data-mb-solution="granular-janssen-partial-mobilization-comparison-proof" data-mb-for="granular-janssen-partial-mobilization-comparison">

**练习 2.4 解。** 记部分动员解为 $p_\zeta$，取 $M(z)=\lambda\int_0^z\zeta(s)\,ds$。积分因子给
$$
p_\zeta(z)=\mathrm e^{-M(z)}\left(p_0+w\int_0^z\mathrm e^{M(s)}\,ds\right)\ge0.
$$
令 $u=p_\zeta-p_1$，其中 $p_1$ 为全动员解，二式相减可写为 $u'+\lambda u=\lambda(1-\zeta)p_\zeta$、$u(0)=0$。右端非负，由积分因子解得
$$
u(z)=\int_0^z\mathrm e^{-\lambda(z-s)}\lambda(1-\zeta(s))p_\zeta(s)\,ds\ge0.
$$
所以部分动员的压力不低于全动员压力。$\lambda=0$ 时两者自然相等。

</div>

<div data-mb-solution="granular-janssen-linear-depth-asymptotic-proof" data-mb-for="granular-janssen-linear-depth-asymptotic">

**练习 2.5 解。** 用积分因子 $(1+z)^2$ 得
$$
p(z)=(1+z)^{-2}\int_0^z3(1+s)^2\,ds=(1+z)-(1+z)^{-2}.
$$
因此 $p(h)/h\to1$。顶面不加压，力平衡给 $F_w/W=1-p(h)/(wh)$，所以部分动员时该比例趋于 $1-1/3=2/3$。全动员时 $p(h)\to w/\lambda=3/2$，故 $p(h)/h\to0$、$F_w/W\to1$。两者都遵守相同的力平衡，差别来自沿深度的侧壁摩擦动员程度。

</div>
