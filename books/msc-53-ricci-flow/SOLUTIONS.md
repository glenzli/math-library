# 习题解答

## 第一章

<div data-mb-solution="rf01-parabolic-scaling-solution" data-mb-for="rf01-parabolic-scaling">

**1.1　改变长度与时间的单位。** 令 $s=t/c$，新时间区间为 $0\le t<cT$。由于 $c$ 是正常数，$g_c$ 正定而且光滑。时间微分及命题 1.2 分别给出

$$
\partial_t g_c(t)=\partial_s g(s)=-2\operatorname{Ric}_{g(s)},\qquad
\operatorname{Ric}_{g_c(t)}=\operatorname{Ric}_{g(s)}.
$$

于是 $g_c$ 满足方程。命题 1.2 还给出 $R_{g_c(t)}=c^{-1}R_{g(s)}$。又因度量矩阵是 $n$ 阶的，$\sqrt{\det(cG)}=c^{n/2}\sqrt{\det G}$，所以 $d\mu_{g_c(t)}=c^{n/2}d\mu_{g(s)}$。在紧致 $M$ 上对该式积分，得到 $V_{g_c}(t)=c^{n/2}V_g(t/c)$。

</div>

<div data-mb-solution="rf01-product-evolution-solution" data-mb-for="rf01-product-evolution">

**1.2　乘积上的不同速度。** 在固定时刻，记球面坐标指标为 $i,j,k$，圆坐标为 $\theta$。度量矩阵的混合项为零，且球面块不依赖 $\theta$，圆块 $b$ 为常数。公式

$$
\Gamma^A_{BC}=\tfrac12 g^{AD}(\partial_Bg_{CD}+\partial_Cg_{BD}-\partial_Dg_{BC})
$$

由度量相容性和 $\Gamma^A_{BC}=\Gamma^A_{CB}$ 得到。代入分块矩阵，两个因子的导数只涉及本块内指标，所以凡包含球面指标和圆指标的联络系数都为零。全取圆指标时也因 $b$ 的空间导数为零而消失。由此 Ricci 缩并在球面块等于 $a g_S$ 单独的 Ricci 张量，在圆块和混合块为零。根据单位球的曲率和常倍定律，$\operatorname{Ric}_{a g_S}=g_S$，故 $a'=-2$、$b'=0$，从而

$$
g(t)=(a_0-2t)g_S\oplus b_0\,d\theta^2,\qquad 0\le t<a_0/2.
$$

面积和长度因子分别为 $4\pi(a_0-2t)$ 与 $2\pi\sqrt{b_0}$。分块行列式相乘，故体积为 $8\pi^2(a_0-2t)\sqrt{b_0}$。若是初始度量的常倍，由不会变化的圆块可知倍数必须为 $1$，再比较球面块得 $t=0$。因此任何正时间都给出不同方向以不同速率变化的例子。

</div>

<div data-mb-solution="rf01-flat-matrix-solutions-solution" data-mb-for="rf01-flat-matrix-solutions">

**1.3　非对角的平坦度量。** 实对称二阶矩阵正定等价于 $a>0$ 且 $ad-b^2>0$。例如将二次型写成 $a(x+by/a)^2+(d-b^2/a)y^2$ 即可验证。环面的平移坐标过渡只差常数，所以给定 $G(t)$ 确实定义全局光滑度量。在每个时刻，该坐标中所有空间导数均为零，因此联络系数和曲率均为零。流方程于是等价于 $a'=b'=d'=0$。反过来，任意满足正定性条件的常数三元组都定义一个固定解。其面积为积分常数密度 $\sqrt{ad-b^2}$ 在周期方形上的值 $4\pi^2\sqrt{ad-b^2}$。

</div>

<div data-mb-solution="rf01-tracefree-first-variation-solution" data-mb-for="rf01-tracefree-first-variation">

**1.4　初始体积导数为零。** 取 $g(t)=(1+t)dx^2+(1-t)dy^2$，其中 $|t|<1$。两个系数都为正。$t=0$ 时，$\partial_t g=dx^2-dy^2$ 对 $g(0)$ 取迹为 $1-1=0$，故命题 1.4 给出 $V'(0)=0$。直接计算 $V(t)=4\pi^2\sqrt{1-t^2}$，在任意 $0<|t|<1$ 时都小于 $V(0)$。此时各点的 Ricci 张量为零，因为度量在平移坐标中空间系数恒定。但是 $\partial_t g=dx^2-dy^2$ 从不为零，故这是一族用于检验体积变分的变度量，且不满足 Ricci 流方程。

</div>

<div data-mb-solution="rf01-volume-normalization-solution" data-mb-for="rf01-volume-normalization">

**1.5　将体积固定。** 定义 $\bar R_g=V(t)^{-1}\int_M R_g\,d\mu_g$。由体积变分和 $c=(V_*/V)^{2/n}$ 得到 $c'/c=-\frac{2}{n}V'/V=\frac{2}{n}\bar R_g$。同时 $c^{n/2}V=V_*$，$\tau'=c>0$。因此 $\tau$ 是可逆的时间参数，且

$$
\partial_\tau\widehat g=c^{-1}\partial_t(cg)
=-2\operatorname{Ric}_{\widehat g}+\frac{c'}{c^2}\widehat g.
$$

标量曲率和体积密度的缩放定律给出 $\bar R_{\widehat g}=V_*^{-1}\int_M R_{\widehat g}\,d\mu_{\widehat g}=c^{-1}\bar R_g$。故归一化方程为

$$
\partial_\tau\widehat g=-2\operatorname{Ric}_{\widehat g}+\frac2n\bar R_{\widehat g}\widehat g.
$$

对 $g(t)=(1-2\lambda t)g_0$，有 $V(t)=(1-2\lambda t)^{n/2}V(0)$。于是 $c(t)(1-2\lambda t)=(V_*/V(0))^{2/n}$，变换后的度量是整个新时间区间上的固定度量 $(V_*/V(0))^{2/n}g_0$。

</div>

## 第二章

<div data-mb-solution="rf02-flat-linearization-solution" data-mb-for="rf02-flat-linearization">

**2.1　平坦度量附近的一阶方程。** 此处 $K_h=0$，所以标量方程为 $u_t=e^{-2u}(u_{xx}+u_{yy})$。令 $u=\epsilon v$，对 $\epsilon$ 在零处取一阶项。左侧是一阶项 $v_t$，右侧的指数因子在零处为 $1$，而被乘的 Laplace 项在零处为 $0$，故一阶方程为 $v_t=v_{xx}+v_{yy}$。由于

$$
(\partial_{xx}+\partial_{yy})(\cos(kx)\cos(ly))=-(k^2+l^2)\cos(kx)\cos(ly),
$$

所求显式解为 $v(x,y,t)=e^{-(k^2+l^2)t}\cos(kx)\cos(ly)$。当 $k=l=0$ 时是恒定的空间模式，指数因子为 $1$，其振幅不变。

</div>

<div data-mb-solution="rf02-hyperbolic-expansion-solution" data-mb-for="rf02-hyperbolic-expansion">

**2.2　双曲半平面的扩张。** 相对于欧氏度量，$h=e^{2v}(dx^2+dy^2)$，其中 $v=-\log y$，故 $\Delta v=1/y^2$ 而 $e^{-2v}=y^2$。命题 2.2 给出 $K_h=-1$。二维使 $\operatorname{Ric}_h=-h$，故命题 1.3 给出 $g(t)=(1+2t)h$，对所有 $t\ge0$ 正定。用 $h$ 为参考时，$u=\frac12\log(1+2t)$，故二阶系数相对 $h^{-1}$ 的倍数为 $(1+2t)^{-1}$。在每个有限时间区间 $[0,T_0]$ 有正下界 $(1+2T_0)^{-1}$。它随 $t\to\infty$ 趋于零，因而全时段没有统一正下界。曲率变换与方程在半平面都是局部等式，此处无需对非紧流形的总体积积分。

</div>

<div data-mb-solution="rf02-torus-local-area-solution" data-mb-for="rf02-torus-local-area">

**2.3　总面积恒定，局部面积变化。** 由 $\Delta_h u_0=-\varepsilon\cos x$ 和 $K_h=0$，共形标量方程给出

$$
u_t\big|_{t=0}=-\varepsilon e^{-2\varepsilon\cos x}\cos x.
$$

因为 $dA_{g(t)}=e^{2u(t)}\,dx\wedge dy$，其初始导数为 $2e^{2u_0}u_t|_{t=0}\,dx\wedge dy=-2\varepsilon\cos x\,dx\wedge dy$。取整个周期方形积分，得到 $A'(0)=(-2\varepsilon)(2\pi)\int_0^{2\pi}\cos x\,dx=0$。密度在 $\varepsilon\cos x>0$ 处初始缩小，在 $\varepsilon\cos x<0$ 处初始增大。在 $\cos x=0$ 的两条经线上初始导数为零。这些现象与零总面积变化相容。

</div>

<div data-mb-solution="rf02-normalized-surface-solution" data-mb-for="rf02-normalized-surface">

**2.4　固定面积时的平衡态。** 练习 1.5 的归一化方程在二维化为 $\partial_\tau\widehat g=-2\operatorname{Ric}_{\widehat g}+\bar R_{\widehat g}\widehat g$。写 $\operatorname{Ric}_{\widehat g}=K_{\widehat g}\widehat g$，并记 $\bar K=A_*^{-1}\int_M K_{\widehat g}\,dA_{\widehat g}$，故 $\bar R_{\widehat g}=2\bar K$。代入 $\partial_\tau\widehat g=2w_\tau\widehat g$ 并约去度量得到

$$
w_\tau=-K_{\widehat g}+\bar K=e^{-2w}(\Delta_h w-K_h)+\frac{2\pi\chi(M)}{A_*},
$$

最后一项使用闭曲面的 Gauss–Bonnet 定理。若度量是平衡态，则 $w_\tau=0$，因而 $K_{\widehat g}$ 处处等于 $2\pi\chi(M)/A_*$。反过来，这一常曲率条件使标量方程右端处处为零，所以固定该度量即可得到平衡解。

</div>

<div data-mb-solution="rf02-curvature-reaction-diffusion-solution" data-mb-for="rf02-curvature-reaction-diffusion">

**2.5　曲率也满足扩散方程。** 令 $m_h=\sqrt{\det(h_{ij})}$，$m_g=e^{2u}m_h$。写 $\Delta_g f=\operatorname{div}_g(\nabla^g f)$，梯度的坐标分量为 $g^{ij}\partial_j f$，故

$$
\Delta_g f=\frac{1}{m_g}\partial_i(m_g g^{ij}\partial_j f)
=e^{-2u}\frac{1}{m_h}\partial_i(m_h h^{ij}\partial_j f)=e^{-2u}\Delta_h f.
$$

第二个等号用 $g^{ij}=e^{-2u}h^{ij}$ 抵消导数符号内的因子。现在记 $K=K_g$。由共形曲率公式和固定 $h$ 的光滑性，$\partial_t$ 与 $\Delta_h$ 可交换，因而

$$
\partial_t K=-2u_t K-e^{-2u}\Delta_h(u_t)=2K^2+\Delta_g K.
$$

这里代入了 Ricci 流条件 $u_t=-K$。在单位圆球的收缩解中，$K=(1-2t)^{-1}$ 只依赖时间，故 $\Delta_g K=0$。直接求导得到 $2(1-2t)^{-2}=2K^2$，与反应项一致。

</div>
