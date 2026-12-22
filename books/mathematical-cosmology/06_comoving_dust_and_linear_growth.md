# 第六章　共动尘埃与密度扰动的线性增长

把空间中两块一样大的区域随着宇宙一起放大，里面的平均物质密度都会下降。若其中一块原本只比平均值密一点，引力会不会让它越来越突出？直接比较两个时刻的绝对密度，可能看不出这个趋势。要追踪的是相对于同一时刻背景的密度差，以及物质向这块区域汇集的速度。膨胀和引力会同时出现在它们的方程里。

## 6.1 从绝对密度改为相对密度

沿用第三章的平直膨胀背景，宇宙时间为 $t$，$a(t)>0$，$H=\dot a/a>0$。以 $a$ 无量纲、$\mathbf x$ 为共动坐标，实物理位置为 $\mathbf r=a(t)\mathbf x$。以下用 $\overline\mu(t)=\overline\rho_{\mathrm m}(t)/c^2$ 表示尘埃的**质量密度**；第三章的 $\overline\rho_{\mathrm m}$ 是能量密度。尘埃指忽略压强的非相对论物质。对于位置和时间相关的质量密度 $\mu$，定义
$$
\delta(t,\mathbf x)=\frac{\mu(t,\mathbf x)-\overline\mu(t)}{\overline\mu(t)},\qquad
\mathbf v=H\mathbf r+\mathbf u,\qquad \mathbf u=a\dot{\mathbf x}\ \text{沿流体质点}.
$$
这里 $\mathbf u(t,\mathbf x)$ 是扣除 Hubble 流后的物理速度，并非共动坐标速度。所有空间梯度和散度以下均在 $\mathbf x$ 中计算；场的 $\partial_t$ 固定 $\mathbf x$。取平坦周期盒，规定 $\delta$ 空间均值为零，把整体密度归入背景；引力扰动势 $\phi$ 的均值取零来固定任意加法常数。

**物理输入（牛顿近似）。** 物质满足质量守恒与无压速度方程，并假定去掉背景后，引力加速度的余项是 $-\nabla\phi/a$，且 $\Delta\phi=4\pi G a^2\overline\mu\delta$。最后一式是只为密度偏差求势的共动 Poisson 方程；不对均匀背景密度在周期盒里求势。模型用于弱引力、非相对论物质、单值流速以及比 Hubble 长度小的尺度；它不是相对论扰动方程，不应越过这些条件解释实际大尺度宇宙。可与 [David Tong 的 Cosmology 讲义 §3.1.3](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S3.html) 对照。

先看质量守恒。对每个固定共动盒子，物理体元是 $a^3\,d^3\mathbf x$，穿过盒面的是相对于盒面的速度 $\mathbf u$，物理面积元乘 $a^2$。将流出量化为散度，得到 $\partial_t(a^3\mu)+a^2\nabla\cdot(\mu\mathbf u)=0$。由背景 $a^3\overline\mu$ 恒定，
$$
\partial_t\delta+\frac1a\nabla\cdot((1+\delta)\mathbf u)=0. \tag{6.1}
$$
沿流体质点，$\ddot{\mathbf r}=(\ddot a/a)\mathbf r+H\mathbf u+
(\partial_t+(\mathbf u/a)\cdot\nabla)\mathbf u$。扣除模型的背景加速度 $(\ddot a/a)\mathbf r$，则
$$
\partial_t\mathbf u+H\mathbf u+\tfrac1a(\mathbf u\cdot\nabla)\mathbf u
=-\tfrac1a\nabla\phi,\qquad
\Delta\phi=4\pi G a^2\overline\mu\delta. \tag{6.2}
$$
对 (6.1) 取盒中平均，散度积分为零，所以初始的零均值在演化中保持。尺度膨胀的影响还留在 (6.2) 的 $H\mathbf u$ 中；不能因为减去了背景速度就把这一项也删掉。

## 6.2 膨胀为何留下两个 Hubble 因子

**命题 6.1（线性密度方程）。** 围绕 $(\delta,\mathbf u,\phi)=(0,0,0)$ 取 (6.1)–(6.2) 的一阶项，得到
$$
\partial_t\delta=-a^{-1}\nabla\cdot\mathbf u,\qquad
\partial_t\mathbf u+H\mathbf u=-a^{-1}\nabla\phi,\qquad
\Delta\phi=4\pi G a^2\overline\mu\delta.
$$
每个非零共动波矢 $\mathbf k$ 的密度系数 $D(t)$ 满足
$$
\ddot D+2H\dot D-4\pi G\overline\mu D=0. \tag{6.3}
$$

**证明。** 把三个未知量同时乘以小参数，并取一次系数，移除含 $\delta\mathbf u$ 和 $\mathbf u\cdot\nabla\mathbf u$ 的项。对 $\partial_t\delta=-a^{-1}\nabla\cdot\mathbf u$ 再求导，一份 $H$ 来自 $a^{-1}$ 的导数，另一份来自动量方程中的 $-H\mathbf u$。具体地，
$$
\partial_t^2\delta
=2H a^{-1}\nabla\cdot\mathbf u+a^{-2}\Delta\phi
=-2H\partial_t\delta+4\pi G\overline\mu\delta.
$$
在边长为 $L>0$ 的周期盒中，波矢是 $2\pi\mathbf n/L$，$\mathbf n\in\mathbb Z^3$。对非零波矢取 Fourier 系数即可得到 (6.3)。零模按零均值约定排除。

反过来，对某一非零波矢，(6.3) 可还原一个线性解，而不仅是必要条件。以 $e^{i\mathbf k\cdot\mathbf x}$ 为模态，设
$$
\Phi=-\frac{4\pi G a^2\overline\mu}{|\mathbf k|^2}D,\qquad
\mathbf U_{\parallel}=\frac{i\,a\dot D\,\mathbf k}{|\mathbf k|^2}.
$$
代回可核对 Poisson 方程与连续性方程；动量方程的沿 $\mathbf k$ 分量恰由 (6.3) 保证。可另外叠加满足 $\dot{\mathbf U}_{\perp}=-H\mathbf U_{\perp}$ 的垂直分量，它对密度无散度贡献。实场取共轭配对或取实部即可。

方程的引力项不带波数，不表示任何尺度上都能用它。这是因为当前模型不含压强，Poisson 势里的 $|\mathbf k|^{-2}$ 和散度里的 $|\mathbf k|^2$ 正好约去。在使用 Newton 近似的时间段内，须另行检查 $c|\mathbf k|/a$ 相对 $H$ 足够大，也须检查扰动维持在线性范围。

## 6.3 纯尘埃膨胀下，一支长、一支衰

在第三章的平直纯尘埃模型中，把背景的正尺度起点取为 $t=0$，则 $a(t)\propto t^{2/3}$、$H=2/(3t)$，由 $H^2=8\pi G\overline\mu/3$ 得 $\overline\mu=1/(6\pi Gt^2)$。代入 (6.3)，试 $D=t^\beta$ 约去 $t^{\beta-2}$，得
$$
\beta(\beta-1)+\tfrac43\beta-\tfrac23
=(\beta-\tfrac23)(\beta+1)=0.
$$
因为两根不同，$t^{2/3}$ 和 $t^{-1}$ 的 Wronski 行列式非零，在 $t>0$ 给出二阶方程的一组基。增长支为 $D\propto a$，衰减支为 $D\propto a^{-3/2}$。例如增长支的系数若从 $10^{-3}$ 开始，在尺度因子增大十倍时变成 $10^{-2}$；但绝对密度差 $\overline\mu D\propto a^{-2}$ 仍在下降。说某处的“密度扰动在增长”，指的是相对量 $\delta$，不是说该处的绝对密度必定上升。

下一章让辐射改变 $H$，但暂不让它的密度波进入引力势。这样可分清一次增长变化究竟来自膨胀背景，还是来自另一个成分也在聚集。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 设 $\delta=D(t)\cos(kx_1)$，$k=2\pi/L>0$，且 $D$ 满足 (6.3)。求同一模态的实值 $\phi$ 和纵向速度 $\mathbf u$，并直接代回三条线性方程验算。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 在纯尘埃模型中设 $t_\star>0$，$D(t_\star)=d$、$\dot D(t_\star)=e$。求用 $t/t_\star$ 表示的两个模态系数。特别地，若初始密度系数为正而初始变化率为零，增长支占初始密度的几成？

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 令 $\boldsymbol\zeta=\nabla_{\mathbf x}\times\mathbf u$ 为对共动坐标求得的旋度。求其线性演化，并且说明对物理坐标求旋度时为何多一个因子 $a^{-1}$。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 固定一个非零共动波矢。在纯尘埃模型中分别求增长支和衰减支的引力势系数随 $a$ 的幂次。为什么增长支的势可以恒定，而其相对密度系数仍在增加？

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 设在考察的时间区间内 $a>0$、$\overline\mu>0$，取 (6.3) 的一个实解。将方程改写为关于 $a^2\dot D$ 的导数式。若 $D(t_0)>0$、$\dot D(t_0)\ge0$，证明此后 $D$ 严格增加；若只假设 $D(t_0)>0$，给出反例。

</div>
