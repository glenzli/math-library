# 第二章　压头下降时，接触区怎样扩大

让一个轴对称的刚性压头接近水平弹性地基。最先碰到地基的是压头中央，继续下降后，中央的弹簧压缩得最多，外缘的弹簧刚接触时还没有压力。为了把接触区的大小和总载荷分开计算，需要同时跟踪压头的高度和每个位置的竖向挠度。由两者得到的压力随半径而变。把压力按同心环的面积累加，就能求出压头承受的合力。

## 2.1　从竖向间隙得到局部压力

取未受力的地基顶面为水平面 $z=0$，竖直坐标 $z$ 向上为正。记 $\varrho\ge 0$ 为距轴线的水平半径，刚性压头的下表面是 $z=\phi(\varrho)-h$。其中 $h\in\mathbb R$ 是给定的向下压入量，轮廓函数 $\phi:[0,\infty)\to[0,\infty)$ 连续、严格递增、无界，且 $\phi(0)=0$。半径、轮廓高度和压入量的单位均是长度。

在 Winkler 地基中，水平参考面上的每一小片面积对应一根独立的竖向弹簧。用 $u(\varrho)$ 表示从未加载地基面起向下为正的挠度，则加载后的顶面是 $z=-u(\varrho)$。定义

$$
g_h(\varrho)=\phi(\varrho)-h+u(\varrho),\qquad
p_h(\varrho)=\kappa u(\varrho),\qquad \kappa>0.
$$

$g_h$ 是竖向间隙，$p_h$ 是单位水平投影面积上的竖向接触力，压为正。它作用在压头上的方向沿弹簧向上，在地基上向下。地基系数 $\kappa$ 的单位是力除以长度的三次方，以便 $\kappa u$ 的单位为力除以面积。作为课堂模型，它使用逐点的弹簧关系。连续弹性半空间则用空间分布的压力求表面位移，涉及不同的柔度关系。

**命题 2.1（Winkler 压入的接触集合）** 对上述轮廓、给定的 $h$ 和每个半径 $\varrho$，取单侧条件 $g_h\ge 0$、$p_h\ge 0$、$g_h p_h=0$。唯一的解为

$$
u(\varrho)=(h-\phi(\varrho))_+,\qquad
p_h(\varrho)=\kappa(h-\phi(\varrho))_+,\qquad
g_h(\varrho)=(\phi(\varrho)-h)_+.
$$

当 $h<0$ 时无接触，$h=0$ 时只有中央一点贴合且压力为零。若 $h>0$，令 $a$ 为满足 $\phi(a)=h$ 的唯一正数。几何接触区是闭圆盘 $\varrho\le a$，正压力区是开圆盘 $\varrho<a$。

**证明。** 固定半径，若 $h\le\phi(\varrho)$，取 $u=0$ 得 $p_h=0$ 且 $g_h\ge0$。若此时 $u>0$，则 $p_h>0$ 和 $g_h>0$ 同时成立，违背互补。若 $h>\phi(\varrho)$，令 $u=0$ 会产生负间隙，故 $u>0$，由互补知 $g_h=0$，解得 $u=h-\phi(\varrho)$。这样逐点得到唯一解。$h\le0$ 的接触判据来自 $\phi(0)=0$ 和严格递增性。$h>0$ 时，连续性和无界性保证有一个正半径 $a$，严格递增保证唯一。由公式，间隙为零恰要求 $\phi(\varrho)\le h$，压力为正恰要求 $\phi(\varrho)<h$，即上述两个圆盘。

## 2.2　接触半径与轴向载荷

总竖向接触力的大小记为 $P(h)$。在水平面上积分压力时，半径为 $\varrho$、宽度为 $d\varrho$ 的环带面积为 $2\pi\varrho\,d\varrho$。故对 $h>0$，

$$
P(h)=2\pi\kappa\int_0^a \varrho\bigl(h-\phi(\varrho)\bigr)\,d\varrho.
$$

积分区有限且被积函数连续。$h\le0$ 时压力处处为零，规定 $P(h)=0$。忽略压头自重等其余竖向荷载时，外部驱动须施加等大的向下力维持该位移。

**定理 2.2（幂律轮廓的接触半径和载荷）** 令 $\phi(\varrho)=\gamma\varrho^\beta$，其中 $\beta>0$、$\gamma>0$，$\gamma$ 的量纲为长度的 $1-\beta$ 次方。对 $h>0$，接触半径和总力分别为

$$
a=(h/\gamma)^{1/\beta},\qquad
P(h)=\pi\kappa h a^2\frac{\beta}{\beta+2}.
$$

该载荷随 $h$ 的变化率为 $P'(h)=\kappa\pi a^2$。

**证明。** 半径公式来自 $\gamma a^\beta=h$。分别对 $h\varrho$ 和 $\gamma\varrho^{\beta+1}$ 积分，并代入边界处的高度关系，得到

$$
P(h)=2\pi\kappa\left(\frac{h a^2}{2}
-\frac{\gamma a^{\beta+2}}{\beta+2}\right)
=\pi\kappa h a^2\frac{\beta}{\beta+2}.
$$

把 $a^2=\gamma^{-2/\beta}h^{2/\beta}$ 代到右侧再求导，因子 $1+2/\beta$ 恰与 $\beta/(\beta+2)$ 相消，得到 $P'(h)=\kappa\pi a^2$。

圆盘上的平均压力由总力除以投影面积 $\pi a^2$，所以是 $\kappa h\,\beta/(\beta+2)$。中心压力本身是 $\kappa h$。若把中心压力当成整个圆盘的均匀压力，会把载荷高估为实际值的 $(\beta+2)/\beta$ 倍。

## 2.3　抛物面压头的手算

设压头形状为 $\phi(\varrho)=\varrho^2/(2R)$，其中 $R>0$ 为长度参数。取 $\beta=2$ 和 $\gamma=1/(2R)$，可写成

$$
a=\sqrt{2Rh},\qquad
p_h(\varrho)=\kappa h\left(1-\frac{\varrho^2}{a^2}\right)\quad(0\le\varrho\le a),
\qquad P(h)=\pi\kappa R h^2.
$$

圆盘外压力为零。给定 $P>0$ 时，载荷式也可用 $h=a^2/(2R)$ 转写为 $P=\pi\kappa a^4/(4R)$，从而确定 $a$。

例如取 $R=8\,\mathrm{mm}$、$\kappa=1/4\,\mathrm{N/mm^3}$、$h=2\,\mathrm{mm}$，得到 $a=4\sqrt{2}\,\mathrm{mm}$。圆盘面积为 $32\pi\,\mathrm{mm^2}$，中心压力为 $1/2\,\mathrm{N/mm^2}$，平均压力为 $1/4\,\mathrm{N/mm^2}$，相乘得到总力 $8\pi\,\mathrm N$。对应的增量刚度为 $\kappa\pi a^2=8\pi\,\mathrm{N/mm}$。这个手算由逐点弹簧关系确定，可以同时核对面积、压力和总力的量纲。

如果在法向载荷已给定的接触界面上施加切向位移，切向力的阈值就有了一个法向尺度。下一章固定这个尺度，计算弹簧拉动滑块时的黏滑切换。

## 习题

<div data-mb-exercise="winkler-paraboloid-scaling">

**练习 2.1** 用正文的抛物面压头 $R=8\,\mathrm{mm}$ 和 $\kappa=1/4\,\mathrm{N/mm^3}$，改取 $h=1/2\,\mathrm{mm}$。求半径和总力，并比较压入量增至 $2\,\mathrm{mm}$ 后两者各放大多少倍。

</div>

<div data-mb-exercise="winkler-flat-footprint">

**练习 2.2** 一个平底压头只覆盖半径为 $b=2\,\mathrm{mm}$ 的圆盘，在圆盘内令 $\phi=0$，圆盘外没有压头也没有表面载荷。取 $\kappa=3\,\mathrm{N/mm^3}$。分别求 $h<0$、$h=0$、$h>0$ 时的几何接触区与总力，并给出 $h=1\,\mathrm{mm}$ 的压力和总力。

</div>

<div data-mb-exercise="winkler-conical-load">

**练习 2.3** 取锥形高度函数 $\phi(\varrho)=\varrho/2$，地基系数 $\kappa=4\,\mathrm{N/mm^3}$。在 $h=1\,\mathrm{mm}$ 时求接触半径、载荷和增量刚度，指出中心压力与平均压力的比值。

</div>

<div data-mb-exercise="winkler-area-tangent-stiffness">

**练习 2.4** 对命题 2.1 的轮廓，另假设 $\phi$ 在 $\varrho>0$ 时连续可微且 $\phi'(\varrho)>0$。令 $a(h)=\phi^{-1}(h)$。用 $P(h)$ 的环带积分证明，对所有 $h>0$ 都有 $P'(h)=\kappa\pi a(h)^2$。指出移动边界项为何消失。

</div>

<div data-mb-exercise="winkler-elastic-energy-load">

**练习 2.5** 抛物面压头下的独立弹簧储能为 $U(h)=\frac12\kappa\int_{\mathbb R^2}u(\varrho)^2\,dA$，其中 $dA$ 是水平面积。求 $h>0$ 时的 $U(h)$，并检查 $\frac{dU}{dh}$ 是否等于总力。说明 $h\le0$ 的储能。

</div>
