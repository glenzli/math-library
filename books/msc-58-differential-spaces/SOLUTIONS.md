# 习题解答

## 第一章

<div data-mb-solution="sds01-root-on-halfline-answer" data-mb-for="sds01-root-on-halfline">

**解答 1.1。** $x$ 与 $x^2$ 在整个实线上都是光滑函数，限制到半线即得所要延拓。若 $\sqrt{x}$ 有原点附近的光滑延拓 $F$，则 $F(0)=0$。对 $h>0$，$[F(h)-F(0)]/h=1/\sqrt h$，没有有限极限，所以 $F$ 在原点连一阶导数也不存在。故平方根在该点不光滑。

</div>

<div data-mb-solution="sds01-convergent-sequence-answer" data-mb-for="sds01-convergent-sequence">

**解答 1.2。** 若环境芽 $F$ 在 $S$ 的原点附近消失，则对充分大的 $j$ 有 $F(0)=F(1/j)=0$。沿该序列计算差商
$(F(1/j)-F(0))/(1/j)=0$，由可微性得到 $F'(0)=0$。所以 $I_{S,0}$ 中每个函数都没有非零一阶项，按定理 1.3，$T_0^{\mathrm{der}}S$ 对应 $\mathbb R$。对任意固定的 $j$，$1/j$ 是孤立点。局部坐标差 $x-1/j$ 在 $S$ 对应的芽为零，因而所有点导子的坐标分量都是零。故 $T_{1/j}^{\mathrm{der}}S=0$。

</div>

<div data-mb-solution="sds01-affine-line-answer" data-mb-for="sds01-affine-line">

**解答 1.3。** 环境函数 $y-2x-1$ 在直线上消失，其微分要求 $v_y-2v_x=0$。反过来，若 $v=(s,2s)$，对于任一在直线附近消失的 $F$，曲线 $(x_0+st,2(x_0+st)+1)$ 始终在直线上，故 $dF_{(x_0,y_0)}(v)=0$。因此所求空间由 $(1,2)$ 张成。对 $f=x+y^2$，其环境微分在 $v$ 上的值为 $s+2y_0(2s)=(1+4y_0)s$，即相应导子的值。

</div>

<div data-mb-solution="sds01-parabola-map-answer" data-mb-for="sds01-parabola-map">

**解答 1.4。** $f$ 的两坐标都是环境多项式的限制。其逆 $(r,r^2)\mapsto(r,0)$ 同样如此，所以两方向都光滑。横轴在 $(t,0)$ 的点导子对应 $(v,0)$。可用环境延拓 $(x,y)\mapsto(x,x^2)$，其导数把 $(v,0)$ 送到 $(v,2tv)$，正好是抛物线在 $(t,t^2)$ 的切向量。由第一章的函子性，这就是所求点导子微分。

</div>

<div data-mb-solution="sds01-half-axis-derivation-answer" data-mb-for="sds01-half-axis-derivation">

**解答 1.5。** $y$ 在半轴上恒为零，环境判据要求 $v_y=0$。若 $F$ 在半轴的原点附近消失，则 $\partial_xF(0,0)=0$，因为沿 $x>0$ 的差商恒为零而该偏导存在。故所有 $(v_x,0)$ 都满足判据，尤其 $(1,0)$ 给非零导子 $f\mapsto\partial_xF(0,0)$。任意通过原点的曲线可写为 $(x(t),0)$，其中 $x(t)\ge0$。由于 $t=0$ 是开参数区间中的极小点，$x'(0)=0$。所以曲线只能给零速度。

</div>

## 第二章

<div data-mb-solution="sds02-cusp-dilation-answer" data-mb-for="sds02-cusp-dilation">

**解答 2.1。** $\sigma(at)=(a^2t^2,a^3t^3)$，所以环境映射为 $(x,y)\mapsto(a^2x,a^3y)$。它保持尖点方程，因为两边都乘 $a^6$，逆由 $a^{-1}$ 给出。两方向的坐标都是多项式，因此在尖点微分空间上光滑。由环境微分公式，它在原点的点导子上作用为
$\operatorname{diag}(a^2,a^3)$，在 $a\ne0$ 时可逆。

</div>

<div data-mb-solution="sds02-cusp-regular-point-answer" data-mb-for="sds02-cusp-regular-point">

**解答 2.2。** 在给定点 $\sigma(t_0)$ 处有 $x=t_0^2>0$。取邻域使 $x>0$ 且 $y$ 的符号为 $t_0$ 的符号，尖点局部就是光滑图像
$y=\operatorname{sgn}(t_0)x^{3/2}$。在图像坐标 $x$ 中，在所给点的切方向为 $(1,3t_0/2)$，因为这里 $\operatorname{sgn}(t_0)\sqrt{x}=t_0$。它与 $\sigma'(t_0)=(2t_0,3t_0^2)$ 张成同一直线。由第一章的子流形情形，点导子空间恰是该直线。用曲线 $u\mapsto\sigma(t_0+\lambda u)$ 并改变实常数 $\lambda$ 可实现该线上的所有速度。

</div>

<div data-mb-solution="sds02-positive-crossing-answer" data-mb-for="sds02-positive-crossing">

**解答 2.3。** 在 $X_+$ 上消失的环境函数沿正半横轴与正半纵轴的差商都为零。普通一阶偏导存在，所以两偏导都为零。定理 1.3 给 $T_0^{\mathrm{der}}X_+=\mathbb R^2$。但若两侧定义的光滑曲线经过原点，曲线的两个坐标函数都非负，且同时在零点取零。它们各在开参数区间的内部有极小值，因此两个导数都为零。常曲线实现零速度。与完整交叉相比，点导子空间一样，曲线速度从两轴的并缩成原点。

</div>

<div data-mb-solution="sds02-tangent-branches-answer" data-mb-for="sds02-tangent-branches">

**解答 2.4。** 设环境 $F$ 在 $Y$ 上于原点附近消失。因 $F(x,0)=0$，对 $y$ 积分得 $F(x,y)=yG(x,y)$，其中
$G(x,y)=\int_0^1\partial_yF(x,ty)\,dt$ 光滑。在抛物线支并且 $x\ne0$ 时，$x^2G(x,x^2)=0$，故 $G(x,x^2)=0$。由连续性 $G(0,0)=0$，所以 $\partial_yF(0,0)=0$。又因 $F(x,0)=0$，有 $\partial_xF(0,0)=0$。因此所有环境向量都满足点导子判据。

对任意通过原点的曲线 $(x(t),y(t))$，给定每个 $t$，或 $y(t)=0$，或 $y(t)=x(t)^2$，所以 $|y(t)|\le |x(t)|^2$。光滑性给 $x(t)=O(|t|)$，从而 $y'(0)=0$。反过来，对任意沿横轴的速度 $(a,0)$，曲线 $(at,0)$ 在 $Y$ 内。故可实现的速度恰为横轴。

</div>

<div data-mb-solution="sds02-cross-homeomorphism-answer" data-mb-for="sds02-cross-homeomorphism">

**解答 2.5。** 映射 $h$ 保持两轴，在整个环境中有连续逆 $(x,y)\mapsto(\sqrt[3]x,y)$，所以在交叉上为拓扑自同胚。$h$ 的坐标为多项式，故光滑。在原点的环境微分把 $(u,v)$ 送到 $(0,v)$，这也是它在二维点导子空间上的微分。若逆也光滑，由函子性，逆的微分必须是该线性映射的逆。但该映射有非零核，所以不存在这个逆。故 $h^{-1}$ 在原点不光滑。

</div>
