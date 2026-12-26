# 第二章　Janssen 平衡与部分摩擦动员

设一个竖向颗粒柱的侧边能承担向上的剪力。越往深处，柱内上方的总重越大，但底面所承担的力未必随柱高同比增加。如果侧边剪力与当地截面压强成正比，已有的压强就会通过侧边承担新增的重量，给出一个指数趋近的平衡值。

本章从一个微小水平截面的受力写出 Janssen 方程。随后把同一截面平衡用于侧壁摩擦只被部分动员的情形，比较一个有饱和极限的模型和一个没有饱和极限的模型。

## 2.1 截面平衡和侧压力假设

取坐标 $z$ 从顶面竖直向下，截面面积 $A>0$ 与截面周长 $P>0$ 都恒定。记 $p(z)$ 为截面平均的竖向压应力、$w>0$ 为单位体积的重力荷载、$\tau_w(z)\ge0$ 为侧边作用于颗粒的平均向上剪应力。所有量均无量纲。深度为 $z$ 至 $z+\Delta z$ 的薄层，顶部受到向下的 $Ap(z)$，底部受到向上的 $Ap(z+\Delta z)$，还受到向下的重力与向上的侧边剪力。

令 $\Delta z\to0$ 得截面平衡
$$
A p'(z)=Aw-P\tau_w(z).
$$
Janssen 闭合取平均侧向压应力为 $Kp(z)$，其中 $K>0$。若侧边摩擦处处达到向上的库仑上限，就有 $\tau_w=\mu_wKp$，其中 $\mu_w\ge0$ 是侧边摩擦系数。令 $\lambda=P\mu_wK/A$，便得到
$$
p'(z)+\lambda p(z)=w,\qquad p(0)=p_0\ge0.
$$

**命题 2.1（压力的正性、饱和与零摩擦极限）。** 若 $\lambda>0$，则
$$
p(z)=p_0\mathrm e^{-\lambda z}+\frac{w}{\lambda}\bigl(1-\mathrm e^{-\lambda z}\bigr).
$$
此解对 $z>0$ 严格为正，从初值单调趋向 $p_\infty=w/\lambda$。若 $p_0=p_\infty$，解恒定。若 $\lambda=0$，则 $p(z)=p_0+wz$，也是固定深度下 $\lambda\downarrow0$ 的极限。

**证明。** 对正 $\lambda$，乘积分因子 $\mathrm e^{\lambda z}$，从 $0$ 积分到 $z$ 就得公式。两项对 $z\ge0$ 都非负，$z>0$ 时第二项严格正。又有 $p-p_\infty=(p_0-p_\infty)\mathrm e^{-\lambda z}$，故单调性与极限如所述。$\lambda=0$ 时直接积分 $p'=w$。固定 $z$ 时，用 $(1-\mathrm e^{-\lambda z})/\lambda=\int_0^z\mathrm e^{-\lambda s}\,ds\to z$ 即可得到极限。$\square$

## 2.2 总重与两个支承途径

令柱深为 $h>0$。记顶面给定的向下力为 $F_0=Ap_0$，柱自重为 $W=Awh$，底面和侧边提供的向上力分别为
$$
F_b=Ap(h),\qquad F_w=P\int_0^h\tau_w(z)\,dz .
$$
对截面平衡积分，不论侧边摩擦是否全动员，都得到
$$
F_b+F_w=F_0+W .
$$
在 $\lambda>0$ 且 $p_0=0$ 的全动员情形，底面承重比例为
$$
\frac{F_b}{W}=\frac{1-\mathrm e^{-\lambda h}}{\lambda h}.
$$
它在 $\lambda h\downarrow0$ 时趋于一，在 $\lambda h\to\infty$ 时趋于零。公式计算的是底面所分担的比例，底面的绝对压力在后一极限中仍趋于 $w/\lambda$。

例如取 $A=2,w=1,\lambda=1,p_0=0,h=\log2$。有 $p(h)=1/2$、$F_b=1$。自重为 $2\log2$，侧边承担 $2\log2-1$。直接积侧边剪力也给 $A\int_0^h\lambda(1-\mathrm e^{-z})\,dz=2\log2-1$。

## 2.3 部分动员可以没有饱和

如果只知道摩擦剪力的上界 $\tau_w\le\mu_wKp$，可以用动员比例 $\zeta(z)\in[0,1]$ 写 $\tau_w(z)=\zeta(z)\mu_wKp(z)$。同一平衡方程变为
$$
p'(z)+\lambda\zeta(z)p(z)=w.
$$
例如取 $\zeta(z)=1/(1+z)$、$\lambda>0$，则用积分因子 $(1+z)^\lambda$ 得
$$
p(z)=\frac{w}{\lambda+1}(1+z)
 +\left(p_0-\frac{w}{\lambda+1}\right)(1+z)^{-\lambda}.
$$
侧边剪力在每个深度都不超过上限，且对 $p_0\ge0$、$z>0$ 压强仍正。但 $p(z)/z\to w/(\lambda+1)>0$，所以压力随深度增大而无界。取同样的 $w=\lambda=1,p_0=0$，全动员模型的压力趋向 $1$，这一部分动员模型却以斜率 $1/2$ 持续增长。饱和需要关于摩擦如何动员的闭合条件，单有截面力平衡与摩擦上界不能推出饱和。

## 练习

<div data-mb-exercise="granular-janssen-surcharge-balance">

**练习 2.1.** 取 $A=2,w=4,\lambda=2,p_0=3,h=(\log2)/2$。求饱和压强、底面压强、底面承担力和侧边承担力。说明该压力剖面是随深度增大还是减小。

</div>

<div data-mb-exercise="granular-janssen-order-of-limits">

**练习 2.2.** 在 $p_0=0$ 时，求固定深度 $h>0$、$\lambda\downarrow0$ 下 $p(h)$ 对 $\lambda$ 的一次近似。再比较先令 $h\to\infty$ 与先令 $\lambda\downarrow0$ 时 $p(h)/h$ 的两个迭代极限。

</div>

<div data-mb-exercise="granular-janssen-depth-delayed-friction">

**练习 2.3.** 在 $w=\lambda=1,p_0=0$ 下，取 $\zeta(z)=0$ 当 $0\le z<2$，而 $\zeta(z)=1$ 当 $z>2$。求连续的分段压力剖面，并判断充分深处的极限与两段内各自的单调性。

</div>

<div data-mb-exercise="granular-janssen-partial-mobilization-comparison">

**练习 2.4.** 对连续 $0\le\zeta(z)\le1$，证明同一顶面压力和同一 $w,\lambda$ 下，部分动员的压力始终不低于全动员压力。可先证明部分动员解非负，再用两方程的差给出比较。

</div>

<div data-mb-exercise="granular-janssen-linear-depth-asymptotic">

**练习 2.5.** 对 $\zeta(z)=1/(1+z)$，取 $\lambda=2,w=3,p_0=0$。求压力剖面、$p(h)/h$ 的远端极限及 $F_w/W$ 的远端极限，与同参数全动员结果比较。

</div>
