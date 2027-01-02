# 第九十三章　正稳定小值概率的乘法渐近与条件短缺量

本章由第92章的一致密度局部极限求出正稳定分布函数在零端的乘法渐近式。小值事件的主要概率贡献来自阈值附近的窄端点层，而非整个区间。本章确定该层的尺度，并研究给定小值事件时条件短缺量的极限分布及矩。

## 93.1　分布函数的乘法首项

固定 $0<\alpha<1$，设 $X$ 为正稳定变量，$\mathbb Ee^{-sX}=e^{-s^\alpha}$，沿用第92章的记号，令

$$
t=t_x=(\alpha/x)^{1/(1-\alpha)},\qquad
\sigma_t^2=\alpha(1-\alpha)t^{\alpha-2},\qquad
I(x)=(1-\alpha)t^\alpha.
$$

倾斜均值为 $x$；标准化倾斜密度记为 $p_t$。对任意 $y\in\mathbb R$，由密度的测度变换关系

$$
f_\alpha(x+y)=e^{-I(x)+ty}\frac1{\sigma_t}p_t(y/\sigma_t).
$$

原随机变量非负，故 $p_t(y)=0$ 对 $y<-x/\sigma_t$ 成立。分布函数 $F(x)=\mathbb P(X\le x)$ 可将积分下限延伸至负无穷，再作变量代换 $v=t(x-s)$：

$$
F(x)=\frac{e^{-I(x)}}{t\sigma_t}
\int_0^\infty e^{-v}p_t(-v/(t\sigma_t))\,dv.
$$

因为 $t\sigma_t=\sqrt{\alpha(1-\alpha)}\,t^{\alpha/2}\to\infty$，第92章的一致局部极限给出对每个固定 $v\ge0$，积分中的密度趋于 $\varphi(0)$。又有 $\sup_{t\ge1,y}p_t(y)\le C_\alpha$，故可应用支配收敛定理。因此

$$
F(x)\sim\frac{e^{-(1-\alpha)t_x^\alpha}}{\sqrt{2\pi\alpha(1-\alpha)}\,t_x^{\alpha/2}}.
$$

与第92章的密度公式比较，得到 $F(x)\sim f_\alpha(x)/t_x$。端点层的特征尺度为 $1/t_x$，该尺度远小于 $x$（$t_xx=\alpha t_x^\alpha\to\infty$），且远小于倾斜标准差 $\sigma_{t_x}$。

## 93.2　端点层的局部指数形状

固定 $w\in\mathbb R$。由于 $t_x x=\alpha t_x^\alpha\to\infty$，对任意固定 $M>0$，充分小的 $x$ 满足 $x+w/t_x>0$ 对所有 $|w|\le M$。由密度的测度变换关系与一致局部极限，

$$
\frac{f_\alpha(x+w/t_x)}{f_\alpha(x)}
=e^w\frac{p_{t_x}(w/(t_x\sigma_{t_x}))}{p_{t_x}(0)}
\longrightarrow e^w.
$$

这在 $w$ 的任意固定紧区间上一致成立。同样固定 $t=t_x$，将分布函数积分的上限改为 $x+w/t_x$，得到

$$
\frac{F(x+w/t_x)}{F(x)}
=\frac{\int_{-\infty}^w e^z p_{t_x}(z/(t_x\sigma_{t_x}))\,dz}
{\int_{-\infty}^0 e^z p_{t_x}(z/(t_x\sigma_{t_x}))\,dz}\longrightarrow e^w.
$$

对 $|w|\le M$，分子与 $\varphi(0)e^w$ 之差的绝对值不超过 $\int_{-\infty}^M e^z|p_{t_x}(z/(t_x\sigma_{t_x}))-\varphi(0)|dz$，由支配收敛趋于零；分母趋于 $\varphi(0)>0$，故在该紧区间上一致收敛。该论证对变化的积分上限仍采用原阈值对应的同一倾斜参数，无须重新选择鞍点。

## 93.3　条件短缺量的极限分布与矩

由第93.1节知 $F(x)>0$ 对充分小的 $x>0$ 成立。在条件 $X\le x$ 下定义非负变量 $V_x=t_x(x-X)$。对于 $v\ge0$，由第93.1节积分变换，它在条件概率下的密度为

$$
h_x(v)=
\frac{e^{-v}p_{t_x}(-v/(t_x\sigma_{t_x}))}
{\int_0^\infty e^{-z}p_{t_x}(-z/(t_x\sigma_{t_x}))\,dz}.
$$

分母趋于严格正的 $\varphi(0)$。于是 $h_x(v)\to e^{-v}$，且对充分小的 $x$ 有一致控制函数 $C e^{-v}$。从而 $h_x$ 在 $L^1([0,\infty))$ 中收敛至参数为一的指数分布密度，因而条件分布在总变差意义下收敛（总变差距离为密度 $L^1$ 距离的一半）。对固定实数 $r>-1$，$v^r e^{-v}$ 可积，同一论证给出

$$
\mathbb E[V_x^r\mid X\le x]\longrightarrow \Gamma(r+1).
$$

负幂函数在原点的取值不影响积分，绝对连续分布没有原点原子。也可将 $v^r$ 换成 $e^{\beta v}$（$\beta<1$），得到条件矩母函数趋于 $(1-\beta)^{-1}$。因此

$$
\mathbb E[X\mid X\le x]=x-\frac{1+o(1)}{t_x},
\qquad
\operatorname{Var}(X\mid X\le x)\sim\frac1{t_x^2}.
$$

注意这里讨论的是原概率下的区间条件分布，而非指数倾斜概率本身；后者的标准差为 $\sigma_t$，其尺度显著较大。

![小值事件的全区间、倾斜标准差、端点层尺度及指数极限密度](figures/93_endpoint_layer_scales.svg)

**图 93.1**　取稳定指数 $\alpha=1/2$、倾斜参数 $t=10^8$，则 $x=1/(2\sqrt t)=5\cdot10^{-5}$、$\sigma_t=1/(2t^{3/4})=5\cdot10^{-7}$、$1/t=10^{-8}$，三种尺度之比为 $5000:50:1$。上两行使用不同标尺，分别展示倾斜标准差区间及端点层的相对宽度。下图为条件短缺量 $v=t_x(x-X)$ 随 $x\downarrow0$ 的极限密度 $e^{-v}$（见第93.3节），而非上述有限 $t$ 的真实条件密度。因此 $[x-1/t_x,x]$ 在条件 $X\le x$ 下的概率趋于 $1-e^{-1}$，它对应下图的阴影面积。

## 93.4　指数二分之一及比例参数

当 $\alpha=1/2$，由第90章的显式密度积分得到

$$
F(x)=\frac2{\sqrt\pi}\int_{1/(2\sqrt x)}^\infty e^{-z^2}\,dz.
$$

令 $b=1/(2\sqrt x)$，分部积分给 $\int_b^\infty e^{-z^2}dz=e^{-b^2}/(2b)-\int_b^\infty e^{-z^2}/(2z^2)dz$，第二项不超过原积分的 $1/(2b^2)$。因此 $F(x)\sim 2\sqrt{x/\pi}e^{-1/(4x)}$，与本章公式相同。

若 Laplace 变换为 $e^{-a s^\alpha}$，$a>0$（$a$ 固定），则取 $t_x=(a\alpha/x)^{1/(1-\alpha)}$、$\sigma^2=a\alpha(1-\alpha)t_x^{\alpha-2}$、$I=a(1-\alpha)t_x^\alpha$，由相同论证或分布缩放得到

$$
F(x)\sim\frac{e^{-I}}{\sqrt{2\pi a\alpha(1-\alpha)}\,t_x^{\alpha/2}}.
$$

条件短缺量的参数为一的指数分布极限和局部比值渐近式也保持成立。上述结论的三个依据为：鞍点使倾斜均值等于阈值，一致密度局部极限确定近端密度，指数权决定端点层尺度。仅凭第91章的对数渐近式不能推出乘法首项。

## 93.5　习题

<div data-mb-exercise="ch93-ex01">

**习题 93.1（指数三分之一的分布函数首项）。** 对 $\alpha=1/3$ 写出 $F(x)$ 的完整首项与 $f_\alpha(x)/F(x)$ 的首项，证明后者等于鞍点尺度。

</div>
<div data-mb-exercise="ch93-ex02">

**习题 93.2（端点层的一致比值极限）。** 证明对任意固定 $M>0$，$F(x+w/t_x)/F(x)\to e^w$ 在 $|w|\le M$ 上一致成立。

</div>
<div data-mb-exercise="ch93-ex03">

**习题 93.3（条件短缺量的中心矩）。** 求给定 $X\le x$ 时，条件短缺量 $x-X$ 的均值、方差以及中心化后的第三矩的首项。

</div>
<div data-mb-exercise="ch93-ex04">

**习题 93.4（显式分布的双边误差界）。** 用指数 $1/2$ 的稳定情形 Gaussian 尾积分的分部积分界，给出 $F(x)/(2\sqrt{x/\pi} e^{-1/(4x)})$ 的双边界，并证明相对误差为 $O(x)$。

</div>
<div data-mb-exercise="ch93-ex05">

**习题 93.5（比例缩放与条件短缺量）。** 设比例稳定变量 $X_a=a^{1/\alpha}X_1$，验证其鞍点参数和标准变量的鞍点参数之间的关系，并说明二者条件短缺量标准化后具有完全相同的分布。

</div>

[本章习题解答](SOLUTIONS.md#第九十三章)
