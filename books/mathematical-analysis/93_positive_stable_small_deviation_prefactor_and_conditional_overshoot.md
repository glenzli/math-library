# 第九十三章 正稳定小偏差的精确乘子与条件短缺量

第92章求出了正稳定变量密度靠近零的精确首项。分布函数的渐近并不等于简单地用密度乘以区间长度：在小值事件 $X\le x$ 内，概率集中在紧靠 $x$ 的一条更窄区域。本章使用倾斜后的均匀局部极限找出这条区域的尺度，同时计算条件短缺量的极限分布和矩。

## 93.1 从局部密度到小偏差概率

设 $\mathbb Ee^{-sX}=e^{-s^\alpha}$，沿用第92章记号，令

$$
t=t_x=(\alpha/x)^{1/(1-\alpha)},\qquad
\sigma_t^2=\alpha(1-\alpha)t^{\alpha-2},\qquad
I(x)=(1-\alpha)t^\alpha.
$$

倾斜均值为 $x$；标准化倾斜密度记为 $p_t$。对任意 $y\in\mathbb R$，由密度换测度

$$
f_\alpha(x+y)=e^{-I(x)+ty}\frac1{\sigma_t}p_t(y/\sigma_t).
$$

原随机变量非负，故 $p_t(y)=0$ 对 $y<-x/\sigma_t$ 成立。分布函数 $F(x)=\mathbb P(X\le x)$ 可以将积分下限延伸至负无穷，再作变量代换 $v=t(x-s)$：

$$
F(x)=\frac{e^{-I(x)}}{t\sigma_t}
\int_0^\infty e^{-v}p_t(-v/(t\sigma_t))\,dv.
$$

因为 $t\sigma_t=\sqrt{\alpha(1-\alpha)}\,t^{\alpha/2}\to\infty$，第92章的一致局部极限意味着对每个固定 $v\ge0$，积分中的密度趋于 $\varphi(0)$。又有 $\sup_{t\ge1,y}p_t(y)\le C_\alpha$，允许应用支配收敛。因此

$$
F(x)\sim\frac{e^{-(1-\alpha)t_x^\alpha}}{\sqrt{2\pi\alpha(1-\alpha)}\,t_x^{\alpha/2}}.
$$

与第92章的密度公式比较，立即得 $F(x)\sim f_\alpha(x)/t_x$。主贡献区间的宽度为 $1/t_x$，它不仅远小于 $x$（$t_xx=\alpha t_x^\alpha\to\infty$），也远小于倾斜标准差 $\sigma_{t_x}$。

## 93.2 局部指数形状

固定 $w\in\mathbb R$。对于充分小的 $x$，$x+w/t_x>0$。由密度换测度与一致局部极限，

$$
\frac{f_\alpha(x+w/t_x)}{f_\alpha(x)}
=e^w\frac{p_{t_x}(w/(t_x\sigma_{t_x}))}{p_{t_x}(0)}
\longrightarrow e^w.
$$

这在 $w$ 的任意固定紧区间上一致成立。类似地，令分布函数积分终端成为 $x+w/t_x$，得到

$$
\frac{F(x+w/t_x)}{F(x)}
=\frac{\int_{-\infty}^w e^z p_{t_x}(z/(t_x\sigma_{t_x}))\,dz}
{\int_{-\infty}^0 e^z p_{t_x}(z/(t_x\sigma_{t_x}))\,dz}\longrightarrow e^w.
$$

紧区间内的一致性由对该区间最大端点 $M$ 的可积共同支配 $Ce^z 1_{z\le M}$ 得到。这里不需要在变化的终点重复选择新的鞍点参数，使用同一倾斜即可。

## 93.3 给定小偏差时的短缺量

条件 $X\le x$ 下引入非负变量 $V_x=t_x(x-X)$。对于 $v\ge0$，由第93.1节积分变换，它在条件概率下的密度为

$$
h_x(v)=
\frac{e^{-v}p_{t_x}(-v/(t_x\sigma_{t_x}))}
{\int_0^\infty e^{-z}p_{t_x}(-z/(t_x\sigma_{t_x}))\,dz}.
$$

分母趋于严格正的 $\varphi(0)$。于是 $h_x(v)\to e^{-v}$，且对充分小的 $x$ 有共同支配 $C e^{-v}$。从而 $h_x$ 在 $L^1([0,\infty))$ 中收敛于单位指数密度，特别条件分布以总变差收敛。对固定实数 $r>-1$，$v^r e^{-v}$ 可积，同一论证给出

$$
\mathbb E[V_x^r\mid X\le x]\longrightarrow \Gamma(r+1).
$$

负幂时端点零处的函数按几乎处处定义理解，连续分布没有零点原子。也可将 $v^r$ 换成 $e^{\beta v}$（$\beta<1$），得到条件矩母函数趋于 $(1-\beta)^{-1}$。因此

$$
\mathbb E[X\mid X\le x]=x-\frac{1+o(1)}{t_x},
\qquad
\operatorname{Var}(X\mid X\le x)\sim\frac1{t_x^2}.
$$

注意这里讨论的是原概率下的区间条件分布，而非指数倾斜概率本身；后者的中心化标准差是 $\sigma_t$，尺度大得多。

## 93.4 半稳定情形与比例参数

当 $\alpha=1/2$，第90章显式密度积分可得

$$
F(x)=\frac2{\sqrt\pi}\int_{1/(2\sqrt x)}^\infty e^{-z^2}\,dz.
$$

令 $b=1/(2\sqrt x)$，分部积分给 $\int_b^\infty e^{-z^2}dz=e^{-b^2}/(2b)-\int_b^\infty e^{-z^2}/(2z^2)dz$，第二项不超过原积分的 $1/(2b^2)$。故 $F(x)\sim 2\sqrt{x/\pi}e^{-1/(4x)}$，与本章公式相同。

若 Laplace 变换是 $e^{-a s^\alpha}$，$a>0$，则取 $t_x=(a\alpha/x)^{1/(1-\alpha)}$、$\sigma^2=a\alpha(1-\alpha)t_x^{\alpha-2}$、$I=a(1-\alpha)t_x^\alpha$，重复同一证明或利用缩放即得

$$
F(x)\sim\frac{e^{-I}}{\sqrt{2\pi a\alpha(1-\alpha)}\,t_x^{\alpha/2}}.
$$

条件短缺量的单位指数极限和局部比率也保持成立。其数学结构是：鞍点令倾斜均值对准端点，均匀局部极限给出近端密度，指数权决定端点层的宽度。若只有第91章的对数 Tauber 结论，而没有局部极限，则无法保证这些乘法首项。

## 习题

<div data-mb-exercise="ch93-ex01">

对 $\alpha=1/3$ 写出 $F(x)$ 的完整首项与 $f_\alpha(x)/F(x)$ 的首项，证明后者等于鞍点尺度。

</div>
<div data-mb-exercise="ch93-ex02">

证明对任意固定 $M>0$，$F(x+w/t_x)/F(x)\to e^w$ 在 $|w|\le M$ 上一致成立。

</div>
<div data-mb-exercise="ch93-ex03">

求给定 $X\le x$ 时，条件短缺量 $x-X$ 的均值、方差以及中心化后的第三矩的首项。

</div>
<div data-mb-exercise="ch93-ex04">

用半稳定情形 Gaussian 尾积分的分部积分界，给出 $F(x)/(2\sqrt{x/\pi} e^{-1/(4x)})$ 的双边界，并证明相对误差为 $O(x)$。

</div>
<div data-mb-exercise="ch93-ex05">

设比例稳定变量 $X_a=a^{1/\alpha}X_1$，验证其鞍点参数和标准变量的鞍点参数之间的关系，并说明二者条件短缺量标准化后具有完全相同的分布。

</div>

[本章习题解答](SOLUTIONS.md#第九十三章)
