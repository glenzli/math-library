# 第一百一十九章 一维加权对数 Sobolev 不等式的尾部 Hardy 判据

一维 Poincaré 判据需要尾概率与倒密度积分之积有界。对数 Sobolev 不等式控制的是熵，而非平方偏差，因此在稀薄尾部必须多计一个对数因子。下面通过熵的变分形式和加权 Hardy 定理，证明这个因子既充分也必要。倒密度积分描述函数在尾部发生变化的能量代价，而尾概率的对数增益对应熵对稀有集合的额外敏感性。

## 119.1 熵的变分与中心化

对概率测度 $\mu$、非负可积函数 $H$，记 $h_0=\int H\,d\mu$，定义

$$
\operatorname{Ent}_\mu(H)=\int H\log(H/h_0)d\mu
$$

（$H=0$ 处取零，$h_0=0$ 时定义为零）。若正部不可积，熵为 $+\infty$。由相对熵变分公式，亦可直接证明

$$
\operatorname{Ent}_\mu(H)=
\sup_{\substack{h\ \mathrm{bounded,\ measurable}\\ \int e^h d\mu\le1}}\int Hh\,d\mu .
$$

事实上 $h_0>0$ 时令 $u=H/h_0$，在 $u>0$ 处对概率 $u\,d\mu$ 作 Jensen 不等式，得 $\int u(h-\log u)\,d\mu\le\log\int_{\{u>0\}} e^h d\mu\le0$（先对有限熵情形，熵无穷时上界自动）。反向取截断到 $[-n,n]$ 的 $\log u$，在 $u=0$ 处取 $-n$，并减去该截断指数积分的对数；指数积分由支配收敛趋于 $1$。乘 $u$ 后正部单调逼近、负部受可积的 $u|\log u|\mathbf1_{\{u<1\}}$ 控制，得到所需上确界。

为了从固定中位点处为零的函数推广到一般函数，需要一个平移熵界。此处证明一个非最优常数的自足版本。

**引理（平移熵界）。** 设 $g\in L^2(\mu)$ 为实函数，$c\in\mathbb R$，$\sigma^2=\int g^2d\mu$。则

$$
\operatorname{Ent}_\mu((g+c)^2)\le 3\operatorname{Ent}_\mu(g^2)+30\sigma^2 .
$$

**证明。** $\sigma=0$ 时显然。对 $H=(g+c)^2$ 和任意 $T>0$，

$$
\operatorname{Ent}_\mu(H)\le \int [H\log(H/T)-H+T]d\mu
$$

这是因为右边减去熵等于 $h_0\log(h_0/T)-h_0+T\ge0$。在此取 $T=t^2=c^2+\sigma^2$。写 $D(z)=z^2\log z^2-z^2+1$，$z=0$ 时连续延拓。对 $0\le z\le3$，$D(1)=D'(1)=0$、$D''(z)=2\log z^2+4\le9$，故积分 Taylor 公式给出 $D(z)\le5(z-1)^2$，零端可取极限。

若 $|g|\le 2t$，则 $z=|g+c|/t\le3$，且 $||g+c|-t|\le |g|+\sigma$，因此 $t^2 D(z)\le10(g^2+\sigma^2)$。若 $|g|>2t$，则 $|g+c|\le3|g|/2$、$t^2<g^2/4$、$t^2\ge\sigma^2$，从而

$$
H\log(H/t^2)-H+t^2
\le\frac94g^2\log\left(\frac{9g^2}{4\sigma^2}\right)+\frac14g^2
\le3g^2\log(1+g^2/\sigma^2)+3g^2 .
$$

第一步对 $H$ 使用的是 $H\log(H/t^2)\le(9g^2/4)\log(9g^2/(4\sigma^2))$，上界为正；若左侧为负也成立。两个区域合并后，可用以上两个非负上界之和。令 $v=g^2/\sigma^2$，由 $v\log(1+v)\le v\log v+1$（$v>0$ 用 $\log(1+1/v)\le1/v$，零点取极限），得

$$
\int g^2\log(1+g^2/\sigma^2)d\mu
\le\operatorname{Ent}_\mu(g^2)+\sigma^2.
$$

积分上式共得到 $3\operatorname{Ent}_\mu(g^2)+26\sigma^2$，取稍宽松的常数 $30$ 即得引理。此证明对任意平移常数适用，无须假设 $g$ 均值为零。

## 119.2 尾部对数判据

设 $\mu(dx)=\rho(x)dx$ 为开区间 $(a,b)$ 上概率，$\rho$ 连续且严格正，允许无穷端点。中位点 $m$ 唯一。设 $w(x)>0$ 连续，为能量权重（不要求等于 $\rho$）。置

$$
\begin{aligned}
V_+(x)&=\int_x^b \rho(y)dy,&W_+(x)&=\int_m^x\frac{dy}{w(y)}\quad(x>m),\\
V_-(x)&=\int_a^x \rho(y)dy,&W_-(x)&=\int_x^m\frac{dy}{w(y)}\quad(x<m).
\end{aligned}
$$

定义 $B_{\log}$ 为两个半区的 $V_\pm(x)\log(2/V_\pm(x))W_\pm(x)$ 上确界的最大值。记 $C_{\rm LS}$ 为

$$
\operatorname{Ent}_\mu(f^2)\le C_{\rm LS}\int_a^b |f'(x)|^2w(x)dx
$$

在局部绝对连续、平方可积及能量有限的实函数中成立的最佳常数。

**定理（一维加权对数 Sobolev 判据）。** 有

$$
\frac18 B_{\log}\le C_{\rm LS}\le100 B_{\log}.
$$

特别是判据有限与对数 Sobolev 不等式成立等价。这里常数仅为方便证明的普适数值，并非锐常数。

**证明充分性。** 设 $B_{\log}<\infty$，对 $g=f-f(m)$ 使用第117章的两权 Hardy 上界。在每一半区，$V_\pm\le1/2$，故 $V_\pm W_\pm\le B_{\log}/\log4$，于是

$$
\int g^2d\mu\le\frac{4 B_{\log}}{\log4}\int |f'|^2w.
$$

对于熵变分中的有界函数 $h$，记 $h_+=\max(h,0)$，则 $\int e^{h_+}d\mu\le2$，因为 $e^{h_+}\le1+e^h$。对任意尾区 $A$（左或右），$\mu(A)=V$，在条件概率 $\mu|_A/V$ 下用 Jensen，

$$
\int_A h_+\,d\mu\le V\log\left(\frac{\int_A e^{h_+}d\mu}{V}\right)
\le V\log(2/V).
$$

因此以 $h_+\rho$ 代替 Hardy 不等式的值域权重时，新的尾积分乘 $W_\pm$ 仍不超过 $B_{\log}$；导数能量权重仍是 $w$，不作改变。两侧应用 Hardy 定理得

$$
\int g^2h\,d\mu\le\int g^2h_+\,d\mu\le4B_{\log}\int |f'|^2w.
$$

在所有允许的有界 $h$ 上取上确界，得到 $\operatorname{Ent}_\mu(g^2)$ 的所需界。平移熵引理给最终常数 $12+120/\log4<100$。

**证明必要性。** 固定 $x>m$，令 $F_x=0$ 于左半区，右半区 $F_x(y)=W_+(\min(y,x))$。这是有界、有限能量的局部绝对连续函数，且在尾区 $A=[x,b)$ 上取常值 $W_+(x)$，其能量恰为 $W_+(x)$。令 $V=V_+(x)$，构造有界变分测试 $h$：在左半区取 $\log(1/2)$，在右半区非尾区取零，在尾区取 $\log(1+1/(4V))$。此时

$$
\int e^h d\mu=\tfrac14+(\tfrac12-V)+V(1+1/(4V))=1.
$$

由于 $F_x$ 在左半区为零，负的测试值不会减少积分，于是

$$
\operatorname{Ent}_\mu(F_x^2)\ge VW_+(x)^2\log(1+1/(4V)).
$$

利用 $\log(1+z/4)\ge\frac14\log(1+z)$（对 $\log$ 的凹性），以及 $2z\le(1+z)^2$，令 $z=1/V$，得到 $\log(1+1/(4V))\ge\frac18\log(2/V)$。除以能量，并对 $x$ 取上确界，得到右半区判据下界。坐标反射对左半区完全同样成立。这完成定理。

## 习题

<div data-mb-exercise="ch119-ex01">

对两点概率 $H=(u,v)$、权重 $1/2,1/2$，直接验证熵变分的极值（允许 $u$ 或 $v$ 为零时取极限）。

</div>

<div data-mb-exercise="ch119-ex02">

证明若 $g=f-f(m)$，$B_{\log}$ 有限，则任意有限能量的局部绝对连续 $f$ 自动平方可积；给出具体估计。

</div>

<div data-mb-exercise="ch119-ex03">

仔细核对必要性证明的熵测试，包括尾区与左半区的指数积分；说明为何简单选择尾区正值、其余处零没有直接满足变分约束。

</div>

<div data-mb-exercise="ch119-ex04">

令 $w=\rho$，证明在伸缩 $y=kx+d$（$k>0$）下 $B_{\log}$ 和最优对数 Sobolev 常数都乘 $k^2$。

</div>

<div data-mb-exercise="ch119-ex05">

对 $(0,1)$ 上均匀概率且 $w=1$，计算两侧 $B_{\log}$ 的一元表达式和显式上下界（不必求精确最大点），从而确认存在有限对数 Sobolev 常数。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十九章)
