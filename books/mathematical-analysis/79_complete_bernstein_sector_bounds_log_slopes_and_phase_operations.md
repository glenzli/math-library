# 第七十九章　完全 Bernstein 函数的边界相位、对数斜率与运算判据

上一章以正的归一化常数和取值于单位区间的相位密度刻画非零完全 Bernstein 函数。本章证明，负实轴上的主辐角边界极限几乎处处等于相位密度乘以 $\pi$，而正实轴上的对数导数具有二阶 Stieltjes 型积分表示。由此导出增长界、扇区保持性质及乘积、商与幂的闭性判据。

## 79.1　负实轴上的边界相位

设 $F$ 为非零完全 Bernstein 函数，记其指数表示的相位密度为 $\xi$。对 $z=-t+iy$（$t>0,y>0$），上一章有

$$
\arg F(-t+iy)=\int_0^\infty\frac{y}{(s-t)^2+y^2}\xi(s)ds.
$$

其中 $\arg$ 取主分支；因指数中对数的虚部小于 $\pi$，该等式不存在模 $2\pi$ 的歧义。取 $0\le\xi\le1$ 的可测代表元，将其在 $(0,\infty)$ 外延为零，记 $\widetilde\xi$。右端为实轴上归一化的 Poisson 核与 $\widetilde\xi$ 的卷积乘 $\pi$。

对 $\widetilde\xi$ 的任意 Lebesgue 点 $t$，这个 Poisson 卷积趋于 $\widetilde\xi(t)$。下面根据 Lebesgue 微分定理证明：设 $h(v)=|\widetilde\xi(t+v)-\widetilde\xi(t)|$，则 $\int_{-\rho}^\rho h(v)dv=o(\rho)$ 当 $\rho\downarrow0$。给定 $\varepsilon>0$，取 $\rho_0>0$ 使该积分对 $0<\rho\le2\rho_0$ 均不超过 $\varepsilon\rho$。对 $y<\rho_0$，将 $|v|\le y$ 与环带 $2^j y<|v|\le 2^{j+1}y$（仅考虑与 $|v|\le\rho_0$ 的交集部分）分别估计：内层核不超过 $1/y$，误差至多 $\varepsilon$；第 $j$ 个环带的核不超过 $2^{-2j}/y$，其 $h$ 积分不超过 $\varepsilon 2^{j+1}y$，因此误差至多 $2\varepsilon 2^{-j}$。最后一个非空环带的外半径不超过 $2\rho_0$，故总内侧误差至多 $5\varepsilon$。外部区域 $|v|>\rho_0$ 利用 $h\le1$，核积分至多 $2y/\rho_0$。最后令 $y\downarrow0,\varepsilon\downarrow0$，并利用核的积分为 $\pi$，得

$$
\lim_{y\downarrow0}\arg F(-t+iy)=\pi\xi(t)\quad\text{对几乎所有 }t>0.
$$

所得结论仅关于辐角的边界极限，并不要求每个负实点处 $F$ 的有限非零函数值存在。通过 Lebesgue 微分定理，几乎所有 $t$ 都是上述 Lebesgue 点。因此相位密度的唯一性也可以直接由边界相位恢复得到。

## 79.2　对数导数的完全单调性与尺度界

在正实点 $t>0$，可在指数表示的积分号下求导：局部选取具有正下界的 $t$ 区间，任意固定正阶的核导数在零附近有界并在无穷远至少按二次幂倒数的速度衰减，原差核也绝对可积，且 $0\le\xi\le1$，故可应用积分号下求导定理。因此

$$
\frac{F'(t)}{F(t)}=(\log F)'(t)=\int_0^\infty\frac{\xi(s)}{(t+s)^2}ds.
$$

继而对任意整数 $k\ge0$ 求 $k$ 阶导数，有

$$
(-1)^k\left[(\log F)'\right]^{(k)}(t)
=(k+1)!\int_0^\infty\frac{\xi(s)}{(t+s)^{k+2}}ds\ge0.
$$

所以 $(\log F)'$ 完全单调。这并不意味着 $\log F$ 自身非负或完全单调。特别地，对 $k=0$，因 $\int_0^\infty(t+s)^{-2}ds=1/t$，

$$
0\le \frac{tF'(t)}{F(t)}\le1.
$$

若 $\{s:\xi(s)>0\}$ 具有正 Lebesgue 测度，下界严格；若 $\{s:\xi(s)<1\}$ 具有正 Lebesgue 测度，上界严格，因为积分核在整个正半轴严格正。因此下界取等（即使只在一个 $t$）当且仅当 $F(t)\equiv c$（$c>0$）；上界取等当且仅当 $F(t)=ct$（$c>0$）。将对数导数的界在 $[t,\lambda t]$ 上积分（$\lambda\ge1$），得到

$$
F(t)\le F(\lambda t)\le\lambda F(t).
$$

该尺度不等式与完全 Bernstein 函数的单调性、凹性相容。当 $\lambda=1$ 时两端均取等；当 $\lambda>1$ 时，因对数斜率连续且处处介于零和一之间，两端等号分别仅对应正的常数函数和 $ct$（$c>0$）。幂函数 $F(t)=ct^\alpha$（$c>0$，$0\le\alpha\le1$） 的对数斜率恒等于 $\alpha$。

## 79.3　扇区保持与乘积、商的判据

对上半平面 $z$，由上一章的核积分得 $0\le\arg F(z)\le\arg z$。由共轭对称性，对下半平面 $\arg z\le\arg F(z)\le0$。因此若一个关于正实轴对称的扇区 $\{z:|\arg z|\le\theta\}$ 位于割平面内（$0<\theta<\pi$），完全 Bernstein 函数把其中的点映入同一扇区。这一结论比仅保持上半平面的 Pick 条件更精细。

设 $F,G$ 均为非零完全 Bernstein 函数，分别具有相位密度 $\xi_F,\xi_G$。若

$$
\xi_F(s)+\xi_G(s)\le1\quad\text{几乎处处},
$$

那么 $FG$ 的指数表示对应于相位密度之和及归一化常数之积，由第78章充要判据，$FG$ 仍完全 Bernstein。反之，若 $FG$ 是完全 Bernstein，则 $FG$ 的主值全纯对数 $\log(FG)$ 与 $\log F+\log G$ 在正轴相等，从而由恒等定理在割平面相等。对几乎所有负轴参数应用 79.1 的边界相位关系，得到 $\xi_{FG}=\xi_F+\xi_G$ 几乎处处，故和必须不超过一。同理，对于比值，若 $\xi_F-\xi_G\ge0$ 几乎处处，则因为两密度均在 $[0,1]$ 内，差自动不大于一，因此 $F/G$ 属完全 Bernstein 类。反之，对 $\log(F/G)$ 和 $\log F-\log G$ 使用同一恒等定理与边界关系，可得必要性。综上，

$$
\begin{aligned}
FG\text{ 为完全 Bernstein}
&\iff \xi_F+\xi_G\le1\ {\rm a.e.},\\
F/G\text{ 为完全 Bernstein}
&\iff \xi_F\ge\xi_G\ {\rm a.e.}.
\end{aligned}
$$

因此完全 Bernstein 类一般不对乘积或商封闭；上述相位不等式刻画了保持该类的充要条件。

## 79.4　互补相位、幂与实例

对任意非零完全 Bernstein 函数 $F$，函数 $t/F(t)$ 的指数密度可直接由 $\log t$ 的常数密度一和 $\log F$ 相减得到 $1-\xi_F$。因为密度仍取值于 $[0,1]$，所以 $t/F(t)$ 也是完全 Bernstein，且其归一化值为 $1/F(1)$。这是第75章倒数对偶的推论，在相位坐标中对应于取补运算。

同理 $F^{1-\theta}G^\theta$（$0\le\theta\le1$）的密度为 $(1-\theta)\xi_F+\theta\xi_G$，归一化值为 $F(1)^{1-\theta}G(1)^\theta$；凸组合保持密度范围，因此恢复第76章几何均值封闭性。对正指数 $r$，定义 $F^r=\exp(r\log F)$（正实轴上为通常实幂）。由指数表示的充要性知 $F^r$ 属于完全 Bernstein 类当且仅当 $r\xi_F\le1$ 几乎处处（必要性仍由对数和边界相位证明）。若 $0<r\le1$，这总成立；对于特殊函数，也可能允许 $r>1$。

以 $a>0$ 为例，密度 $\xi(s)=\mathbf1_{(a,\infty)}(s)$ 的指数积分可直接计算为

$$
\int_a^\infty\left(\frac1{s+1}-\frac1{s+t}\right)ds
=\log\frac{a+t}{a+1}.
$$

选择归一化值 $F(1)=a+1$，得到 $F(t)=a+t$。其互补密度 $\mathbf1_{(0,a)}$ 取归一化值 $1/(a+1)$，得到 $F(t)=t/(a+t)$。常数密度 $\alpha$ 则对应 $ct^\alpha$。对于 $F_1(t)=t+a,F_2(t)=t+b$（$0<a<b$），二者相位的差 $\mathbf1_{(a,b)}$ 非负，因此 $F_1/F_2$ 为完全 Bernstein；反向的比值不满足这一条件，且 $F_1F_2$ 的相位和在 $(b,\infty)$ 上为二，也不属于该类。这些例子说明，相位判据能够精确区分乘积与商的闭性。

## 79.5 习题

<div data-mb-exercise="ch79-ex01">

**习题 79.1（Poisson 核与边界相位）。** 由上一章指数式说明负轴上的辐角为实线 Poisson 核积分，并用 Lebesgue 点的内外区间估计证明几乎处处趋于 $\pi\xi(t)$。

</div>

<div data-mb-exercise="ch79-ex02">

**习题 79.2（对数斜率及等号条件）。** 证明对数导数公式和完全单调性，推导对数斜率的零一界及其等号函数，再从中推导尺度不等式。

</div>

<div data-mb-exercise="ch79-ex03">

**习题 79.3（扇区保持与乘商判据）。** 证明完全 Bernstein 函数的扇区保持性质，并由相位密度的可加性及边界恢复证明乘积与比值的充要判据。

</div>

<div data-mb-exercise="ch79-ex04">

**习题 79.4（互补相位、几何均值与幂）。** 证明 $t/F(t)$ 的相位密度为 $1-\xi_F$，并给出几何均值及任意正幂保持完全 Bernstein 的精确判据。

</div>

<div data-mb-exercise="ch79-ex05">

**习题 79.5（区间相位的运算实例）。** 确定函数 $t+2$、$t/(t+2)$ 及 $(t+2)/(t+5)$ 的密度，利用它们验证完全 Bernstein 性并判断 $(t+5)/(t+2)$ 是否属于该类。

</div>

[本章习题解答](SOLUTIONS.md#第七十九章)
