# 第七十九章　完全 Bernstein 的扇区界、对数斜率与相位运算

上一章把每个非零完全 Bernstein 函数表示为一个正值归一化常数加一个取值介于零和一的相位密度。现在我们解释这一密度的确切意义：其几乎处处等于负实轴上的主辐角除以 $\pi$，而在正轴上的对数导数是密度与二阶 Stieltjes 型核的积分。这两个性质提供相位、增长和非线性运算之间的统一判据。

## 79.1 负轴边界相位

设 $F$ 为非零完全 Bernstein 函数，记其指数表示的相位密度为 $\xi$。对 $z=-t+iy$（$t>0,y>0$），上一章有

$$
\arg F(-t+iy)=\int_0^\infty\frac{y}{(s-t)^2+y^2}\xi(s)ds.
$$

其中 $\arg$ 取主分支；因指数中对数的虚部小于 $\pi$，这等式没有模 $2\pi$ 的歧义。将 $\xi$ 在 $(0,\infty)$ 外延为零，记 $\widetilde\xi$。右端为实线归一 Poisson 核与 $\widetilde\xi$ 的卷积乘 $\pi$。

对 $\widetilde\xi$ 的任意 Lebesgue 点 $t$，这个 Poisson 卷积趋于 $\widetilde\xi(t)$。可由 Lebesgue 微分性质直接验证：设 $h(v)=|\widetilde\xi(t+v)-\widetilde\xi(t)|$，则 $\int_{-\rho}^\rho h(v)dv=o(\rho)$ 当 $\rho\downarrow0$。给定 $\varepsilon>0$，取 $\rho_0>0$ 使该积分对 $0<\rho\le2\rho_0$ 均不超过 $\varepsilon\rho$。对 $y<\rho_0$，将 $|v|\le y$ 与环带 $2^j y<|v|\le 2^{j+1}y$（只取交于 $|v|\le\rho_0$ 的部分）分别估计：内层使用核不超过 $1/y$；环带使用核不超过 $2^{-2j}/y$，其 $h$ 积分不超过 $\varepsilon 2^{j+1}y$。所以这部分贡献由常数倍的 $\varepsilon\sum_{j\ge0}2^{-j}$ 控制。外部 $|v|>\rho_0$ 利用 $h\le1$，核积分至多 $2y/\rho_0$。最后令 $y\downarrow0,\varepsilon\downarrow0$，并使用总核积分 $\pi$，得

$$
\lim_{y\downarrow0}\arg F(-t+iy)=\pi\xi(t)\quad\text{对几乎所有 }t>0.
$$

这只说明辐角的边界值，不要求每个负实点处 $F$ 的有限非零函数值存在。通过 Lebesgue 微分定理，几乎所有 $t$ 都是上述 Lebesgue 点。因此相位密度的唯一性也可以直接由边界相位恢复得到。

## 79.2 正实轴增长率与对数完全单调性

在正实点 $t>0$，指数表示可逐项微分：局部 $t$ 有正下界，任意固定阶的核导数在零附近有界并在无穷远至少按平方倒数衰减，且 $0\le\xi\le1$，故主控适用。因此

$$
\frac{F'(t)}{F(t)}=(\log F)'(t)=\int_0^\infty\frac{\xi(s)}{(t+s)^2}ds.
$$

对其再求 $k$ 次导数，有

$$
(-1)^k\left[(\log F)'\right]^{(k)}(t)
=(k+1)!\int_0^\infty\frac{\xi(s)}{(t+s)^{k+2}}ds\ge0.
$$

所以 $(\log F)'$ 完全单调。注意并不意味着 $\log F$ 自身非负或完全单调。对 $k=0$，因 $\int_0^\infty(t+s)^{-2}ds=1/t$，

$$
0\le \frac{tF'(t)}{F(t)}\le1.
$$

若 $\xi$ 不等于零几乎处处，下界严格；若 $\xi$ 不等于一几乎处处，上界严格，因为积分核在整个正半轴严格正。因此下界取等（即使只在一个 $t$）当且仅当 $F$ 为正常数；上界取等当且仅当 $F(t)=ct$。将不等式在 $[t,\lambda t]$ 上对对数积分（$\lambda\ge1$），得到

$$
F(t)\le F(\lambda t)\le\lambda F(t).
$$

这给出从对数斜率到函数的尺度约束，与完全 Bernstein 的单调性和凹性协调，但还展示出精确的等号类别。一般分数幂 $F(t)=ct^\alpha$ 的对数斜率恒等于 $\alpha$。

## 79.3 扇区保持和乘法判据

对上半平面 $z$，上一章的核积分直接给 $0\le\arg F(z)\le\arg z$。由共轭对称性，对下半平面 $\arg z\le\arg F(z)\le0$。因此若一个正对称扇区 $\{z:|\arg z|\le\theta\}$ 位于割平面内（$0<\theta<\pi$），完全 Bernstein 函数把其中的点映入同一扇区。这个性质更精细地区分于仅保持上半平面的 Pick 条件。

设 $F,G$ 均非零，分别具有相位密度 $\xi_F,\xi_G$。若

$$
\xi_F(s)+\xi_G(s)\le1\quad\text{几乎处处},
$$

那么 $FG$ 的指数表示正好将密度相加、归一化常数相乘，由第78章充要判据，$FG$ 仍完全 Bernstein。反过来若 $FG$ 是完全 Bernstein，则 $\log(FG)$ 的主值解析对数与 $\log F+\log G$ 在正轴相等，从而由恒等定理在割平面相等。对几乎所有负轴参数应用 79.1 的边界相位关系，得到 $\xi_{FG}=\xi_F+\xi_G$ 几乎处处，故和必须不超过一。同理，对于比值，若 $\xi_F-\xi_G\ge0$ 几乎处处，则因为两密度均在 $[0,1]$ 内，差自动不大于一，因此 $F/G$ 属完全 Bernstein 类。反向，对 $\log(F/G)$ 和 $\log F-\log G$ 使用同一恒等定理与边界关系，可得必要性。综上，

$$
\begin{aligned}
FG\text{ 为完全 Bernstein}
&\iff \xi_F+\xi_G\le1\ {\rm a.e.},\\
F/G\text{ 为完全 Bernstein}
&\iff \xi_F\ge\xi_G\ {\rm a.e.}.
\end{aligned}
$$

这两个判据同时解释了为什么两个函数的任意乘积或比值并不普遍保持该类，而特定相位条件下恰好可以。

## 79.4 互补相位及显式例子

对任意非零完全 Bernstein 函数 $F$，函数 $t/F(t)$ 的指数密度可直接由 $\log t$ 的常数密度一和 $\log F$ 相减得到 $1-\xi_F$。因为密度仍取值于 $[0,1]$，所以 $t/F(t)$ 也是完全 Bernstein，且其归一化值为 $1/F(1)$。这就是第75章倒数对偶与商函数刻画产生的一个重要复合运算，在相位坐标中变成简单取补。

同理 $F^{1-\theta}G^\theta$（$0\le\theta\le1$）的密度为 $(1-\theta)\xi_F+\theta\xi_G$，归一化值为 $F(1)^{1-\theta}G(1)^\theta$；凸组合保持密度范围，因此恢复第76章几何均值封闭性。对正指数 $r$，密度 $r\xi_F$ 说明 $F^r$ 属完全 Bernstein 类恰当 $r\xi_F\le1$ 几乎处处（必要性仍由对数和边界相位证明）。若 $0<r\le1$，这总成立；对于特殊函数，也可能允许 $r>1$。

以 $a>0$ 为例，密度 $\xi(s)=\mathbf1_{(a,\infty)}(s)$ 的指数积分可直接计算为

$$
\int_a^\infty\left(\frac1{s+1}-\frac1{s+t}\right)ds
=\log\frac{a+t}{a+1}.
$$

选择归一化值 $F(1)=a+1$，得到 $F(t)=a+t$。其互补密度 $\mathbf1_{(0,a)}$ 配上归一化值 $1/(a+1)$，得到 $F(t)=t/(a+t)$。常数密度 $\alpha$ 则对应 $ct^\alpha$。对于 $F_1(t)=t+a,F_2(t)=t+b$（$0<a<b$），二者相位的差 $\mathbf1_{(a,b)}$ 非负，因此 $F_1/F_2$ 为完全 Bernstein；反向的比值不满足这一条件，且 $F_1F_2$ 的相位和在 $(b,\infty)$ 上为二，也不属于该类。这组初等实例展示了相位判据如何精确预言不同的运算范围。

## 79.5 习题

<div data-mb-exercise="ch79-ex01">

由上一章指数式说明负轴上的辐角为实线 Poisson 核积分，并用 Lebesgue 点的内外区间估计证明几乎处处趋于 $\pi\xi(t)$。

</div>

<div data-mb-exercise="ch79-ex02">

证明对数导数公式和完全单调性，推导对数斜率的零一界及其等号函数，再从中推导尺度不等式。

</div>

<div data-mb-exercise="ch79-ex03">

证明完全 Bernstein 函数的扇区保持性质，并由相位密度的可加性及边界恢复证明乘积与比值的充要判据。

</div>

<div data-mb-exercise="ch79-ex04">

证明 $t/F(t)$ 的相位密度为 $1-\xi_F$，并给出几何均值及任意正幂保持完全 Bernstein 的精确判据。

</div>

<div data-mb-exercise="ch79-ex05">

确定函数 $t+2$、$t/(t+2)$ 及 $(t+2)/(t+5)$ 的密度，利用它们验证完全 Bernstein 性并判断 $(t+5)/(t+2)$ 是否属于该类。

</div>

[本章习题解答](SOLUTIONS.md#第七十九章)
