# 第七十八章　完全 Bernstein 函数的指数表示与相位密度

完全 Bernstein 函数既可以用正有理核积分刻画，也可以用上半平面的 Pick 性质刻画。对非零函数而言，后一个观点允许在割平面上取主值对数。它的虚部不仅非负，而且不超过 $\pi$。这一额外上界会使 Herglotz 表示中的边界测度变为具有有界密度的测度。我们由此得到完全 Bernstein 函数的指数积分表示，其中自由数据只是一个取值于 $[0,1]$ 的可测函数。

## 78.1 主值对数的解析性

记割平面 $\Omega=\mathbb C\setminus(-\infty,0]$。设 $F\ne0$ 为完全 Bernstein 函数，在正实轴上 $F(t)>0$。第77章说明它解析延拓到 $\Omega$，并在上半平面的虚部非负。若 $F$ 非恒定，由开映射定理（或非负调和虚部的强极小值性质），上半平面内虚部严格正；又由于正轴上取实值，恒等定理给 $F(\bar z)=\overline{F(z)}$，故下半平面虚部严格负。加上正轴上严格正，说明 $F(\Omega)\subset\Omega$。若 $F$ 是非零非负常数，相同的包含关系直接成立。

因此主值对数 $H(z)=\log F(z)$ 在 $\Omega$ 上解析，正轴取实值；对上半平面 $z=x+iy$，

$$
0\le\operatorname{Im}H(z)\le\pi.
$$

这里虽然 $H$ 的虚部非负，其正实轴的函数值可能为负，因此还不能断言 $H$ 自身为完全 Bernstein 函数。我们只需要上半平面非负且有界的虚部。

## 78.2 有界虚部消去奇异边界测度

将第77章的上半平面 Herglotz 表示用于 $H$（它只需要上半平面虚部非负，而暂不要求正实值非负），得到

$$
H(z)=A+bz+\int_{\mathbb R}\frac{1+uz}{u-z}\,d\tau(u),\qquad
b\ge0,\quad \tau\ge0,\quad \tau(\mathbb R)<\infty.
$$

它的虚部为

$$
\operatorname{Im}H(x+iy)=by+\int_{\mathbb R}\frac{y(1+u^2)}{(u-x)^2+y^2}d\tau(u).
$$

第一项非负，积分非负；因左边不超过 $\pi$，让 $y\to\infty$ 得 $b=0$。定义局部有限正测度 $d\sigma(u)=(1+u^2)d\tau(u)$。我们进一步证明 $\sigma$ 被 Lebesgue 测度控制。取任意非负连续紧支撑函数 $\varphi$，由 Tonelli 定理，

$$
\pi\int_\mathbb R\varphi(x)dx
\ge\int_\mathbb R\varphi(x)\operatorname{Im}H(x+iy)dx
=\int_\mathbb R\left[\int_\mathbb R \frac{y\varphi(x)}{(x-u)^2+y^2}dx\right]d\sigma(u).
$$

对每个固定 $u$，内层积分使用 $x=u+yv$，得到 $\int_\mathbb R \varphi(u+yv)/(1+v^2)dv\to\pi\varphi(u)$，由支配收敛成立。Fatou 引理于是给 $\int\varphi\,d\sigma\le\int\varphi\,dx$。因为两者均为实线上的局部有限正则 Borel 测度，所有非负连续紧支撑函数的积分不等式推出 $\sigma\le dx$。例如可先用这样的函数逼近紧集和开集的质量，再用正则性延伸至 Borel 集。故存在可测密度 $\eta(u)$，

$$
d\sigma(u)=\eta(u)du,\qquad 0\le\eta(u)\le1\quad\text{几乎处处}.
$$

另外 $H$ 在正实轴邻域解析且正实轴上的虚部为零；第77章 77.3 使用同样的 Tonelli 和 Fatou 计算说明 $\tau$ 在正半轴没有质量，故 $\eta(u)=0$ 对几乎所有 $u>0$ 成立。这里不存在原点原子，因为 $\sigma$ 已绝对连续。这一步由有界虚部排除了 Herglotz 测度的所有奇异部分，并非预先假定边界值已足够光滑。

## 78.3 指数积分表示

令 $\xi(s)=\eta(-s)$ 对 $s>0$，选择满足 $0\le\xi(s)\le1$ 的可测版本。由于 $d\tau(u)=\eta(u)/(1+u^2)\,du$，上半平面中的 $H(z)$ 可以改写成

$$
H(z)=A+\int_0^\infty\frac{sz-1}{(s+z)(1+s^2)}\,\xi(s)ds.
$$

此式在 $z=1$ 处同样成立：用上半平面趋近正点和可积主控即可，也可由第77章的核连续性论证。两式相减，直接计算核的差，

$$
\frac{sz-1}{(s+z)(1+s^2)}-\frac{s-1}{(s+1)(1+s^2)}
=\frac1{s+1}-\frac1{s+z}.
$$

故得到

$$
\boxed{F(z)=F(1)\exp\left(\int_0^\infty
\left[\frac1{s+1}-\frac1{s+z}\right]\xi(s)ds\right).}
$$

积分在割平面紧子集局部绝对一致收敛：近零点时 $z$ 在全体紧集上不可能趋零或接触负实轴，核有统一界；在无穷处，由差分式 $(z-1)/[(s+1)(s+z)]$ 易得一致 $O(s^{-2})$ 的界。由解析性及恒等定理，该公式不仅在上半平面成立，也在整个 $\Omega$ 成立。这称为非零完全 Bernstein 函数的指数表示。

反过来给定任意 $c>0$ 及可测 $\xi:(0,\infty)\to[0,1]$，用右式（以 $c$ 代替 $F(1)$）定义 $F$。积分在割平面解析，正轴值实，指数保证 $F(t)>0$。若 $z=x+iy$、$y>0$，指数中对数的虚部满足

$$
0\le\int_0^\infty\frac{y}{|s+z|^2}\xi(s)ds
\le\int_0^\infty\frac{y}{(s+x)^2+y^2}ds
=\frac\pi2-\arctan(x/y)=\arg z.
$$

其中 $\arg z\in(0,\pi)$。指数化后 $F$ 的上半平面虚部非负，故根据第77章的 Pick 刻画，$F$ 是完全 Bernstein 函数。显然 $F(1)=c$。因此指数表示在上述正性与密度约束下是充要条件。

## 78.4 密度的唯一性初步说明

由圆盘 Herglotz 定理，具有非负虚部的解析函数的上半平面表示参数 $A,b,\tau$ 唯一（参见第77章变换回圆盘后正测度与虚部常数的唯一性）。我们已经证明其密度 $\xi$ 由 $\tau$ 唯一确定至零测集。因此每个非零完全 Bernstein 函数确定一个正值 $F(1)$ 和唯一的 $[0,1]$ 相位密度。反向所定义的指数函数，其主值对数就是积分中的指数加 $\log c$，因为在上半平面其虚部处于 $[0,\pi)$，在下半平面取相反号且正轴实值；这也确保由指数式恢复密度时没有丢失对数分支的信息。

下一章将直接通过负实轴的相位边界值辨认这一密度，并将其用于乘幂、对偶和比值封闭性的分析。本章先通过正测度表示完成存在与唯一，不需要假定 $F$ 具有沿负轴的连续边界值。

## 78.5 习题

<div data-mb-exercise="ch78-ex01">

证明非零完全 Bernstein 函数在整个割平面取值仍在割平面内，因而主值对数解析并且上半平面的虚部在 $[0,\pi]$ 内。

</div>

<div data-mb-exercise="ch78-ex02">

对 $\operatorname{Im}H\in[0,\pi]$ 的 Herglotz 表示，证明线性漂移项为零，且测度 $(1+u^2)d\tau(u)$ 被 Lebesgue 测度控制。说明 Tonelli 和 Fatou 的使用位置。

</div>

<div data-mb-exercise="ch78-ex03">

由相位测度绝对连续且在正半轴无质量推出指数积分表示，严格核对差分核及积分收敛性。

</div>

<div data-mb-exercise="ch78-ex04">

给定任意 $c>0,0\le\xi\le1$ 的可测密度，证明指数式定义完全 Bernstein 函数。直接计算其虚部相位的上界。

</div>

<div data-mb-exercise="ch78-ex05">

分别取 $\xi\equiv0$、$\xi\equiv1$、$\xi\equiv\alpha$（$0<\alpha<1$），求指数式对应的函数，并说明为何这些常数密度独一无二。

</div>

[本章习题解答](SOLUTIONS.md#第七十八章)
