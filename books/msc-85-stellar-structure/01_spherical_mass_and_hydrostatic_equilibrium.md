# 第一章　星体内部每一层如何承受上方的重量

设想两个同样重、同样大的球形星体。第一颗的质量均匀摊开，第二颗的质量更多集中在中心。待在它们表面的人会测到相同的重力加速度，可是把测量点移到内部，引力和压强就要随每个半径以内的质量重新计算。要理解这种差别，需要先从密度算出球内引力，再用它算出维持静止所需的压强。中心是这组计算最容易误判的地方，径向公式带有 $r^{-2}$，而物理量应当在中心有明确的极限。

## 1.1　半径内的质量决定径向重力

取定引力常数 $G>0$ 和半径 $R>0$。用 SI 单位，$r\in[0,R]$ 以米计，密度 $\rho\in C([0,R])$ 以 $\mathrm{kg\,m^{-3}}$ 计，假设 $\rho(r)>0$ 于 $0\le r<R$，且 $\rho(R)\ge0$。表面值是内部迹，球外密度取零，所以模型允许表面处密度跳变。记球内质量和总质量为

$$
m(r)=4\pi\int_0^r s^2\rho(s)\,\mathrm{d}s,\qquad M=m(R).
\tag{1.1}
$$

$4\pi s^2\,\mathrm{d}s$ 是球壳的体积元。由微积分基本定理，$m(0)=0$ 且 $m'(r)=4\pi r^2\rho(r)$。特别地，$m(r)>0$ 于 $r>0$。

物理输入是牛顿引力的泊松方程与静止流体的动量平衡。引力势 $\Phi$ 取无穷远为零，单位是 $\mathrm{m^2\,s^{-2}}$，引力加速度为 $-\nabla\Phi$。压力 $P$ 以帕计，压力力密度为 $-\nabla P$。静止时两种力密度相加为零，即 $\nabla P=-\rho\nabla\Phi$。这里假设球对称、各向同性压强、自引力，忽略转动、磁应力和相对论修正。有量纲的近似背景是星体引力势远小于 $c^2$，且内部运动非相对论，其中 $c$ 为真空光速。接下来的等式是该模型内的精确关系。[普林斯顿 AST 403 讲义《Equations of Stellar Structure》，式 (1.4)–(1.10b)](https://www.astro.princeton.edu/~gk/A403/stellar.pdf)

在 $r>0$ 处，对径向势使用 $\nabla\Phi=\Phi'(r)\widehat r$ 及径向向量场的散度公式，有

$$
\frac{1}{r^2}\frac{\mathrm d}{\mathrm dr}\bigl(r^2\Phi'(r)\bigr)=4\pi G\rho(r).
$$

中心选有界的势梯度，对 $r$ 积分时因 $r^2\Phi'(r)\to0$，积分常数为零。于是

$$
\Phi'(r)=g(r)=\frac{Gm(r)}{r^2},\qquad
P'(r)=-\frac{Gm(r)\rho(r)}{r^2}\quad(0<r<R).
\tag{1.2}
$$

这里 $g(r)$ 是指向中心的加速度大小，沿外径向的有符号分量为 $-g(r)$。球外把 $m(r)$ 延为 $M$，得到 $\Phi(r)=-GM/r$。球内则取

$$
\Phi(r)=-\frac{GM}{R}-\int_r^R g(s)\,\mathrm{d}s .
$$

由 $m(s)\le (4\pi/3)\max_{[0,R]}\rho\,s^3$ 可知 $g(s)=O(s)$，所以积分在中心收敛。这个势在表面与球外势的值和径向导数相接。若在中心方程中另外保留非零的 $r^2\Phi'$ 积分常数，就会出现 $r^{-2}$ 型引力，违背所选的中心条件。

## 1.2　由表面向内积分压力

对给定的密度剖面，静力方程规定的是压力的斜率。若半径 $R$ 处规定外压 $P_{\mathrm s}\ge0$，斜率与这一个边值就给出整条压力曲线。真空理想边界对应 $P_{\mathrm s}=0$。

**命题 1.1（给定密度时的静力平衡）。** 在上述假设下，有唯一 $P\in C^1([0,R])$ 满足 (1.2) 及 $P(R)=P_{\mathrm s}$。它在 $[0,R]$ 上严格递减，且

$$
P(r)=P_{\mathrm s}+\int_r^R\frac{Gm(s)\rho(s)}{s^2}\,\mathrm{d}s .
\tag{1.3}
$$

记 $\rho_{\mathrm c}=\rho(0)$、$P_{\mathrm c}=P(0)$。当 $r\downarrow0$ 时，

$$
\begin{aligned}
m(r)&=\frac{4\pi}{3}\rho_{\mathrm c}r^3+o(r^3),\\
g(r)&=\frac{4\pi}{3}G\rho_{\mathrm c}r+o(r),\\
P(r)&=P_{\mathrm c}-\frac{2\pi}{3}G\rho_{\mathrm c}^2r^2+o(r^2).
\end{aligned}
\tag{1.4}
$$

特别地，径向导数 $P'(0)=0$，此处取右导数。

**证明。** 由前述 $g(s)=O(s)$ 与密度的连续性，(1.3) 的被积函数连续延到中心并取值零。积分给出 $C^1$ 函数，求导得到 (1.2)。任意两解的差在 $(0,R)$ 导数为零、在 $R$ 处为零，故相等。若 $0\le r_1<r_2\le R$，(1.3) 给出的 $P(r_1)-P(r_2)$ 是该被积函数在 $[r_1,r_2]$ 上的积分。因为函数在 $(0,R)$ 为正，该积分严格为正。

把 $\rho(s)$ 写成 $\rho_{\mathrm c}+(\rho(s)-\rho_{\mathrm c})$。后项对 (1.1) 的贡献的绝对值至多为

$$
\frac{4\pi}{3}r^3\sup_{0\le s\le r}|\rho(s)-\rho_{\mathrm c}|=o(r^3).
$$

由此得到质量展开和引力展开。再用 $\rho(r)=\rho_{\mathrm c}+o(1)$，得 $g(r)\rho(r)=(4\pi/3)G\rho_{\mathrm c}^2 r+o(r)$。若余项写成 $r\varepsilon(r)$ 且 $\varepsilon(r)\to0$，逐段积分的余项绝对值至多为 $(r^2/2)\sup_{0<s\le r}|\varepsilon(s)|$。将斜率从中心积分即得压力展开。$\square$

在中心附近，包围半径缩小使质量按 $r^3$ 下降，除以 $r^2$ 后引力仍按 $r$ 下降。压力本身有有限的中心值，而它的斜率随着引力消失。

## 1.3　同样的质量和半径，不同的中心压力

先取均匀球 $\rho(r)=\bar\rho$，其中 $\bar\rho=3M/(4\pi R^3)$ 是平均密度。把 $m(r)=M(r/R)^3$ 代入 (1.3)，得

$$
P(r)-P_{\mathrm s}
=\frac{2\pi}{3}G\bar\rho^2(R^2-r^2)
=\frac{3GM^2}{8\pi R^4}\left(1-\frac{r^2}{R^2}\right).
\tag{1.5}
$$

例如 $r=R/2$ 处的压强比表面多出中心超额压强的 $3/4$。因 $GM^2/R^4$ 的单位为 $\mathrm{kg\,m^{-1}\,s^{-2}}$，这个组合可以直接作为压力单位。

现在保持 $M,R$ 及 $P_{\mathrm s}$ 相同，换成向外减薄的球。令 $a=(5/2)\bar\rho$、$x=r/R$，取 $\rho(r)=a(1-x^2)$。球内质量为

$$
m(r)=4\pi aR^3\left(\frac{x^3}{3}-\frac{x^5}{5}\right).
$$

代入 $x=1$ 得 $m(R)=4\pi R^3\bar\rho/3=M$。从 (1.3) 求中心压力差，

$$
\begin{aligned}
P_{\mathrm c}-P_{\mathrm s}
&=4\pi G a^2 R^2
  \int_0^1 \left(\frac{x}{3}-\frac{x^3}{5}\right)(1-x^2)\,\mathrm dx\\
&=4\pi G a^2R^2
  \left(\frac{1}{6}-\frac{2}{15}+\frac{1}{30}\right)
=\frac{15GM^2}{16\pi R^4}.
\end{aligned}
$$

两个球在表面的重力都为 $GM/R^2$，第二个球的中心超额压力却是均匀球的 $5/2$ 倍。这给出了用 $M,R$ 唯一决定中心压力的反例。两个剖面各自满足静力方程，要在物理上选定剖面，还需规定压力与密度的关系。[下一章](02_polytropes_and_lane_emden.md) 用一个幂律状态方程完成这个闭合。

## 习题

<div data-mb-exercise="uniform-ball-half-radius">

**1.1　中途的质量、引力和压力。** 对总质量 $M$、半径 $R$ 的均匀球，求 $m(R/2)/M$、$g(R/2)/g(R)$ 及 $P_{\mathrm c}-P(R/2)$。若只提高 $P_{\mathrm s}$，这三个量怎样变化？

</div>

<div data-mb-exercise="outward-growing-density">

**1.2　压强下降而密度上升。** 取 $\rho(r)=a(1+(r/R)^2)$，规定它与正文均匀球有相同的 $M,R,P_{\mathrm s}$。求 $a$ 和中心超额压力，比较两球的中心超额压力。指出两个剖面的压力单调性。

</div>

<div data-mb-exercise="enclosed-mass-coordinate">

**1.3　改用质量作坐标。** 证明 $m$ 在 $(0,R)$ 上可逆，求 $P$ 对质量坐标 $\mu=m(r)$ 的导数。利用 (1.4) 求该导数在 $\mu\downarrow0$ 时的主项，解释它为何与 $P'(0)=0$ 相容。

</div>

<div data-mb-exercise="central-point-mass">

**1.4　把点质量放在中心。** 保留连续的正中心密度 $\rho_{\mathrm c}$，在 (1.2) 的引力中把 $m(r)$ 换成 $m_\bullet+m(r)$，其中常数 $m_\bullet>0$。设 $P(R)$ 有限，证明 $P(r)$ 在 $r\downarrow0$ 时不能保持有界。

</div>

<div data-mb-exercise="central-pressure-fourth-order">

**1.5　压力的四阶项。** 若有 $\rho(r)=\rho_{\mathrm c}+a r^2+o(r^2)$，其中 $a$ 是实常数，求 $P(r)$ 到 $r^4$ 的展开。说明如何控制积分余项。

</div>

[查看习题解答](SOLUTIONS.md#第一章)
