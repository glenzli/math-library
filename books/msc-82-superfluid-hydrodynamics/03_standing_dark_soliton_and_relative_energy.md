# 第三章　驻暗孤波的节点与相对能量

在全直线上有一种驻波，离中心很远时密度接近同一个正值，中心的密度却降到零。波的整个形状在时间里保持固定，时间只让复场整体转动。两侧的流量都为零，但两端的复场值相位相反。把波的实剖面取绝对值，密度不变，所得剖面却会在中心出现尖点。

本章通过常微分方程求出这条驻暗孤波，计算以均匀背景为基准的有限能量，再对比原复场与正密度流体变量在节点处各自的表现。

## 3.1 从驻波条件到连接剖面

设 $g>0$、$\rho_0>0$，取 $\mu=g\rho_0$，并在全直线上写
$$
\psi(t,x)=\mathrm e^{-\mathrm i\mu t}F(x),\qquad F:\mathbb R\to\mathbb R.
$$
这里研究的驻暗孤波是实剖面 $F$ 从 $-\sqrt{\rho_0}$ 连接到 $+\sqrt{\rho_0}$ 的光滑单调递增解，且 $F'(x)\to 0$ 当 $x\to\pm\infty$。将此形式代入原方程，消掉时间因子，得到
$$
F''=2g(F^2-\rho_0)F .
$$
这条方程中两端的常幅度值都是平衡点。

**命题 3.1（实驻暗孤波）。** 在上述连接条件下，剖面由其唯一的零点 $x_0$ 决定，
$$
F(x)=\sqrt{\rho_0}\,\tanh\bigl(\sqrt{g\rho_0}(x-x_0)\bigr).
$$
它有光滑的复场、密度与流量，且 $F'(x_0)=\sqrt g\,\rho_0$。

**证明。** 将方程乘 $F'$，整理成
$$
\frac{d}{dx}\left(\tfrac12(F')^2-\tfrac g2(F^2-\rho_0)^2\right)=0.
$$
由端点条件知括号内的常数为零。单调性把剖面的取值限制在 $[-\sqrt{\rho_0},\sqrt{\rho_0}]$。若有限点达到端点值，第一积分给 $F'=0$，再由光滑常微分方程的初值唯一性，剖面会恒等于那个端点值，与另一端的极限矛盾。于是有限点处 $F'=\sqrt g(\rho_0-F^2)>0$。取 $x_0$ 为介值定理给出的唯一零点，分离变量即得
$$
\operatorname{artanh}\!\left(F/\sqrt{\rho_0}\right)=\sqrt{g\rho_0}(x-x_0).
$$
反过来，此双曲正切剖面有指定的端点极限与导数极限。它满足 $F'=\sqrt g(\rho_0-F^2)$，再微分可核对原二阶方程。把 $F=0$ 代回一阶式便得零点的斜率。$\square$

## 3.2 节点处的相位与量子压强

这个剖面给 $\rho=F^2$ 和 $j=\operatorname{Im}(FF')=0$。在 $x>x_0$ 可以取相位 $\theta=-\mu t$，在 $x<x_0$ 可以取 $\theta=-\mu t+\pi$。因此 $v=0$ 在两侧成立，$\psi/|\psi|$ 的单侧极限却符号相反。它在节点无法连续延拓。即使把速度从两侧连续延拓为零，也不能用这个速度恢复跨节点的相位。

在任一侧，$R=|F|$ 的二阶导数满足 $R''/R=F''/F=2g(\rho-\rho_0)$。于是
$$
Q=g(\rho_0-\rho),\qquad x\ne x_0 .
$$
这一表达式在 $x_0$ 有有限的连续延拓值 $g\rho_0$。经典定义 $Q=-R''/(2R)$ 则只在两侧成立，因为 $R(x_0)=0$，且 $R'$ 的右极限为 $\sqrt g\,\rho_0$、左极限为 $-\sqrt g\,\rho_0$。

把 $F$ 换成 $R$ 的场 $\widetilde\psi=\mathrm e^{-\mathrm i\mu t}R$ 具有相同的密度和两侧的流量。它在节点处失去可微性。若在分布意义下计算，连续且分段光滑的 $R$ 的二阶导数比逐段二阶导数多出 $2F'(x_0)\delta_{x_0}$。这里 $\delta_{x_0}$ 是取测试函数在 $x_0$ 之值的 Dirac 分布。把 $R''$ 对测试函数分左右两半积分，第一次分部积分的边界项因 $R$ 连续而相消，第二次留下 $R'(x_0+)-R'(x_0-)$ 乘以测试函数在该点的值。驻波方程的右侧 $2g(R^2-\rho_0)R$ 是连续函数，不能抵消这个分布项，因此绝对值剖面也不能作为原驻波方程的分布解。

## 3.3 相对能量与手算实例

对实且光滑的剖面 $H$，定义相对于正密度背景的能量
$$
\mathcal E_{\mathrm{rel}}[H]
=\int_{\mathbb R}\left(\tfrac12(H')^2+\tfrac g2(H^2-\rho_0)^2\right)dx .
$$
常背景 $H=\pm\sqrt{\rho_0}$ 的能量密度为零。对于命题 3.1 的剖面，第一积分使动能项与势能项逐点相等。写 $s=\sqrt{g\rho_0}(x-x_0)$，有
$$
\mathcal E_{\mathrm{rel}}[F]
=\sqrt g\,\rho_0^{3/2}\int_{\mathbb R}\operatorname{sech}^4(s)\,ds
=\tfrac43\sqrt g\,\rho_0^{3/2}.
$$
最后用 $y=\tanh s$，$dy=\operatorname{sech}^2(s)\,ds$，把积分化为 $\int_{-1}^1(1-y^2)\,dy=4/3$。虽然相对能量有限，$\int_{\mathbb R}|F|^2dx$ 因两端的正密度极限而发散。

**命题 3.2（实连接剖面的能量下界）。** 若实光滑 $H$ 的端点极限为 $H(-\infty)=-\sqrt{\rho_0}$、$H(+\infty)=\sqrt{\rho_0}$，且 $\mathcal E_{\mathrm{rel}}[H]<\infty$，则
$$
\mathcal E_{\mathrm{rel}}[H]\ge \tfrac43\sqrt g\,\rho_0^{3/2}.
$$
等号恰由命题 3.1 的平移剖面取得。

**证明。** 能量密度可写为
$$
\tfrac12\bigl(H'-\sqrt g(\rho_0-H^2)\bigr)^2
+\sqrt g\,\frac{d}{dx}\bigl(\rho_0H-H^3/3\bigr).
$$
有限能量保证 $H'$ 与 $\rho_0-H^2$ 均平方可积，故交叉项绝对可积。先在 $[-L,L]$ 积分再令 $L\to\infty$，导数项给两端原函数值的差 $4\sqrt g\,\rho_0^{3/2}/3$。若达到等号，连续的平方项处处为零，$H$ 解 $H'=\sqrt g(\rho_0-H^2)$。两端异号保证有一个跨零点，从该点出发解这个初值问题，就得到命题 3.1 的剖面。该剖面的平方项确实为零。$\square$

取 $g=4$、$\rho_0=1$、$x_0=0$，则 $F(x)=\tanh(2x)$，$F'(0)=2$，相对能量为 $8/3$。在满足 $F(x)=1/2$ 的点 $x=(\log 3)/4$，密度为 $1/4$，动能与势能的密度各取 $9/8$，量子压强势为 $3$。绝对值剖面的导数在零点跳过 $4$，与原剖面的光滑跨零形成对照。

## 练习

<div data-mb-exercise="superfluid-dark-density-deficit">

**练习 3.1.** 对命题 3.1 的剖面，计算总密度亏损 $\int_{\mathbb R}(\rho_0-F^2)\,dx$。用 $g=2$、$\rho_0=2$ 核对公式并求这组参数的相对能量。

</div>

<div data-mb-exercise="superfluid-dark-width-and-tails">

**练习 3.2.** 求 $\rho(x)=\rho_0/2$ 的两个位置及其间距。再证明当 $|x-x_0|\to\infty$ 时，$(\rho_0-\rho(x))\mathrm e^{2\sqrt{g\rho_0}|x-x_0|}\to4\rho_0$。

</div>

<div data-mb-exercise="superfluid-dark-slope-energy-balance">

**练习 3.3.** 取 $g=1$、$\rho_0=4$、$x_0=0$，在 $x=(\log 3)/4$ 求完整的驻波剖面值 $F$、$F'$、两项相对能量密度和经典量子压强势 $Q$。

</div>

<div data-mb-exercise="superfluid-dark-splice-residual">

**练习 3.4.** 取 $g=1$、$\rho_0=1$、$x_0=0$，令 $R=|\tanh x|$。求 $\frac12 R''-(R^2-1)R$ 作为分布的准确值，并比较 $R$ 与 $F=\tanh x$ 的相对能量。可用几乎处处的弱导数来计算 $R$ 的能量。

</div>

<div data-mb-exercise="superfluid-dark-scaled-trial-energy">

**练习 3.5.** 对任意 $\lambda>0$ 取试探剖面 $H_\lambda(x)=\sqrt{\rho_0}\tanh(\lambda x)$。分别积分两项能量，再给出族内唯一的能量最小宽度参数。代入相应 $\lambda$ 核对命题 3.2 的下界。

</div>
