# 第八十三章　Stieltjes 变换的正则变化 Tauber 反演

上一章从累积质量的正则变化得到有理核积分部分的首项。现在反过来：只知道积分部分自身在某端点具有介于零和一之间的增长指数，能否唯一恢复测度在该端点的累积质量首项？本章将缩放后的 Stieltjes 表示测度加权成单位质量，再压到紧区间上，借助由变换读数决定的所有多项式矩完成反演。它与第49章的 Laplace Tauber 思路相似，但使用了不同的紧化核，统一覆盖零端和无穷端。

## 83.1 缩放与加权紧化

仍记 $I(x)=\int x/(x+s)\,d\rho(s)$、$R(t)=\rho((0,t])$，其中 $\rho$ 是满足上一章条件的非零正测度。因此 $I(x)>0$ 对所有 $x>0$ 成立。假设在无穷端或零端（任选方向），$I$ 以指数 $\alpha\in(0,1)$ 正则变化。定义尺度归一化测度

$$
\nu_x(E)=\frac{\rho(xE)}{I(x)},\qquad E\subset(0,\infty)\text{ 为 Borel 集},
$$

也就是先把 $s$ 变成 $t=s/x$，再除以 $I(x)$。它一般不是概率，但

$$
\int_0^\infty\frac{d\nu_x(t)}{1+t}=1.
$$

故 $\eta_x(dt)=(1+t)^{-1}d\nu_x(t)$ 为概率。进一步以 $y=1/(1+t)$ 把它推送到紧区间 $[0,1]$，记像测度为 $\tau_x$（原始支持落在 $(0,1)$，弱极限暂允许在端点出现原子）。

对任意 $\lambda>0$，有

$$
\begin{aligned}
\frac{I(\lambda x)}{I(x)}
&=\int_0^\infty\frac{\lambda}{\lambda+t}\,d\nu_x(t)
=\int_0^\infty\frac{\lambda(1+t)}{\lambda+t}\,d\eta_x(t)\\
&=\int_{[0,1]}\frac{\lambda}{1+(\lambda-1)y}\,d\tau_x(y)
\longrightarrow\lambda^\alpha.
\end{aligned}
$$

核函数在 $[0,1]$ 连续有界，每个固定的 $\lambda$ 均可作为测试读数。这些读数将在下一节决定全部弱极限，不需要事先假定累积质量的正则性。

## 83.2 辨认唯一候选弱极限

令

$$
B_\alpha=\int_0^\infty\frac{t^{\alpha-1}}{1+t}\,dt
=\Gamma(\alpha)\Gamma(1-\alpha)>0.
$$

因 $0<\alpha<1$，两端均可积且 Beta 公式适用。定义非有限正测度 $\nu_*(dt)=B_\alpha^{-1}t^{\alpha-1}dt$，由 $\eta_*=(1+t)^{-1}\nu_*$ 得到概率，再用同一映射推送到 $[0,1]$ 得 $\tau_*$。通过 $t=\lambda u$ 换元，

$$
\int\frac{\lambda}{1+(\lambda-1)y}\,d\tau_*(y)
=B_\alpha^{-1}\int_0^\infty\frac{\lambda t^{\alpha-1}}{\lambda+t}\,dt
=\lambda^\alpha.
$$

我们证明任一具有这些测试读数的概率测度都等于 $\tau_*$。若两概率 $\tau,\widetilde\tau$ 满足同样的测试读数，将 $\lambda=1+h$，$|h|<1$ 代入，除以正数 $1+h$ 得

$$
\int\frac1{1+hy}\,d\tau(y)
=\int\frac1{1+hy}\,d\widetilde\tau(y).
$$

核可按 $\sum_{j=0}^\infty(-h)^j y^j$ 展开，固定 $|h|<1$ 时在 $y\in[0,1]$ 绝对一致收敛，且在任意较小的 $h$ 邻域局部一致。逐项积分并按 $h$ 的幂级数唯一性比较，得到 $\int y^j d\tau=\int y^j d\widetilde\tau$ 对所有整数 $j\ge0$。由多项式在 $C([0,1])$ 中一致稠密，两概率对每个连续函数的积分相等，从而测度相等。

现在沿指定端点取任意尺度序列 $x_n$。紧区间上的概率测度族弱序列紧，故 $\tau_{x_n}$ 存在弱收敛子列；83.1 给其极限满足全部测试读数，因此只能是 $\tau_*$。因为任意尺度序列的每个弱收敛子列都具有同一极限，整个族在该端点弱收敛至 $\tau_*$。如果某一连续测试的收敛失败，本可取误差始终不小的尺度序列并抽取子列，矛盾。此论证同时排除了额外落到紧化端点的质量。

## 83.3 恢复原尺度上的累积质量

我们要恢复 $R(x)/I(x)=\nu_x((0,1])$。由 $t\le1$ 等价于 $y\ge1/2$，以及 $d\nu_x(t)=(1+t)d\eta_x(t)$，有

$$
\frac{R(x)}{I(x)}
=\int_{[0,1]}\frac{\mathbf1_{[1/2,1]}(y)}{y}\,d\tau_x(y),
$$

在 $y=0$ 处定义积分函数为零。此函数有界，只有 $y=1/2$ 一个不连续点。候选 $\tau_*$ 对该点无原子，因为其对应的 $t=1$ 在 $\nu_*$ 的连续密度下为零测集。由弱收敛的有界测试函数连续几乎处处版本（也可用连续斜坡从两侧夹逼指标函数），得

$$
\lim\frac{R(x)}{I(x)}
=\int_{[0,1]}\frac{\mathbf1_{[1/2,1]}(y)}{y}\,d\tau_*
=\frac1{B_\alpha}\int_0^1 t^{\alpha-1}dt
=\frac1{\alpha B_\alpha}.
$$

注意 $\alpha B_\alpha=\Gamma(1+\alpha)\Gamma(1-\alpha)=C_\alpha$（第82章常数）。所以

$$
\boxed{R(x)\sim I(x)/C_\alpha}
$$

于指定端点成立。由于 $I(x)>0$，这同时说明 $R$ 在相应端点最终严格为正；再由相同比例渐近推出 $R$ 以同一指数 $\alpha$ 正则变化。这就是 Abel 方向的完整反演证明。结合前章上界，两端分别有如下充要关系：累积质量 $R$ 以指数 $\alpha\in(0,1)$ 正则变化，当且仅当积分部分 $I$ 以该指数正则变化，而且二者总有 $I\sim C_\alpha R$。

## 83.4 全函数表示中的常数和漂移

若已知整个 $F(x)=a+bx+I(x)$ 的正则变化而非仅积分部分，我们需要判断 $a,b$。

在无穷端，假设 $F$ 以指数 $\alpha\in(0,1)$ 正则变化。因为 $F$ 非减（有理核和漂移都非减），第82章的二进比较给 $F(x)\to\infty$ 及 $F(x)/x\to0$。由 $F(x)\ge bx$ 必有 $b=0$，同时 $a/F(x)\to0$，故 $I(x)\sim F(x)$。于是反演给 $R(x)\sim F(x)/C_\alpha$。

在零端，正则变化同样给 $F(x)\to0$ 及 $x/F(x)\to0$，故 $F(x)\ge a$ 强迫 $a=0$，同时 $bx/F(x)\to0$，于是 $I(x)\sim F(x)$，得到同样比例。反过来，若 $R$ 在无穷端具有该指数并且 $b=0$，或在零端具有该指数并且 $a=0$，由上一章 Abel 方向及相应的小项比较，即得整个 $F$ 的渐近。

例如若无穷端 $F(x)\sim C x^{1/2}(\log x)^2$，$C>0$，则 $b=0$，且 $R(x)\sim(2C/\pi)x^{1/2}(\log x)^2$，因为 $\Gamma(3/2)\Gamma(1/2)=\pi/2$。这和第81章从相位密度构造对数修正所得的增长规律一致，进一步揭示了其 Stieltjes 累积质量如何变化。

## 83.5 习题

<div data-mb-exercise="ch83-ex01">

证明缩放测度、紧化概率及 83.1 的变换读数公式，说明为什么不能直接将原归一化测度 $\nu_x$ 当成有限概率。

</div>

<div data-mb-exercise="ch83-ex02">

计算 $\tau_*$ 的测试读数，并利用在 $\lambda=1$ 附近的几何级数证明具有这些读数的概率测度唯一。

</div>

<div data-mb-exercise="ch83-ex03">

利用紧性与唯一性证明 $\tau_x$ 弱收敛至候选概率，然后从其在 $y\ge1/2$ 的带权积分恢复 $R(x)/I(x)$。

</div>

<div data-mb-exercise="ch83-ex04">

证明全函数 $F$ 在无穷或零端具有指数 $\alpha\in(0,1)$ 时，分别强迫漂移 $b=0$ 或常数 $a=0$，并由反演推导累积质量比例。

</div>

<div data-mb-exercise="ch83-ex05">

若积分部分 $I(x)\sim A x^{1/3}(\log x)^{-1}$ 当 $x\to\infty$，其中 $A>0$，求 $R(x)$ 首项。若 $I(x)\sim A x^{1/2}|\log x|$ 当 $x\downarrow0$，也求相应首项，并说明两者的正则变化指数。

</div>

[本章习题解答](SOLUTIONS.md#第八十三章)
