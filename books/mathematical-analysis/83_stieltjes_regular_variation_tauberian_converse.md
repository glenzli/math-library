# 第八十三章　Stieltjes 变换的正则变化 Tauber 反演

本章证明上一章 Abel 型定理的逆命题。若积分部分在某端点具有严格介于零和一之间的正则变化指数，则表示测度的累积质量具有确定的渐近首项。将缩放测度加权为概率并紧化，通过变换的极限值确定其多项式矩和唯一弱极限。该方法与第49章的 Laplace 型 Tauber 定理相似，可同时处理零端和无穷端。

## 83.1 缩放与加权紧化

记 $I(x)=\int x/(x+s)\,d\rho(s)$、$R(t)=\rho((0,t])$，其中 $\rho$ 是满足 $\int(1+s)^{-1}d\rho(s)<\infty$ 的非零正 Borel 测度。因此 $I(x)>0$ 对所有 $x>0$ 成立。假设在无穷端或零端（任选方向），$I$ 以指数 $\alpha\in(0,1)$ 正则变化。定义尺度归一化测度

$$
\nu_x(E)=\frac{\rho(xE)}{I(x)},\qquad E\subset(0,\infty)\text{ 为 Borel 集},
$$

也就是先把 $s$ 变成 $t=s/x$，再除以 $I(x)$。它的总质量未必有限，但

$$
\int_0^\infty\frac{d\nu_x(t)}{1+t}=1.
$$

故 $\eta_x(dt)=(1+t)^{-1}d\nu_x(t)$ 为概率。再通过变量代换 $y=1/(1+t)$ 把它推前至紧区间 $[0,1]$，记推前测度为 $\tau_x$（每个 $\tau_x$ 集中于 $(0,1)$，两个端点的原子质量均为零，弱极限可能在端点具有原子）。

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

核函数在 $[0,1]$ 连续有界，固定 $\lambda$ 即得到一个连续测试函数。这些极限值足以确定全部弱极限，不需要事先假定累积质量的正则性。

## 83.2 辨认唯一候选弱极限

令

$$
B_\alpha=\int_0^\infty\frac{t^{\alpha-1}}{1+t}\,dt
=\Gamma(\alpha)\Gamma(1-\alpha)>0.
$$

因 $0<\alpha<1$，两端均可积且 Beta 公式适用。定义无穷总质量的正测度 $\nu_*(dt)=B_\alpha^{-1}t^{\alpha-1}dt$，由 $\eta_*=(1+t)^{-1}\nu_*$ 得到概率，再用同一映射推前至 $[0,1]$ 得 $\tau_*$。作变量代换 $t=\lambda u$，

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

沿指定端点取任意尺度序列 $x_n$。紧区间上的概率测度族弱序列紧（可由第74章连续测试函数的可数稠密子集、对角抽取与 Riesz 表示定理证明），故 $\tau_{x_n}$ 存在弱收敛子列；83.1 给其极限满足全部测试读数，因此只能是 $\tau_*$。因为任意尺度序列的每个弱收敛子列都具有同一极限，整个族在该端点弱收敛至 $\tau_*$。如果某一连续测试的收敛失败，可选取误差具有统一正下界的尺度序列，再抽取弱收敛子列，导出矛盾。此论证同时排除了紧化极限的端点原子。

## 83.3 恢复原尺度上的累积质量

现求 $R(x)/I(x)=\nu_x((0,1])$。由 $t\le1$ 等价于 $y\ge1/2$，以及 $d\nu_x(t)=(1+t)d\eta_x(t)$，有

$$
\frac{R(x)}{I(x)}
=\int_{[0,1]}\frac{\mathbf1_{[1/2,1]}(y)}{y}\,d\tau_x(y),
$$

在 $y=0$ 处定义积分函数为零。此函数有界，只有 $y=1/2$ 一个不连续点。采用闭区间 $[1/2,1]$ 而非半开区间 $[1/2,1)$ 不改变每个 $\tau_x$ 的积分，因为 $\tau_x(\{1\})=0$。候选 $\tau_*$ 对该点无原子，因为其对应的 $t=1$ 在 $\nu_*$ 的连续密度下为零测集。由弱收敛的有界测试函数连续几乎处处版本（也可用分段线性连续函数从两侧夹逼指标函数），得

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

于指定端点成立。由于 $I(x)>0$，这同时说明 $R$ 在相应端点最终严格为正；继而由相同比例渐近推出 $R$ 以同一指数 $\alpha$ 正则变化。结合上一章的 Abel 型定理，在每个指定端点分别有如下充要关系：累积质量 $R$ 以指数 $\alpha\in(0,1)$ 正则变化，当且仅当积分部分 $I$ 以该指数正则变化，而且二者总有 $I\sim C_\alpha R$。

## 83.4 全函数表示中的常数和漂移

若已知整个 $F(x)=a+bx+I(x)$ 的正则变化而非仅积分部分，须先确定常数项 $a$ 与漂移系数 $b$ 对渐近首项的影响。

在无穷端，假设 $F$ 以指数 $\alpha\in(0,1)$ 正则变化。因为 $F$ 非减（有理核和漂移都非减），第82章的二进比较给 $F(x)\to\infty$ 及 $F(x)/x\to0$。由 $F(x)\ge bx$ 必有 $b=0$，同时 $a/F(x)\to0$，故 $I(x)\sim F(x)$。由于 $I\sim F$，$I$ 最终为正且继承同一正则变化指数，故 $\rho\ne0$；反演给 $R(x)\sim F(x)/C_\alpha$。

在零端，正则变化同样给 $F(x)\to0$ 及 $x/F(x)\to0$，故 $F(x)\ge a$ 推出 $a=0$，同时 $bx/F(x)\to0$，于是 $I(x)\sim F(x)$，此时同理 $I$ 最终为正并以同一指数正则变化，故可应用反演得到相同比例。反过来，若 $R$ 在无穷端具有该指数并且 $b=0$，或在零端具有该指数并且 $a=0$，由上一章 Abel 方向及相应的小项比较，即得整个 $F$ 的渐近。

例如若无穷端 $F(x)\sim C x^{1/2}(\log x)^2$，$C>0$，则 $b=0$，且 $R(x)\sim(2C/\pi)x^{1/2}(\log x)^2$，因为 $\Gamma(3/2)\Gamma(1/2)=\pi/2$。该例给出了第81章所构造的对数修正函数的 Stieltjes 累积质量渐近式。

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

证明整个函数 $F$ 在无穷或零端具有指数 $\alpha\in(0,1)$ 时，分别推出漂移 $b=0$ 或常数 $a=0$，并由反演推导累积质量比例。

</div>

<div data-mb-exercise="ch83-ex05">

若积分部分 $I(x)\sim A x^{1/3}(\log x)^{-1}$ 当 $x\to\infty$，其中 $A>0$，求 $R(x)$ 首项。若 $I(x)\sim A x^{1/2}|\log x|$ 当 $x\downarrow0$，也求相应首项，并说明两者的正则变化指数。

</div>

[本章习题解答](SOLUTIONS.md#第八十三章)
