# 第一章　受热的流体层什么时候可以保持不动

把一层流体夹在两块水平板之间，底板保持较热，顶板保持较冷。温度沿高度逐渐改变时，各处受到的浮力也不同，但压力仍有可能把这种差异平衡掉。若有一股流体从中间向上移动，则它会携带原高度的温度，改变新的收支。先写出不动时的压力和温度，再把移动带来的变化从它们中减出来。

## 1.1 平面流体层的模型和边界

取二维无量纲区域 $\Omega=(\mathbb R/L\mathbb Z)\times(0,1)$，$L>0$。$x$ 水平，$z$ 向上。记速度为 $\mathbf u=(u,w)$，温度为 $T$，压力为 $P$。给定 Prandtl 数 $\mathrm{Pr}>0$ 和 Rayleigh 数 $\mathrm{Ra}>0$。采用 Boussinesq 模型，温度作用于竖直浮力，流体保持不可压缩，
$$
\mathrm{Pr}^{-1}(\partial_t\mathbf u+\mathbf u\cdot\nabla\mathbf u)
=-\nabla P+\Delta\mathbf u+\mathrm{Ra}\,T e_z,\quad
\partial_t T+\mathbf u\cdot\nabla T=\Delta T,\quad
\nabla\cdot\mathbf u=0 .
$$
在 $z=0$ 取 $T=1$，在 $z=1$ 取 $T=0$。两壁用自由滑移且不穿透的速度条件 $w=0$、$\partial_z u=0$，水平所有数据周期。以下推导均对足够光滑、满足这些条件的解进行。

**命题 1.1（静态传导与扰动方程）。** 一组静态解是
$$
\mathbf u_b=0,\qquad T_b=1-z,\qquad P_b=\mathrm{Ra}(z-z^2/2).
$$
令 $\theta=T-T_b$、$p=P-P_b$。那么速度、温度扰动满足
$$
\mathrm{Pr}^{-1}(\partial_t\mathbf u+\mathbf u\cdot\nabla\mathbf u)
=-\nabla p+\Delta\mathbf u+\mathrm{Ra}\,\theta e_z,\qquad
\partial_t\theta+\mathbf u\cdot\nabla\theta=\Delta\theta+w,
$$
且 $\theta$ 在上下壁为零。

**证明。** 对所给传导态，温度线性，故 $\Delta T_b=0$；压力梯度的竖直分量为 $\mathrm{Ra}(1-z)$，恰好平衡基础浮力。代入边界条件也成立。减去这个状态的动量方程，得到第一条扰动式。温度方程中的平流项满足 $\mathbf u\cdot\nabla T=\mathbf u\cdot\nabla\theta-w$，因 $\nabla T_b=-e_z$，且 $\Delta T_b=0$。移项得到温度扰动方程。$\square$

想象一股流体向上移动，即 $w>0$。在温度扰动式中，项 $w$ 使它携带的扰动增温；第一式的 $\mathrm{Ra}\theta$ 又让正温度扰动提供正浮力。扩散与黏性会削弱这一反馈。它会不会主导小扰动，可以由两条平方能量等式开始判断。

## 1.2 边界条件怎样进入能量账

在 $\Omega$ 上记 $\|\cdot\|_2$ 为平方可积范数，$I=\int_\Omega w\theta\,\mathrm dx\,\mathrm dz$。$\|\nabla\mathbf u\|_2^2$ 包含两个速度分量的全部一阶空间导数。

**命题 1.2（速度与温度的收支）。** 在上述扰动模型中，
$$
\frac{1}{2\mathrm{Pr}}\frac{\mathrm d}{\mathrm dt}\|\mathbf u\|_2^2
=-\|\nabla\mathbf u\|_2^2+\mathrm{Ra}\,I,\qquad
\frac12\frac{\mathrm d}{\mathrm dt}\|\theta\|_2^2
=-\|\nabla\theta\|_2^2+I.
$$

**证明。** 分别以 $\mathbf u$ 和 $\theta$ 乘两式并积分。由不可压缩性，两个平流项是 $\nabla\cdot(\mathbf u|\mathbf u|^2/2)$ 和 $\nabla\cdot(\mathbf u\theta^2/2)$，压力项也是一个散度。其横向积分因周期相消，竖直通量因 $w=0$ 而为零。

对动量扩散项分部积分，内部贡献是 $-\|\nabla\mathbf u\|_2^2$。壁上的乘积为 $u\partial_n u+w\partial_n w$，分别由 $\partial_z u=0$ 和 $w=0$ 消失。温度扩散的边界项因 $\theta=0$ 也消失。余下的耦合项正是 $\mathrm{Ra}\,I$ 和 $I$。$\square$

与两条耗散项相比，$I$ 的符号取决于扰动的相对方向。若取 $k=2\pi/L$，则 $w=\cos(kx)\sin(\pi z)$、$u=-(\pi/k)\sin(kx)\cos(\pi z)$ 给出一个满足无散和速度边界的初始场。令 $\theta=w$ 时 $I=\|w\|_2^2=L/4$，令 $\theta=-w$ 时 $I=-L/4$。同样的速度场配上不同的温度扰动，会在能量式中表现出不同的耦合方向。

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 求传导态在顶、底板的压力差 $P_b(1)-P_b(0)$，并求用 $-\partial_zT_b$ 表示的向上热通量。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 将 1.2 节算例的一阶竖直正弦换成 $\sin(m\pi z)$，$m$ 为正整数，保持 $w=\cos(kx)\sin(m\pi z)$。构造对应的水平速度并核对边界。若 $\theta=2w$，求 $I$。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 取初始 $\mathbf u=0$、$\theta=\delta\sin(\pi z)$，其中 $\delta$ 为常数，且与水平方向无关。构造一个随时间保持 $\mathbf u=0$ 的完整扰动解，并写出对应压力。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 形式上把 $\mathrm{Ra}$ 设为零。用能量式判断此时动能能否增加。若初始 $\theta=0$，但 $w$ 非零，求初始的 $\partial_t\theta$。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 证明任意上述无散速度都满足对每个 $z$ 有 $\int_0^L w(x,z)\,\mathrm dx=0$。当 $\theta$ 只依赖 $z$ 时，说明 $I$ 的值。

</div>

[本章习题解答](SOLUTIONS.md#第一章)
