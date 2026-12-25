# 第二十九章　同一块黏弹材料里，为什么慢波和快波看见不同的弹簧

Maxwell 支路在很长时间后会把应力完全释放，所以它的极长波极限是扩散。如果在旁边并联一根不会松弛的弹簧，低频还有恢复力，扩散根便换回一对声学根。这对根在低频和高频的速度、衰减分别由什么决定？把三个状态都保留起来，既能证明没有暗藏的增长模态，又能独立看出慢波感到的是平衡模量，快波感到的是两根弹簧共同的瞬时模量。

## 1　一根平衡弹簧，加一根能松弛的支路

取实数 $E_0,E_1,\rho,a>0$。标准线性固体的应变记为 $\epsilon$，Maxwell 支路应力为 $z$，总应力 $\sigma=E_0\epsilon+z$，方程为
$$
 \epsilon_t=v_x,\qquad
 \rho v_t=(E_0\epsilon+z)_x,\qquad
 z_t=E_1 v_x-a z. \tag{29.1}
$$
两个速度标度记为
$$
 c_0^2=E_0/\rho,\qquad c_\infty^2=(E_0+E_1)/\rho,\qquad
 \Delta_c=c_\infty^2-c_0^2>0 .
$$
当应变先突然变化，Maxwell 弹簧尚来不及释放，应力的瞬时增量由 $E_0+E_1$ 决定；若应变随后保持，$z$ 衰减，极限只剩 $E_0\epsilon$。波传播里会再次出现同样区分，但不能简单用单点的松弛实验直接读出完整频谱。

## 2　先用能量验证符号，再算复根

**命题 29.1（能量耗散、有限传播及模态稳定）。** 对 (29.1)，有
$$
 e=\tfrac12\rho v^2+\tfrac12 E_0\epsilon^2+\tfrac1{2E_1} z^2,\qquad
 j=-v(E_0\epsilon+z),\qquad
 e_t+j_x=-a z^2/E_1 .
$$
且 $|j|\le c_\infty e$，所以传播速度不超过 $c_\infty$。每个非零实波数 $k$ 的所有时间本征值都满足 $\operatorname{Re}s<0$。

**证明。** 三式分别乘 $E_0\epsilon,v,z/E_1$ 后相加，便得能量恒等式。加权 Cauchy–Schwarz 给
$$
 |E_0\epsilon+z|^2\le(E_0+E_1)(E_0\epsilon^2+z^2/E_1).
$$
再与速度配对，用两平方和不等式得到 $|j|\le c_\infty e$；将[上一章的缩区间能量论证](28_maxwell_wave_energy_cone_and_diffusive_scaling.md)的速度换成 $c_\infty$，传播结论随之成立。对于形状 $e^{ikx+st}$ 的复幅值，使用绝对平方的能量并对配对取实部，空间项仅给纯虚数，得到 $2\operatorname{Re}s\,e=-a|z|^2/E_1\le0$。若实部为零，则 $z=0$。第三式给 $ik E_1 v=0$，所以 $v=0$；第二式再给 $\epsilon=0$，与非零模态矛盾。严格性用到了 $k\ne0$ 和 $E_0,E_1,a>0$。$\square$

令未知幅值的顺序为 $(\epsilon,v,z)$，对应的方程矩阵
$$
 \begin{pmatrix}
 s & -ik &0\\
 -ik E_0/\rho &s&-ik/\rho\\
 0&-ik E_1&s+a
 \end{pmatrix}
$$
必须奇异。行列式取零给
$$
 s^3+a s^2+c_\infty^2 k^2 s+a c_0^2 k^2=0. \tag{29.2}
$$
从三变量行列式出来，可避免先除以 $s$ 或 $s+a$ 而误删候选模态。

## 3　两个频率极限：先取哪个尺度，先看见哪个模量

**定理 29.2（低、高波数时间根的渐近）。** 固定正材料参数，令 $k>0$。低波数 $k\downarrow0$ 时，两支声学根和一支恢复根分别为
$$
 \begin{aligned}
 s_\pm(k)&=\pm i c_0 k-\frac{\Delta_c}{2a}k^2+O(k^3),\\
 s_r(k)&=-a+\frac{\Delta_c}{a}k^2+O(k^4).
 \end{aligned} \tag{29.3}
$$
高波数 $k\to\infty$ 时，
$$
 \begin{aligned}
 s_\pm(k)&=\pm i c_\infty k-\frac{a\Delta_c}{2c_\infty^2}+O(k^{-1}),\\
 s_r(k)&\longrightarrow -a c_0^2/c_\infty^2 .
 \end{aligned} \tag{29.4}
$$
这里的两支声学根分别在两端极限邻域中命名，不由此断言中间所有波数上都恰有同一对非实根。

**证明。** 低波数时令 $s=k w$，除以 $k^2$ 后得到 $a(w^2+c_0^2)+k(w^3+c_\infty^2w)=0$。在 $k=0$ 的两个简单根 $w_0=\pm i c_0$ 处用隐函数定理，得
$$
 w'(0)=-\frac{w_0^3+c_\infty^2w_0}{2a w_0}=-\frac{\Delta_c}{2a}.
$$
乘回 $k$ 得声学展开。第三根在 $k=0$ 为 $-a$，对变量 $k^2$ 可解析；在 (29.2) 中隐式求导，分母 $3a^2-2a^2=a^2$，分子 $-a c_\infty^2+a c_0^2=-a\Delta_c$，给导数 $\Delta_c/a$。

高波数仍令 $s=k w$，但除以 $k^3$，令 $\zeta=1/k$，得到 $w^3+c_\infty^2w+\zeta a(w^2+c_0^2)=0$。在 $\zeta=0$，两支波根 $w_0=\pm i c_\infty$ 都是简单根，导数为
$$
 \left.\frac{dw}{d\zeta}\right|_0
  =-\frac{a(w_0^2+c_0^2)}{3w_0^2+c_\infty^2}
  =-\frac{a\Delta_c}{2c_\infty^2}.
$$
所以乘回 $k$ 后给出 (29.4) 的前两根；第三根由三根之和恒为 $-a$ 得到所写极限。$\square$

低波数的相速度极限是 $c_0$，时间衰减首项是二次于 $k$；高波数的相速度极限是 $c_\infty$，时间衰减率趋向有限常数。这里固定的是**实空间波数**，求复时间指数；这不等于固定实时间频率后得到的空间衰减系数。若形式上把 $E_0$ 取零，(29.2) 变成 $s(s^2+a s+c_\infty^2 k^2)$，速度和应力部分正好回到 Maxwell 电报方程；额外的零根来自失去恢复力后可静置的应变。因此不能把 $c_0>0$ 处的低波数展开拿来直接处理 $E_0=0$ 的退化点。

## 习题

<div data-mb-exercise="ch29-ex01">

**29.1　从三式直接得三次式。** 取模态 $e^{ikx+st}$，用 $(\epsilon,v,z)$ 的线性方程计算行列式。然后检查为什么 $E_0=0$ 的三次式多了一个零根。

</div>

<div data-mb-exercise="ch29-ex02">

**29.2　阻尼只作用于一项，为什么非零波数都严格衰减。** 在模态能量恒等式中，先假设 $\operatorname{Re}s=0$，再顺着 (29.1) 说明哪些幅值被迫为零。若 $k=0$，这个证法哪里停住？

</div>

<div data-mb-exercise="ch29-ex03">

**29.3　靠近 $-a$ 的根。** 以 $u=k^2$ 为参数对 (29.2) 隐式求导，求恢复根在 $u=0$ 的导数。为什么这个根的实部在小正 $k$ 时向零移动，却不意味着失稳？

</div>

<div data-mb-exercise="ch29-ex04">

**29.4　独立求第三根的高频极限。** 不用根的和，在有界 $s$ 的尺度将三次式除以 $k^2$，证明存在且仅有一个根趋于 $-a c_0^2/c_\infty^2$。

</div>

<div data-mb-exercise="ch29-ex05">

**29.5　对比两种摩擦尺度。** 取 $E_0=E_1=\rho=1$、$a=2$，写出低、高波数的相速度极限和衰减率的领先项。解释为什么高频相速度与有限传播界相符，却不能仅凭相速度推出传播锥。

</div>

[查看习题解答](SOLUTIONS.md#第二十九章)
