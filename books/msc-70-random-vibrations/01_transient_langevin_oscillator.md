# 第一章　每一记随机力怎样进入位移

把弹簧振子固定在平衡位置，随后让随机激励开始作用。刚开始时，激励先改变速度，再通过速度影响位移，所以两种读数的波动不会同时达到相同的尺度。如果知道一记单位脉冲经过若干秒后能留下多大的位移，就能把不同时刻的脉冲汇集起来，并算出早期波动的具体增长速度。

## 1.1 用布朗增量表示随机力

设质量取为单位值，位移为 $q_t$，速度为 $v_t$。令自然角频率 $\omega_0>0$，阻尼系数写成 $2\gamma$，其中 $\gamma>0$。用一维标准布朗运动 $W_t$ 和振幅 $\sigma>0$ 表示力在短时区间内的随机冲量。模型为
$$
\mathrm dq_t=v_t\,\mathrm dt,\qquad
\mathrm dv_t=-(\omega_0^2q_t+2\gamma v_t)\,\mathrm dt+\sigma\,\mathrm dW_t.
$$
标准布朗增量 $W_{t+h}-W_t$ 的均值为零、方差为 $h$。公式中的随机项由 Itô 积分解释，不需要给 $W$ 定义逐点时间导数。

令 $X_t=(q_t,v_t)^\top$，并写
$$
A=\begin{pmatrix}0&1\\-\omega_0^2&-2\gamma\end{pmatrix},\qquad b=\begin{pmatrix}0\\1\end{pmatrix}.
$$

**定理 1.1（线性随机方程的响应）。** 对确定初值 $X_0$，该方程的连续解唯一，且
$$
X_t=e^{tA}X_0+\sigma\int_0^t e^{(t-s)A}b\,\mathrm dW_s .
$$

**证明。** 对 $e^{-tA}X_t$ 使用 Itô 乘积公式。矩阵 $e^{-tA}$ 为确定的连续可微函数，其求导产生 $-A$，与 $X_t$ 的漂移项相消，也没有二次变差项。因此 $\mathrm d(e^{-tA}X_t)=\sigma e^{-tA}b\,\mathrm dW_t$。右边有在每个有限区间平方可积的确定函数，积分后再乘 $e^{tA}$ 即得表达。反向应用同一计算可核对直接定义出的表达满足原方程。任意满足方程的连续解都给出相同的积分等式，故唯一。$\square$

## 1.2 单位初速度的三种衰减

写 $e^{tA}b=(g(t),g'(t))^\top$，则 $g$ 解
$$
g''+2\gamma g'+\omega_0^2g=0,\qquad
g(0)=0,\quad g'(0)=1.
$$
这个函数给出从零位移和单位初速度出发的位移，可以看成一记单位力冲量的后续响应。三种阻尼下分别为
$$
g(t)=
\begin{cases}
e^{-\gamma t}\sin(\nu t)/\nu,&\gamma<\omega_0,\ \nu=\sqrt{\omega_0^2-\gamma^2},\\
t e^{-\gamma t},&\gamma=\omega_0,\\
e^{-\gamma t}\sinh(\mu t)/\mu,&\gamma>\omega_0,\ \mu=\sqrt{\gamma^2-\omega_0^2}.
\end{cases}
$$
这些式子由特征方程根 $-\gamma\pm\sqrt{\gamma^2-\omega_0^2}$ 和两个初始条件得到。过阻尼时 $\mu<\gamma$，故两个指数都衰减。由通解可知这三种情形下 $e^{tA}$ 的每个分量都衰减到零。临界情形出现 $t e^{-\gamma t}$，它与另外两式在频率参数趋零时的极限吻合。

## 1.3 位移方差为何比速度方差晚出现

**命题 1.2（暂态的二阶矩）。** 设初值确定，集合平均减去以后，有
$$
\operatorname{Var}q_t=\sigma^2\int_0^t g(s)^2\,\mathrm ds,\quad
\operatorname{Var}v_t=\sigma^2\int_0^t g'(s)^2\,\mathrm ds,\quad
\operatorname{Cov}(q_t,v_t)=\frac{\sigma^2}{2}g(t)^2.
$$
当 $t\downarrow0$，前两项分别为 $\sigma^2t^3/3+O(t^4)$ 和 $\sigma^2t+O(t^2)$。

**证明。** 扣除确定的均值 $e^{tA}X_0$ 后，定理 1.1 的两个分量分别是以 $g(t-s)$ 和 $g'(t-s)$ 为核的同一个布朗积分。Itô 等距给出两个方差。对两个权重作极化，得到协方差为 $\sigma^2\int_0^t gg'=\sigma^2g(t)^2/2$。由 $g(0)=0$、$g'(0)=1$ 与光滑性，$g(s)^2=s^2+O(s^3)$、$g'(s)^2=1+O(s)$。分别积分得到小时间展开。$\square$

速度方差的一次项来自激励直接进入速度方程。位移需要再对速度积分，所以出现三次项。若改变确定的初始位移或速度，均值随之改变，这些暂态二阶矩则保持原值。

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 取 $\omega_0=\gamma=2$。写出 $g(t)$ 与 $g'(t)$，核对 $t=0$ 的两个初始条件，并求 $g''(0)$。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 设 $\gamma<\omega_0$。在 $t=\pi/\nu$ 时，求 $\operatorname{Cov}(q_t,v_t)$。说明在该时刻两方差是否为零。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 由响应方程求确定均值的位移，写成 $q_0[g'(t)+2\gamma g(t)]+v_0g(t)$，并核对初值。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 求 $\lim_{t\downarrow0}\operatorname{Cov}(q_t,v_t)/t^2$。若将 $\sigma$ 加倍，三个暂态二阶矩分别怎样变化？

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 取 $\omega_0=2,\gamma=5/2$。把过阻尼时的 $g$ 写成两个指数的差，指出长时响应中衰减较慢的是哪一项。

</div>

[本章习题解答](SOLUTIONS.md#第一章)
