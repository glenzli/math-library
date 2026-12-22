# 第十章　局部解能走多远：截断、爆炸与 Lyapunov 界

在每个有界区间上都能解的方程，不一定能沿时间轴一直解下去。没有噪声的方程 $x'=x^2$ 已经说明了这一点：正初值会在有限时刻逃出所有有界区间。可是，系数增长快也不等于解必然爆炸。漂移 $-x^3$ 在远处虽然很大，方向却朝向原点。本章先把不同区间里的解接成一条路径，说明何时真正遇到寿命的边界；再用一个随距离变大的函数判断路径是否可能在有限时间跑到无穷远。关键不是单独给每个系数限速，而是估计它们对同一个函数的合力。

## 10.1 截断：在观察区间外换一个容易解的方程

固定一条布朗运动 $W$ 和确定初值 $x_0\in\mathbb R$，考察
$$
dX_t=b(X_t)\,dt+\sigma(X_t)\,dW_t,\qquad X_0=x_0.
$$
假定 $b,\sigma:\mathbb R\to\mathbb R$ 在每个紧区间上都是 Lipschitz 的，常数可以随区间改变。对任意实数 $R>|x_0|$，令
$$
\pi_R(y)=\max(-R,\min(R,y)),\qquad b_R=b\circ\pi_R,\quad \sigma_R=\sigma\circ\pi_R.
$$
夹取映射 $\pi_R$ 是 $1$-Lipschitz，所以两个截断系数都全局 Lipschitz。由[第九章](09_lipschitz_stochastic_differential_equations.md)定理 9.1，在同一概率空间、同一条 $W$ 上得到全局强解 $X^{(R)}$。记
$$
\tau_R=\inf\{t\ge0:|X^{(R)}_t|\ge R\},\qquad \inf\varnothing=\infty.
$$

**命题 10.1（退出前的解不依赖截断）。** 若 $S>R>|x_0|$，$X^{(R)}$ 与 $X^{(S)}$ 直到第一次退出 $(-R,R)$（包括有限退出端点）都相同，且两条路径退出 $(-R,R)$ 的时刻相同。

**证明。** 令 $\rho$ 为两条路径各自从 $(-R,R)$ 退出的较早时刻，设 $D_t=X^{(R)}_{t\wedge\rho}-X^{(S)}_{t\wedge\rho}$。用[第八章](08_stopped_integrals_local_martingales.md)的停时积分，停下后的漂移差与扩散差都带因子 $\mathbf 1_{\{s\le\rho\}}$，且在停下前两个方程使用相同的原系数。若 $L_R$ 同时控制 $b,\sigma$ 在 $[-R,R]$ 上的 Lipschitz 常数，则对 $t\le T$，由 Cauchy–Schwarz 和 Itô 等距有
$$
\mathbb E|D_t|^2\le 2(T+1)L_R^2\int_0^t\mathbb E|D_s|^2\,ds.
$$
Gronwall 不等式给出 $\mathbb E|D_t|^2=0$。用有理时刻和连续性，停下后的过程几乎必然在所有时刻同时相同；若 $\rho<\infty$，首先到边界的那条路径在端点与另一条相等，因此另一条也到边界。若 $\rho=\infty$，两个退出时刻都是无穷。 $\square$

## 10.2 拼接路径，再问寿命

**定理 10.2（最大局部强解）。** 上述条件下存在路径唯一的最大局部强解，定义在 $0\le t<\tau_\infty$，其中
$$
\tau_\infty=\lim_{R\to\infty,\ R\in\mathbb N}\tau_R.
$$
在 $\{\tau_\infty<\infty\}$ 上有 $\limsup_{t\uparrow\tau_\infty}|X_t|=\infty$。

**证明。** 拼接只取整数半径，因此可在同一满概率事件上使用命题 10.1。$\tau_R$ 也是大半径解第一次到达 $\{-R,R\}$ 的时刻，故 $\tau_R\le\tau_S$；若 $\tau_S<\infty$，则连续性和 $S>R$ 还给出 $\tau_R<\tau_S$。在 $t<\tau_\infty$ 选一个 $R$ 使 $t<\tau_R$ 并定义 $X_t=X_t^{(R)}$。重叠区间上一致，因此这是一条连续路径。每个截断解适应、且 $\{t<\tau_R\}$ 在时刻 $t$ 可判定，因此拼出的过程在其寿命内也适应。各个停下的积分方程相容，正好定义了原方程在这个随机区间上的解。

对任何同一噪声、同一初值的局部解，先沿其寿命用局部化停时截取，再将它和某个截断解共同停在有界区间内；即使因局部化提前停下，命题 10.1 的估计也不变。逐步撤去局部化停时和空间边界，便知两条局部路径在共同寿命内不可区分。若 $\tau_\infty<\infty$，各个 $\tau_R$ 有限且小于 $\tau_\infty$，并且 $|X_{\tau_R}|=R$。这既证明了上极限结论，也排除了把该路径连续延长到有限值的可能。 $\square$

例如 $b(x)=x^2,\sigma=0$ 时，解为 $X_t=x_0/(1-x_0t)$。正初值从下方趋近时间 $1/x_0$ 时，解趋向正无穷；非正初值没有向前爆炸。这里的结论不是“每个轨道都会爆炸”，而是“局部 Lipschitz 本身不能排除这个事件”。

## 10.3 把 Itô 公式用在一个逃逸刻度上

对 $V\in C^2(\mathbb R)$ 定义
$$
LV(y)=b(y)V'(y)+\tfrac12\sigma(y)^2 V''(y).
$$
这里 $LV$ 是 [Itô 公式](07_ito_formula_for_continuous_ito_processes.md)中的漂移项。若 $V$ 随远离原点而趋向无穷，即 $V(y)\to\infty$ 当 $|y|\to\infty$，就可用它度量路径走到了多远。在 Lyapunov 判据里，不要求路径上的 $V$ 本身单调，只要求它的漂移不超过一个可控制的增长率。

**定理 10.3（Lyapunov 防爆炸判据）。** 假设 $V\in C^2(\mathbb R)$ 非负，$V(y)\to\infty$ 当 $|y|\to\infty$，并且存在 $C\ge0$，使对所有 $y$ 有
$$
LV(y)\le C(1+V(y)).
$$
则 $\tau_\infty=\infty$ 几乎必然。更具体地，对 $R>|x_0|$ 和有限 $T\ge0$，
$$
\mathbb P(\tau_R\le T)\le
\frac{e^{CT}(1+V(x_0))}{1+\min\{V(R),V(-R)\}}.
$$

**证明。** 对 $e^{-Cs}(1+V(X_s^{(R)}))$ 在 $T\wedge\tau_R$ 应用 Itô 公式。到达边界前 $LV$ 与截断方程的漂移项相同，折现后的漂移不正。随机积分的被积函数在有界时域和紧区间内有界，故该项的期望为零。因此
$$
\mathbb E\!\left[e^{-C(T\wedge\tau_R)}(1+V(X_{T\wedge\tau_R}^{(R)}))\right]\le 1+V(x_0).
$$
被取期望的变量非负；在 $\{\tau_R\le T\}$ 上，它至少是 $e^{-CT}(1+\min\{V(R),V(-R)\})$，所以得到概率上界。随 $R$ 增大，事件 $\{\tau_R\le T\}$ 单调减到 $\{\tau_\infty\le T\}$，概率上界趋于零。再取整数 $T$ 的可数并即得。 $\square$

**例 10.4（很大的漂移不一定把路径推向外面）。** 对 $dX=-X^3dt+\alpha\,dW$，用 $V(y)=y^2$ 有 $LV(y)=-2y^4+\alpha^2\le\alpha^2$。漂移并非线性增长，方程却没有有限时爆炸。反过来，如果对某个特定的 $V$ 找不到合适的 $C$，只能说这次选的刻度没有给出判据，不能据此断定已经爆炸。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 对 $dX=X^2dt$，分别令 $X_0=1$ 和 $X_0=-1$。解出两条路径并说明各自的最大前向寿命。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 对 $dX=-X^3dt+\sqrt{1+X^2}\,dW$，用 $V(y)=y^2$ 检查防爆炸条件，并给出在 $T$ 前退出 $(-R,R)$ 的概率上界。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 对 $dX=X\,dt+X\,dW$，用 $V(y)=\log(1+y^2)$ 检查防爆炸条件。再独立用 Itô 公式验证其显式解。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 对 $b(y)=1+y^3$、$\sigma(y)=y$ 和 $V(y)=y^2$，检查是否存在 $C\ge0$ 使 $LV(y)\le C(1+V(y))$。这个计算能单独证明爆炸吗？

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 取 $b(y)=y^2$、$\sigma=0$、$x_0>0$。证明 $b_R=b\circ\pi_R$ 是 $2R$-Lipschitz，并对 $R>x_0$ 求截断解第一次到达 $R$ 的时刻。用这些时刻重建原解的寿命。

</div>

## 延伸阅读

Lyapunov 方法的更一般版本见 [Khasminskii，《Stochastic Stability of Differential Equations》](https://link.springer.com/book/10.1007/978-3-642-23280-0)。下一章不让状态走出更大的区间，而是在固定时域上给整条路径换一套概率权重。
