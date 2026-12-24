# 第三十章　高阶零圈附近，可以先把沿圈的面积均匀分开

上一章的奇异集只有一个点，面积极点沿半径积分。这一次整个圆周都是零点：沿法向靠近它时，不同角度可以有不同的发散强度。可以先在每条平行圆上重新分配角度，再用一维坐标变化消去中间那些幂。这两步都必须在零圈的两侧光滑。

**先修。** [曲面对数辛形式的 Moser 方法](19_log_symplectic_surface_moser_and_deformations.md)与[孤立零点的径向模型](29_radial_poisson_singularities_and_log_residue.md)。

## 30.1　重新标记圆周，不移动法向坐标

用 $(-\epsilon,\epsilon)\times(\mathbb R/2\pi\mathbb Z)$ 表示一条带余定向的零圈领圈，$x=0$ 是零圈，$x>0$ 是指定一侧。设 Poisson 张量的消失阶数为整数 $m\ge2$，正则部分的叶面积形式为

$$
\omega=\frac{a(x,\theta)}{x^m}\,dx\wedge d\theta,\qquad a>0
$$

且 $a$ 在整条领圈上光滑。按本书的曲面约定，这对应平滑双向量 $x^m a^{-1}\partial_x\wedge\partial_\theta$；二维中的三向量为零，故不另加 Jacobi 条件。

令

$$
b(x)=\frac{1}{2\pi}\int_0^{2\pi}a(x,s)\,ds,\qquad
\Theta(x,\theta)=\frac1{b(x)}\int_0^\theta a(x,s)\,ds .
$$

将 $\Theta$ 先理解为实直线上的提升，有 $\Theta(x,\theta+2\pi)=\Theta(x,\theta)+2\pi$，且 $\partial_\theta\Theta=a/b>0$。所以 $(x,\theta)\mapsto(x,\Theta)$ 是光滑的领圈微分同胚，在每条圆上取向保持。混合微分 $\partial_x\Theta\,dx$ 和 $dx$ 楔乘后消失，因而

$$
\omega=\frac{b(x)}{x^m}\,dx\wedge d\Theta. \tag{30.1}
$$

这里取的是每条圆的面积系数平均，不是对两个不同的二维坐标任意做算术平均。零圈的位置与余定向都没有动。

## 30.2　用横向小流去掉中间幂

对 $b$ 在零点作有限 Taylor 展开，写

$$
b(x)=b_0+\sum_{j=1}^{m-2}b_jx^j+\rho x^{m-1}+x^mR(x),
\qquad b_0>0 .
$$

**定理 30.1。** 在缩小的双侧领圈上，存在保持角度的横向坐标同位，使 (30.1) 等价于

$$
\omega_*=\left(\frac{b_0}{x^m}+\frac{\rho}{x}\right)dx\wedge d\Theta. \tag{30.2}
$$

此同位在零圈上逐点固定，法向微分为恒等。这里的 $(b_0,\rho)$ 是归一化所得的系数，不先断言它们在任意坐标下都各自不变。

**证明。** 令 $b_*=b_0+\rho x^{m-1}$、$b_t=(1-t)b_*+tb$，在充分小的领圈上 $b_t>0$ 一致成立。定义

$$
F(x)=\sum_{j=1}^{m-2}\frac{b_jx^{j-m+1}}{j-m+1}+\int_0^xR(s)\,ds
$$

（$m=2$ 时和为空）。在两侧 $x\ne0$，$\partial_t\omega_t=d(F\,d\Theta)$，其中 $\omega_t=x^{-m}b_t\,dx\wedge d\Theta$。收缩方程 $\iota_{X_t}\omega_t=-F\,d\Theta$ 由

$$
X_t=-\frac{x^mF(x)}{b_t(x)}\,\partial_x
$$

解出。关键是 $x^mF(x)$ 的各极点项变成 $x^{j+1}$，即使 $x<0$ 也按整次幂光滑，而且至少是二阶消失；光滑积分项也满足这一点。故 $X_t$ 穿过零圈光滑，固定零圈且线性化为零。缩小领圈，流在 $0\le t\le1$ 统一存在，并保持两侧。用 Cartan 公式在正则部分计算 $\frac{d}{dt}\Phi_t^*\omega_t=0$，得 $\Phi_1^*\omega=\omega_*$。逆回光滑 Poisson 张量，等式在零圈处也由连续性成立。$\square$

## 30.3　为何只剩这个中间指标

在 $b_jx^{j-m}$ 中，$j=m-1$ 恰给 $x^{-1}$，其横向原函数是 $\log|x|$。若也用上面的 **纯横向** Moser 方式消去这项，$x^mF(x)$ 将含 $x^m\log|x|$，不再光滑。这个观察只说明当前做法不能继续消项；要证明换任意光滑领圈也无法改掉对数周期，需要下一章的积分检验。

例如 $m=3$ 时，从 $b=3+2x+5x^2$ 起步，只有 $2x$ 是可消的中间项。两侧分别积分会出现有符号的幂次项，但产生坐标变化的是光滑量 $x^3(-2/x)=-2x^2$，因此不需要在奇异圈上硬拼出两张不同的图。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 取 $a(x,\theta)=2+x\sin\theta$。写出 $b$ 和 $\Theta$，直接核对 (30.1)。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 对 $m=3$ 与 $b(x)=3+2x+5x^2$，算出 $F$、$X_t$ 和最终的正规形。核对 $X_t$ 的符号。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 若 $m=2$、$b(x)=1+\rho x+x^2R(x)$，为什么没有要消的中间幂？对应的横向场在 $x=0$ 至少几阶消失？

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 若要求角度重标记保持截面 $\theta=0$，证明补偿 $a(x,\theta)$ 为只依赖 $x$ 的角度变化唯一。去掉截面条件又多了什么自由度？

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 保持本章的 $a>0$，比较 $m$ 为奇数与偶数时原 Poisson 系数在两侧的符号。解释为什么本章的横向流不能更改这个差异。

</div>
