# 第二十九章　边界通量略有起伏时，内部离球的 Hessian 还有多远

若边界斜率完全一样，上一章的证明把解锁定成球上的二次抛物面。若实测斜率只有很小的起伏，直接重复最大值原理只能得到一个粗糙上界，不能告诉我们 Hessian 偏离了多少。本章将次调和量的 Laplace 算子乘上扭转解，恰好得到能沿整条边界读出的非负积分。它可以控制离边界有一定距离的内部误差，但并不自动给出边界本身的形状距离。

## 29.1 一条带符号通量的等式

沿用[上一章](28_serrin_torsion_rigidity_by_p_function.md)的记号和假设：$-\Delta u=1$，$u|_{\partial\Omega}=0$，$q=-\partial_\nu u$。定义
$$
H=D^2u+\frac1n I,\qquad W=\int_\Omega u|H|^2\,dx.
$$
$W$ 给内部等向 Hessian 的偏差加权，而且 $u>0$，所以 $W=0$ 对应处处无偏差。

**定理 29.1（通量读数与 Hessian 亏量）。** 对任意 $a\in\mathbb R^n$ 和实常数 $h$，
$$
2W=\int_{\partial\Omega}(q^2-h)
\left(q-\frac{(x-a)\cdot\nu}{n}\right)dS.
\tag{29.1}
$$

**证明。** 令 $P=|\nabla u|^2+2u/n$。Green 第二恒等式给
$$
\int_\Omega u\Delta P+\int_\Omega P
=\int_{\partial\Omega}q^3\,dS .
$$
的确，边界项 $u\partial_\nu P-P\partial_\nu u$ 只留下 $q^3$。由 $\Delta P=2|H|^2$ 识别第一项，由能量等式和 Pohozaev 恒等式得 $\int_\Omega P=n^{-1}\int_{\partial\Omega}q^2(x-a)\cdot\nu\,dS$。合并即得 $h=0$ 的情形。又因 $\int_{\partial\Omega}q=|\Omega|=\int_{\partial\Omega}(x-a)\cdot\nu/n$，减去任一常数 $h$ 都不改变右侧。

## 29.2 从通量振幅到内球上的上界

令 $h$ 为 $q^2$ 最大最小值的中点，记 $\delta=\|q^2-h\|_\infty=\tfrac12\operatorname{osc}_{\partial\Omega}(q^2)$。设 $R_a=\sup_{x\in\partial\Omega}|x-a|$。由 (29.1)、$q\ge0$ 与散度积分可得
$$
2W\le \delta\left(|\Omega|+\frac{R_a}{n}|\partial\Omega|\right).
\tag{29.2}
$$
若相对 $a$ 的外法向支撑量 $(x-a)\cdot\nu$ 非负，例如 $\Omega$ 关于 $a$ 星形，则两项的积分各是 $|\Omega|$，上界改进成 $W\le\delta|\Omega|$。不要求星形时，不能直接把支撑量的绝对值积分写成体积。

在 $\Omega_d=\{x\in\Omega:\operatorname{dist}(x,\partial\Omega)\ge d\}$（$d>0$）上，将 $u$ 与以 $x$ 为心、半径 $d$ 的球的扭转解比较。球上的差为调和函数，边界上非负，所以 $u(x)\ge d^2/(2n)$。代入权重即得
$$
\int_{\Omega_d}|H|^2\,dx\le \frac{2n}{d^2} W.
\tag{29.3}
$$
进一步，每个 $H_{ij}$ 都调和，因为 $\Delta u=-1$；故 $|H|^2$ 次调和。若 $\overline B(x_0,2r)\subset\Omega$，则 $B(x_0,r)\subset\Omega_r$。对任意 $x\in B(x_0,r/2)$，在 $B(x,r/2)\subset B(x_0,r)$ 用均值不等式，得到
$$
|H(x)|^2\le\frac{2n W}{r^2|B(0,r/2)|}.
\tag{29.4}
$$
这里的尺度因子说明，越接近边界，不能仅用这个内估计给同样强的结论。要把 $W$ 变成边界的 Hausdorff 误差，还需控制边界几何和非退化性；(29.1) 本身没有给出这种控制。

## 29.3 用椭圆检查亏量确会出现

平面椭圆 $x^2/a^2+y^2/b^2<1$ 的解为 $u=C(1-x^2/a^2-y^2/b^2)$，其中 $C=(2/a^2+2/b^2)^{-1}$。令 $A=a^{-2},B=b^{-2}$，则 $H=\operatorname{diag}(C(B-A),C(A-B))$ 是常矩阵，且 $\int_\Omega u=\pi ab C/2$，因此
$$
W=\pi ab C^3(A-B)^2.
\tag{29.5}
$$
这既在圆盘情形消失，又为任意非圆椭圆严格正。边界方面可以完全不对 Hessian 求导地验算同一个值：用参数 $x=a\cos t,y=b\sin t$，把法向通量和支撑量写成两个三角多项式的函数。下面的题目要求把两条路线真正算到一起。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 若 $m\le q^2\le M$，证明常数 $h$ 的最佳一致误差是 $(M-m)/2$，并说明改变中心 $a$ 不改变 (29.1) 右端的积分值。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 假设相对某个中心外法向支撑量非负，且边界上 $q\in[Q(1-\varepsilon),Q(1+\varepsilon)]$，其中 $Q>0,0\le\varepsilon<1$。用最优常数给出 $W$ 的上界。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 在 (29.5) 的椭圆上以原点作中心，令 $G=A\cos^2t+B\sin^2t$。写出 $q, x\cdot\nu,ds$，从 (29.1) 的 $h=0$ 版本重算 $W$。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 取面积不变的轴长 $a=Re^t,b=Re^{-t}$。求 $W$ 当 $t$ 近零时的主项，并与一致误差 $\delta=\tfrac12\operatorname{osc}(q^2)$ 的阶比较。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 在 (29.4) 的内球，让 $v(x)=u(x)+|x|^2/(2n)$，以 $x_0$ 处的切仿射函数 $L$ 近似 $v$。给出 $|v(x)-L(x)|$ 关于 $|x-x_0|$ 和 $W$ 的点态上界。

</div>
