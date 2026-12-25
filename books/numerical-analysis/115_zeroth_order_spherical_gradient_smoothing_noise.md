# 第一百一十五章 球面随机方向梯度、球体平滑与噪声界

在只能查询函数值的优化问题中，逐坐标差分需要随维数增长的评价次数。随机方向允许每次只查询两个点；代价是梯度估计的方差。这里将平滑偏差、随机方差和观测误差分别量化，并在下一章利用正交方向降低方差。估计器的平均值对应球体平均后的目标，不一定是原函数梯度；有限查询步长与观测精度因此分别决定可达到的偏差与噪声水平。

## 115.1 球体平滑与双点估计

设 $d\ge1$，$f:\mathbb R^d\to\mathbb R$ 连续可微，梯度满足

$$
\|\nabla f(x)-\nabla f(y)\|\le L\|x-y\|.
$$

取 $\delta>0$，以 $\omega_d$ 表示单位球 $B_d$ 的体积，定义 $f_\delta(x)=\omega_d^{-1}\int_{B_d} f(x+\delta z)\,dz$。令 $u$ 服从单位球面均匀分布，定义中心差商及估计

$$
D_\delta(x;u)=\frac{f(x+\delta u)-f(x-\delta u)}{2\delta},
\qquad G_\delta(x;u)=dD_\delta(x;u)u.
$$

这两个查询关于 $x$ 对称，加入函数值常量不影响估计。

**定理（球面估计的期望）。** 有

$$
\mathbb E G_\delta(x;u)=\nabla f_\delta(x),
\qquad \|\nabla f_\delta(x)-\nabla f(x)\|\le L\delta\frac{d}{d+1}.
$$

**证明。** 紧球上连续梯度允许逐分量在积分内微分。对 $z$ 使用散度定理，并利用球面面积 $d\omega_d$，得

$$
\nabla f_\delta(x)=\frac1{\delta\omega_d}\int_{\partial B_d}f(x+\delta u)u\,dS(u)
=\frac d\delta\mathbb E[f(x+\delta u)u].
$$

球面分布关于 $u\mapsto-u$ 不变，因此第二个函数值的期望恰为第一项的反向量，得到中心差商公式。$d=1$ 时同一公式由一维微积分基本定理成立。再由梯度 Lipschitz 条件及球内均匀随机半径分布 $\mathbb P(\|z\|\le t)=t^d$ 得

$$
\|\nabla f_\delta-\nabla f\|
\le L\delta\,\mathbb E_{B_d}\|z\|
=L\delta\frac d{d+1}.
$$

若进一步假设 $f\in C^2$、Hessian 在算子范数下具有 Lipschitz 常数 $M$，沿线段积分得

$$
\|\nabla f(x+\delta z)-\nabla f(x)-\delta\nabla^2 f(x)z\|
\le \frac{M\delta^2}{2}\|z\|^2.
$$

均匀球体关于原点对称，所以线性项消失，从而偏差还有二阶界 $M\delta^2d/[2(d+2)]$。这里估计的是平滑梯度，而不是宣称有限差分对原始梯度无偏。

## 115.2 随机方向的理想方差

暂且用真方向导数替代差商，记 $g=\nabla f(x)$ 及 $G_0=d\langle g,u\rangle u$。球面的坐标反射与置换对称性给出 $\mathbb E uu^T=I/d$。因此

$$
\mathbb E G_0=g,\quad
\mathbb E\|G_0\|^2=d\|g\|^2,\quad
\mathbb E\|G_0-g\|^2=(d-1)\|g\|^2.
$$

维数因子并非差分误差，即使方向导数完全精确也存在。

进一步求协方差。$d\ge2$ 时写 $a=\mathbb E u_1^4$、$b=\mathbb E u_1^2u_2^2$，由旋转对称性与奇项期望为零，

$$
a=\mathbb E\left(\frac{u_1+u_2}{\sqrt2}\right)^4
=\frac{2a+6b}{4}.
$$

又因 $\sum_i u_i^2=1$，有 $da+d(d-1)b=1$，故 $a=3/[d(d+2)]$、$b=1/[d(d+2)]$。将 $g$ 旋到第一坐标轴，比较对角元可得

$$
\mathbb E[G_0G_0^T]=\frac d{d+2}(\|g\|^2 I+2gg^T).
$$

$G_0$ 的协方差由此减去 $gg^T$。当 $d=1$，$G_0=g$ 恒成立，矩阵公式也成立。

## 115.3 有界误差没有无偏假设

每次查询实际返回 $\tilde f(y)=f(y)+\xi$，其中 $|\xi|\le\nu$。误差可以依赖于方向、查询位置及历史；下文只假设误差可测，不假设均值为零。令 $\widetilde D_\delta$ 和 $\widetilde G_\delta$ 表示上述双点估计的带误差版本。由线段积分，

$$
|D_\delta(x;u)-\langle g,u\rangle|
\le\frac1{2\delta}\int_{-\delta}^\delta L|t|\,dt
=\frac{L\delta}2.
$$

故定义 $e=L\delta/2+\nu/\delta$ 后，总差商误差不超过 $e$。直接平方并使用 $(a+b)^2\le2a^2+2b^2$，得到

$$
\mathbb E\|\widetilde G_\delta\|^2
\le 2d\|g\|^2+2d^2e^2.
$$

对均值误差可以得到比逐样本界更强的结论。噪声差商为 $\eta=(\xi_+-\xi_-)/(2\delta)$，满足 $|\eta|\le\nu/\delta$。对于任意单位向量 $v$，

$$
|v^T\mathbb E(d\eta u)|
\le d\frac{\nu}{\delta}\mathbb E|v^T u|
\le \sqrt d\frac{\nu}{\delta}.
$$

最后一步是 Cauchy–Schwarz 不等式和 $\mathbb E(v^Tu)^2=1/d$。取单位向量上确界，结合平滑偏差，得到

$$
\|\mathbb E\widetilde G_\delta-g\|\le B,
\qquad B=L\delta+\sqrt d\frac{\nu}{\delta}.
$$

当 $\nu>0$ 时，该上界关于 $\delta$ 的最小值为 $2\sqrt{L\sqrt d\nu}$，在 $\delta=\sqrt{\sqrt d\nu/L}$ 取得（$L>0$）。仅减小差分半径不会消除固定噪声，反而可能使误差发散。

## 115.4 二次函数例子

取 $f(x)=x^THx/2+c^Tx+r$，$H=H^T$。中心差商对方向导数精确，球体平滑仅增加常数 $\delta^2\operatorname{tr}H/[2(d+2)]$；这个常数来自 $\mathbb E_{B_d}zz^T=I/(d+2)$。例如二维 $f(x)=\|x\|^2/2$ 在 $x=(1,0)$ 上，对 $u=(\cos\theta,\sin\theta)$，估计为 $(2\cos^2\theta,2\cos\theta\sin\theta)$。均值是 $(1,0)$，方差迹为 $1$，且与 $\delta$ 无关。由此可见，减小半径不能降低理想随机方向的方差；需要改变采样方案。

## 习题

<div data-mb-exercise="ch115-ex01">

设 $d=1$。从微积分基本定理直接验证球体平滑梯度公式，写出无噪声估计的方差。

</div>

<div data-mb-exercise="ch115-ex02">

设 $f(x)=x_1^3$。在任意点精确求球面中心差分梯度估计的期望，再与球体平滑梯度比较；此例是否满足全局 Lipschitz 梯度假设？

</div>

<div data-mb-exercise="ch115-ex03">

对 $d\ge2$、$g\ne0$，求理想估计协方差的沿 $g$ 特征值与垂直特征值，并验证总方差。

</div>

<div data-mb-exercise="ch115-ex04">

设 $f=0$，两次查询误差分别为 $\nu\operatorname{sgn}(u_1)$ 与其负数。求噪声估计的均值方向及长度，用已证球面四阶矩给出长度下界，说明其维数阶。

</div>

<div data-mb-exercise="ch115-ex05">

若观测误差上界为 $\nu$，且球体平滑梯度偏差有界于 $M\delta^2/2$（$M>0$），求 $M\delta^2/2+\sqrt d\nu/\delta$ 在 $\nu>0$ 时的最优半径及最小值。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十五章)
