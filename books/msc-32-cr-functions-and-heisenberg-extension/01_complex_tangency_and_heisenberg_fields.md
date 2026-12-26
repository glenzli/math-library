# 第一章　在实超曲面上找出复切方向

把一个全纯函数限制到实超曲面后，可微方向少了一条。仍保留下来的 Cauchy–Riemann 条件，要沿那些经过复数旋转仍保持在切空间里的方向来读。在平直的图超曲面上，这些方向只沿复坐标变化。若超曲面向上弯成抛物面，沿复坐标移动时必须同时修正另一个实坐标。把两条方向场依不同顺序组合，修正量会留下可计算的括号，这也给后面的频率分解指定了符号。

## 1.1 从定义函数取复切空间

在 $\mathbb C^d$ 中写 $z_j=x_j+iy_j$，令

$$
\partial_{z_j}=\tfrac12(\partial_{x_j}-i\partial_{y_j}),\qquad
\partial_{\bar z_j}=\tfrac12(\partial_{x_j}+i\partial_{y_j}).
$$

设 $M$ 在一点附近由实值 $C^2$ 函数 $\rho$ 的方程 $\rho=0$ 给出，并假设 $d\rho\ne0$。在 $p\in M$ 定义其 $(0,1)$ 复切空间为

$$
T_p^{0,1}M=\left\{\sum_{j=1}^{d} a_j\partial_{\bar z_j}:\ a_j\in\mathbb C,
\quad\sum_{j=1}^{d}a_j\rho_{\bar z_j}(p)=0\right\}.
$$

这里用复线性延拓的 $d\rho$ 检查切向性。由于 $\rho$ 为实值，$d\rho(p)\ne0$ 使至少一个 $\rho_{\bar z_j}(p)$ 非零，故复切空间的复维数为 $d-1$。它的共轭是 $T_p^{1,0}M$。对 $f\in C^1(M)$，若 $\bar Lf=0$ 对每个取值于 $T^{0,1}M$ 的局部向量场 $\bar L$ 成立，称 $f$ 是 **CR 函数**。

**引理 1.1（全纯限制）。** 若 $F$ 在 $M$ 某点的环境开邻域内全纯，则局部限制 $f=F|_M$ 满足 CR 方程。

**证明。** 对切向的 $\bar L$，求限制的切向导数等于先对环境函数求导再限制。又 $\bar L$ 是环境的 $\partial_{\bar z_j}$ 的线性组合，各 $\partial_{\bar z_j}F$ 均为零，所以 $\bar Lf=0$。$\square$

## 1.2 图超曲面上的切向算子

在 $\mathbb C^2$ 中写 $z=x+iy$、$w=t+is$，给定实值 $C^2$ 函数 $\phi(z)$，考虑

$$
M_\phi=\{(z,w):s=\phi(z)\},
\qquad \Psi(z,t)=(z,t+i\phi(z)).
$$

**命题 1.2（图坐标的 CR 向量场）。** 在 $(z,t)$ 坐标下，$(0,1)$ 方向由

$$
\bar L_\phi=\partial_{\bar z}-i\phi_{\bar z}\partial_t
$$

张成。其共轭是 $L_\phi=\partial_z+i\phi_z\partial_t$。

**证明。** 在图坐标中，环境全纯坐标函数限制为 $z$ 和 $w=t+i\phi(z)$。若切向量 $A=a\partial_z+b\partial_{\bar z}+c\partial_t$ 的环境像是 $(0,1)$ 型，它必须消去 $z$ 和 $w$。反过来，这两个坐标的微分同时为零就消除了环境向量的全部 $(1,0)$ 系数，因此也足够。第一式强制 $a=0$；第二式给出 $c+i b\phi_{\bar z}=0$。于是 $A=b\bar L_\phi$。共轭给出另一个方向。$\square$

**命题 1.3（复切向量场的括号）。** 图坐标中 $[L_\phi,\bar L_\phi]=-2i\phi_{z\bar z}\partial_t$，其中 $[L,\bar L]f=L(\bar Lf)-\bar L(Lf)$。

**证明。** $\phi$ 与 $t$ 无关，因此只需对两个 $\partial_t$ 的系数作 $z$ 或 $\bar z$ 导数。相减得 $-i\partial_z\phi_{\bar z}-i\partial_{\bar z}\phi_z=-2i\phi_{z\bar z}$，混合偏导相等由 $C^2$ 保证。$\square$

当 $\phi=0$ 时，$\bar L_\phi=\partial_{\bar z}$，括号为零。对 $\phi(z)=|z|^2$，$\phi_{\bar z}=z$、$\phi_{z\bar z}=1$，可得到常数非零的竖直括号。

## 1.3 Heisenberg 超曲面的实方向

从现在起取 $\phi=|z|^2$，即 $M=\{\operatorname{Im}w=|z|^2\}$。该超曲面以 $(z,t)\in\mathbb C\times\mathbb R$ 参数化，称为这里的 **Heisenberg 边界**。其 CR 算子与两个实切方向为

$$
\bar L=\partial_{\bar z}-iz\partial_t,\quad L=\partial_z+i\bar z\partial_t,
\qquad X=L+\bar L=\partial_x+2y\partial_t,\quad Y=i(L-\bar L)=\partial_y-2x\partial_t.
$$

直接计算得 $[X,Y]=-4\partial_t$。实一形式 $\theta=dt-2y\,dx+2x\,dy$ 消去 $X,Y$，且 $d\theta=4\,dx\wedge dy$。于是 $\theta\wedge d\theta=4\,dt\wedge dx\wedge dy$ 处处非零。这说明实切平面 $\ker\theta$ 是接触平面，括号会补出竖直方向。对 CR 方程而言，$2\bar L=X+iY$，所以恰用这两个水平导数的一个复线性组合。

例如取整函数 $F(z,w)=z e^{iw}$，在 $M$ 上的读数为 $f(z,t)=z e^{it-|z|^2}$。直接微分得到 $\partial_{\bar z}f=-z f$ 与 $-iz\partial_t f=z f$，从而 $\bar Lf=0$。这种竖直振荡和横向 Gaussian 的配对将用于第二章。

## 习题

<div data-mb-exercise="cr-01-quadratic-model">

**1.1　两种二次图。** 分别取 $\phi=2|z|^2$ 和 $\phi=\operatorname{Re}z^2$，计算 $\bar L_\phi$ 与 $[L_\phi,\bar L_\phi]$。判断在哪一种情形下两条复切方向的括号恒为零。

</div>

<div data-mb-exercise="cr-01-coordinate-traces">

**1.2　全纯坐标及其共轭的限制。** 在 Heisenberg 模型上直接计算 $\bar L(z^2(t+i|z|^2))$ 与 $\bar L(t-i|z|^2)$，说明哪个限制函数满足 CR 方程。

</div>

<div data-mb-exercise="cr-01-real-bracket">

**1.3　把括号落到一个点上。** 从 $X,Y$ 的实坐标公式计算 $[X,Y]$。写出 $X,Y,\theta$ 在 $(x,y,t)=(1,0,0)$ 的读数，并逐个验证 $\theta(X)=\theta(Y)=0$、$\theta([X,Y])=-4$。

</div>

<div data-mb-exercise="cr-01-quartic-graph">

**1.4　四次图的退化点。** 取 $\phi(z)=|z|^4$，求 $\bar L_\phi$ 与复括号。在哪些点可用这一阶括号补出竖直方向？

</div>

<div data-mb-exercise="cr-01-remove-harmonic-term">

**1.5　去掉图上的调和二次项。** 取 $\phi(z)=|z|^2+\operatorname{Re}z^2$。证明环境坐标变换 $(z,w)\mapsto(z,w-iz^2)$ 把这个图超曲面送到 Heisenberg 模型，写出图上的 $t$ 坐标怎样改变，并计算原图的复括号。

</div>
