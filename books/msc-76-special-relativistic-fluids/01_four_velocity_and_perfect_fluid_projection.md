# 第一章　相对论流体的守恒式怎样分出能量和加速度

在随流体微团运动的参考系里，各方向的压强相同，也没有能量沿某个特定方向流过。换到一个看到微团正在运动的惯性系，能量密度、动量密度与压强分量都要一起变换。用四速度找出微团的时间方向，再把能动量守恒拆成沿流和垂直于流的两部分，就能分别读出能量变化和压强怎样使流体加速。

## 1.1　四速度与共动测量

在 Minkowski 时空开集上取惯性坐标 $(x^0,x^1,x^2,x^3)=(t,x,y,z)$，号差为 $\eta=\operatorname{diag}(-1,1,1,1)$。全书采用 $c=1$ 的无量纲模型。记 $\partial_\mu=\partial/\partial x^\mu$，重复时空指标从 $0$ 求和到 $3$。三速度 $\mathbf v$ 是空间坐标对 $t$ 的导数，满足 $|\mathbf v|<1$。因固有时微分为 $\mathrm d\tau=\sqrt{1-|\mathbf v|^2}\,\mathrm dt$，四速度是

$$
u^\mu=\gamma(1,\mathbf v),\qquad
\gamma=(1-|\mathbf v|^2)^{-1/2},\qquad
u_\mu u^\mu=-1,\quad u^0>0 .
$$

设光滑流体在其共动系中有能量密度 $e>0$、各向同性压强 $p$，并记焓密度 $w=e+p>0$。$e,p,w$ 用同一能量密度单位归一。完美流体模型的假设是共动系无能量流、应力只有各向同性压强。故共动坐标中的能动量张量为 $\operatorname{diag}(e,p,p,p)$。协变地写成

$$
T^{\mu\nu}=(e+p)u^\mu u^\nu+p\eta^{\mu\nu}.
\tag{1.1}
$$

在共动系 $u=(1,0,0,0)$ 时，(1.1) 给出所要求的对角分量。$e,p$ 是共动测量值，任意惯性观察者所用的密度与通量则从整个张量取分量。若模型另外带有守恒的粒子数，记其共动数密度为 $n>0$，粒子流为 $N^\mu=nu^\mu$。[Martí 与 Müller，《Numerical Hydrodynamics in Special Relativity》，第 2 节](https://pmc.ncbi.nlm.nih.gov/articles/PMC5256088/)

## 1.2　用正交投影拆开守恒式

定义沿流导数、膨胀率及四加速度为

$$
D=u^\mu\partial_\mu,\qquad
\theta=\partial_\mu u^\mu,\qquad
a^\nu=D u^\nu.
$$

由 $D(u_\nu u^\nu)=0$ 得 $u_\nu a^\nu=0$。令

$$
P^\alpha{}_\nu=\delta^\alpha{}_\nu+u^\alpha u_\nu,\qquad
P^{\alpha\nu}=\eta^{\alpha\nu}+u^\alpha u^\nu.
$$

$P^\alpha{}_\nu u^\nu=0$，且对任何与 $u$ 正交的 $b$，$P b=b$。所以 $P$ 是投影到共动空间的算子，对任意向量 $b$ 有 $b^\alpha=-u^\alpha(u_\nu b^\nu)+P^\alpha{}_\nu b^\nu$。

**定理 1.1（完美流体的两个投影方程）。** 对 (1.1) 的光滑场，无源的能动量守恒 $\partial_\mu T^{\mu\nu}=0$ 等价于

$$
De+w\theta=0,\qquad
wa^\alpha+P^{\alpha\nu}\partial_\nu p=0.
\tag{1.2}
$$

若另要求 $\partial_\mu N^\mu=0$，相应的粒子数方程是 $Dn+n\theta=0$。

**证明。** 用惯性坐标中的常矩阵 $\eta$ 升指标，乘积法则给出

$$
\partial_\mu T^{\mu\nu}=(Dw+w\theta)u^\nu+wa^\nu+\partial^\nu p.
$$

与 $u_\nu$ 收缩时，前项变号，加速度项为零，末项为 $Dp$。于是收缩结果是 $-Dw-w\theta+Dp=-De-w\theta$。再用 $P^\alpha{}_\nu$ 投影，第一项消去，加速度保持原值，末项为 $P^{\alpha\nu}\partial_\nu p$。若两个投影都为零，由向量分解原散度就是零。粒子数方程来自 $\partial_\mu(nu^\mu)=Dn+n\theta$。$\square$

能量式表示共动能量密度随体积变化而变。动量式由压强梯度在共动空间的分量决定四加速度。模型还须给出状态关系。例如取**正压状态方程** $p=p(e)$，就把压强确定为共动能量密度的函数。若采用依赖共动粒子数的能量关系 $e=\mathscr E(n)$，且规定

$$
p=n\mathscr E'(n)-\mathscr E(n),\qquad \mathscr E'(n)>0,
$$

则 $De+w\theta=\mathscr E'(n)(Dn+n\theta)$，所以在这组状态关系下，沿流的能量式和粒子数式等价。一般模型若另有粒子数，则 $\partial_\mu N^\mu=0$ 是独立要求。

## 1.3　一族加速流怎样由压强梯度支撑

仍用平直时空，在区域 $x>|t|$ 中令 $\ell=\sqrt{x^2-t^2}$，取

$$
u^\mu=(x/\ell,t/\ell,0,0).
$$

它向未来且单位类时，流线满足 $x^2-t^2=\ell^2$。由 $\partial_t\ell=-t/\ell$、$\partial_x\ell=x/\ell$，有 $D\ell=0$。此外

$$
\theta=\partial_t(x/\ell)+\partial_x(t/\ell)=0,\qquad
a^\mu=(t/\ell^2,x/\ell^2,0,0)=\ell^{-1}\partial^\mu\ell .
$$

所以这组流线的局部体积膨胀率为零，却具有非零加速度。若 $e,p$ 只随 $\ell$ 变，能量式立即成立。由于 $D\ell=0$，$\partial^\mu\ell$ 已在共动空间，动量式化为

$$
\frac{\mathrm dp}{\mathrm d\ell}=-\frac{e+p}{\ell}.
$$

若 $p=\kappa e$ 且 $0<\kappa\le1$，给定 $\ell_0>0$ 处的 $e_0>0$，积分得

$$
e(\ell)=e_0\left(\frac{\ell_0}{\ell}\right)^{(1+\kappa)/\kappa}.
$$

此剖面满足 (1.2)，且任何只随 $\ell$ 变的正数密度也满足粒子数式。这里用到的只有惯性坐标中的平直度量及压强梯度。若换成均匀静止背景，下一步就可以检查小扰动沿什么速度传播。[第二章](02_acoustic_characteristics_and_lorentz_velocity_addition.md) 会在指定状态方程后作这一步。

## 习题

<div data-mb-exercise="projection-matrix-for-fixed-speed">

**1.1　手算一个正交投影。** 当 $\mathbf v=(3/5,0,0)$，求 $u^\mu$ 与 $P^\alpha{}_\nu$ 的 $t$–$x$ 块。直接验证该块把 $(u^0,u^1)$ 送到零，并保持向量 $(u^1,u^0)$。

</div>

<div data-mb-exercise="independent-number-conservation">

**1.2　粒子数方程何时需要另加。** 在平直时空取 $u=(1,0,0,0)$、常数 $e=e_0>0$、$p=p_0\ge0$ 和 $n=n_0e^t$，$n_0>0$。检查两种散度 $\partial_\mu T^{\mu\nu}$ 与 $\partial_\mu N^\mu$。本题中未规定 $e$ 与 $n$ 的状态关系。

</div>

<div data-mb-exercise="isentropic-power-density-law">

**1.3　以粒子数写出一条幂律。** 取 $\mathscr E(n)=C n^\Gamma$，$C,\Gamma>0$。由 $p=n\mathscr E'(n)-\mathscr E(n)$ 求 $p$ 与 $w$，再核对能量式如何化成粒子数式。

</div>

<div data-mb-exercise="coordinate-and-proper-acceleration">

**1.4　坐标加速度与固有加速度。** 设 $v=v(t)$ 且只沿 $x$ 方向，$|v|<1$。求 $a^0,a^1$ 以及 $\sqrt{\eta_{\mu\nu}a^\mu a^\nu}$。若 $e,p$ 是常数，动量式对 $v'(t)$ 有什么要求？

</div>

<div data-mb-exercise="steady-shear-perfect-fluid-solution">

**1.5　平行的流线可以有不同速度。** 设 $\mathbf v=(v(y),0,0)$、$|v(y)|<1$，令 $e=e(y)>0$、$n=n(y)>0$，且 $p$ 是满足 $e+p>0$ 的常数。直接核对 (1.2) 和粒子数守恒。这里不额外指定状态方程。

</div>

[查看习题解答](SOLUTIONS.md#第一章)
