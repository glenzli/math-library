# 第三章　怎样从守恒的能量和动量恢复流体状态

在一维惯性坐标里，能量通过一个截面的速率恰好是动量密度；动量的通量则还含有压强。假如已知某点的能量和动量分量，要计算下一步的动量通量，就得先知道这个点的速度与压强。下面先从完美流体张量写出完整的守恒式，再证明能量条件对这些分量有何约束，最后在一个明确的状态方程族中把求速度、恢复共动密度与检验可逆性都算到底。

## 3.1　移动观测者所记录的密度和通量

设速度只沿 $x$，状态只随 $t,x$ 变化。沿用[第一章](01_four_velocity_and_perfect_fluid_projection.md)的记号，定义实验室能量密度 $E=T^{00}$、实验室动量密度 $S=T^{01}$ 与动量通量 $F=T^{11}$。把 $u^\mu=\gamma(1,v,0,0)$ 代入得

$$
E=(e+p)\gamma^2-p,\qquad
S=(e+p)\gamma^2v,\qquad
F=Sv+p.
$$

张量对称使 $S$ 同时是能量通量。$\nu=0,1$ 的两条守恒式和 $\nu=2,3$ 的恒等零式，因而归结为

$$
\partial_t E+\partial_xS=0,\qquad
\partial_t S+\partial_x(Sv+p)=0. \tag{3.1}
$$

这里的守恒指密度在固定空间区间内的变化由两端通量决定。密度本身可以随时间变化。若加入粒子数，实验室数密度为 $\mathcal N=N^0=n\gamma$，满足 $\partial_t\mathcal N+\partial_x(\mathcal N v)=0$。给定 $v$ 后有 $n=\mathcal N\sqrt{1-v^2}$。能量密度之间另有一个无需状态方程的恒等式

$$
E-Sv=(e+p)\gamma^2(1-v^2)-p=e. \tag{3.2}
$$

由此可见，至少在恢复问题中，关键是能否从 $E,S$ 唯一求出 $v$。

## 3.2　主能量条件约束的是能流

给定任一未来向类时向量 $X$，定义它测得的能流向量为 $J^\mu(X)=-T^\mu{}_\nu X^\nu$。主能量条件要求这些 $J(X)$ 都是未来向因果向量，允许零向量。在本书中 $e>0$，故零向量实际不会出现。条件是否成立可以在流体共动系中判断，因为取向保持的 Lorentz 变换保持未来光锥。

**命题 3.1（主能量条件的代数刻画）。** 完美流体在一点满足主能量条件，当且仅当 $|p|\le e$。在本章的一维模型中，这个条件还保证 $E>|S|$。

**证明。** 共动系中 $T^{\mu\nu}=\operatorname{diag}(e,p,p,p)$，降下第二个指标后有 $J(X)=(eX^0,-p\mathbf X)$。未来向类时的 $X$ 满足 $X^0>0$ 与 $|\mathbf X|<X^0$。若 $|p|\le e$，则 $|p|\,|\mathbf X|\le eX^0$ 且 $eX^0>0$。反过来，若 $|p|>e$，可选 $e/|p|<r<1$，令 $X=(1,r,0,0)$；此时 $|J^1|>J^0$。所以条件等价于 $|p|\le e$。

在实验室中令 $X=(1,0,0,0)$，能流为 $(E,S,0,0)$。由 $e+p>0$ 及 $|v|<1$ 得

$$
E-|S|=\frac{e+p}{1+|v|}-p=\frac{e-p|v|}{1+|v|}>0.
$$

最后一步使用 $p\le e$ 和 $e>0$。$\square$

这个检验只用状态点上的 $e,p$。[第二章 §2.3](02_acoustic_characteristics_and_lorentz_velocity_addition.md#23压强的大小并不决定因果声速) 的例子满足 $|p|\le e$，同时给出 $p'(e_0)>1$。因而在检查一个状态方程时，能流条件和线性声速条件各需要一次计算。

## 3.3　常比例状态方程给出显式逆

固定 $0\le\kappa\le1$，取 $p=\kappa e$。由于压强只由 $e$ 决定，(3.1) 与 (3.2) 的恢复问题可以独立于粒子数处理。原始状态取 $e>0,\ |v|<1$。

**定理 3.2（原始状态的光滑恢复）。** 映射 $(e,v)\mapsto(E,S)$ 把上述开区域光滑双射到 $E>0,\ |S|<E$，并具有光滑逆。令 $y=S/E$，则逆为

$$
v=\frac{2y}{1+\kappa+\sqrt{(1+\kappa)^2-4\kappa y^2}},
\qquad e=E-Sv. \tag{3.3}
$$

**证明。** 直接整理正向的表达式得到

$$
E=e\frac{1+\kappa v^2}{1-v^2},\qquad
S=e\frac{(1+\kappa)v}{1-v^2},\qquad
y(v)=\frac{(1+\kappa)v}{1+\kappa v^2}.
$$

分母始终为正，且

$$
y'(v)=\frac{(1+\kappa)(1-\kappa v^2)}{(1+\kappa v^2)^2}>0,\qquad
\lim_{v\to\pm1} y(v)=\pm1.
$$

所以对于任何 $|y|<1$，均有唯一 $|v|<1$。若 $\kappa>0$ 且 $y\ne0$，将等式改写为 $\kappa y v^2-(1+\kappa)v+y=0$，选取在 $y\to0$ 时趋于零的根，再把分子有理化，得 (3.3)。这个式子也给出 $\kappa=0$ 时的 $v=y$ 和 $y=0$ 时的 $v=0$。因为 $|y|<1$，根号内的量严格为正，分母也严格为正；所选分支从 $v=0$ 连续延伸且不能在 $|y|<1$ 时越过 $v=\pm1$。

有了 $v$ 便可令 $e=E(1-yv)$；这是正数。恒等式 $1-yv=(1-v^2)/(1+\kappa v^2)$ 说明它代回正向公式仍得到 $E$，而比值方程保证得到 $S$。显式正逆在各自的开区域内都光滑。$\square$

例如，取 $\kappa=1/3,e=3,v=1/2$，则 $p=1$，正向计算得到 $E=13/3,S=8/3$。反过来，$y=8/13$ 代入 (3.3) 得到 $v=1/2$，于是 $e=13/3-(8/3)(1/2)=3$，动量通量 $F=(8/3)(1/2)+1=7/3$。

参数限制在此处有实际作用。若沿用 $p=\kappa e$ 但取 $\kappa>1$，$y(v)$ 在 $0<v<1/\sqrt\kappa$ 上递增，在 $1/\sqrt\kappa<v<1$ 上递减。峰值 $(1+\kappa)/(2\sqrt\kappa)>1$，而 $v\to1$ 时 $y(v)\to1$。所以在 $1<y<(1+\kappa)/(2\sqrt\kappa)$ 任取一个值，都有两个合法速度；任给 $E>0$，使用 $e=E(1-yv)=E(1-v^2)/(1+\kappa v^2)>0$ 各自恢复密度，得到两个对应同一对 $(E,S)$ 的原始状态。下面最后一题给出一对可直接代回的有理数。这里的定理刻画某点的状态与通量；空间跃断处的演化会另外涉及弱解。

## 习题

<div data-mb-exercise="dust-primitive-recovery">

**3.1　零压尘埃的状态恢复。** 取 $\kappa=0$，给定 $E=5,S=3,\mathcal N=10$，恢复 $e,v,n,p$ 并计算动量通量。

</div>

<div data-mb-exercise="stiff-fluid-exact-recovery">

**3.2　临界刚性状态方程。** 当 $p=e$ 时，证明 $E^2-S^2=e^2$ 和 $v=S/(E+e)$，并给出静止背景的声速。

</div>

<div data-mb-exercise="dominant-energy-failure-near-null-observer">

**3.3　压强过大时如何找到观测者。** 在流体静止系取 $e=1,p=3/2$，选择一个具体的未来向类时向量并算出它所测得的类空间能流。

</div>

<div data-mb-exercise="primitive-inverse-near-energy-boundary">

**3.4　靠近能量边界时的灵敏度。** 把 $v$ 看成 $y=S/E$ 的函数。对于固定 $0\le\kappa<1$，求 $y\to1^{-}$ 时 $dv/dy$ 的极限。比较 $\kappa=1$ 的情形。

</div>

<div data-mb-exercise="superluminal-equation-nonunique-recovery">

**3.5　两个流体状态给出同一守恒数据。** 取 $p=4e,E=1,S=6/5$，求两个 $0<v<1$ 的原始状态并代回正向公式。

</div>

[查看习题解答](SOLUTIONS.md#第三章)
