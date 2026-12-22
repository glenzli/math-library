# 第八章　场能流出去、变成热，还是由电流送进来

真空里的电磁场可以把能量从一个位置搬到另一个位置。在导电介质里，同样的场还会推动电流，把场能变成热；一份外加电流则可能向场供能，也可能从场取能。把这三项写在同一条等式里，就能看出为什么电导率增加未必让每个场分量都更快消失，以及怎样在有损耗时仍保留有限传播。

## 8.1 推进方程与散度约束

取不随时间变化的标量材料系数 $\varepsilon(x)>0,\ \mu(x)>0,\ \sigma(x)\ge0$，依次为介电率、磁导率和导电率。假设本章的场和系数足够光滑，可逐点或分布计算；在积分估计中另用相应的有界性条件。记 $J$ 为外加电流，导电电流为 $\sigma E$。推进方程写为
$$
\varepsilon\partial_tE=\nabla\times H-\sigma E-J,\qquad
\mu\partial_tH=-\nabla\times E .
\tag{8.1}
$$
采用 $D=\varepsilon E,\ B=\mu H$，并要求电荷密度满足连续方程
$$
\partial_t\rho+\nabla\cdot(\sigma E+J)=0 .
\tag{8.2}
$$

**命题 8.1（约束沿时间保留）。** 若 (8.1)、(8.2) 成立，则 $\nabla\cdot(\varepsilon E)-\rho$ 和 $\nabla\cdot(\mu H)$ 都不随时间改变。特别地，若初始状态满足两条 Gauss 约束，之后也满足。

**证明。** 对 (8.1) 取空间散度，旋度的散度为零。用材料系数不随时间变化，可把 $\varepsilon E,\mu H$ 整体移入时间导数。电的散度时间导数由 (8.2) 等于 $\partial_t\rho$，磁的散度时间导数为零。初始差值若不是零也不会被这一套推进方程自动纠正。

此处静止材料允许有位置依赖；取散度并没有把 $\varepsilon$ 或 $\sigma$ 从空间微分里移出去。在均匀材料中可另作化简，但在不均匀材料里必须保留 $\nabla\cdot(\sigma E)$ 整项。

## 8.2 局部能量等式与带源估计

记能量密度与通量为
$$
e=\tfrac12(\varepsilon|E|^2+\mu|H|^2),\qquad S=E\times H .
$$

**定理 8.2（导电和外源的能量账）。** 对 (8.1) 的光滑解，
$$
\partial_t e+\nabla\cdot S=-\sigma|E|^2-J\cdot E .
\tag{8.3}
$$
在周期区域，或在边界满足 $n\times E=0$ 的有界区域，净边界通量为零。此时记 $\mathcal E(t)=\int e(t,x)\,dx$；若 $\sigma\ge\sigma_*>0$，有
$$
\mathcal E(T)+\tfrac12\int_0^T\int\sigma|E|^2\,dx\,dt
\le\mathcal E(0)+\frac1{2\sigma_*}\int_0^T\|J(t)\|_2^2\,dt .
\tag{8.4}
$$

**证明。** 分别用 $E,H$ 点乘 (8.1) 并相加，使用 $\nabla\cdot(E\times H)=H\cdot(\nabla\times E)-E\cdot(\nabla\times H)$，即得 (8.3)。周期面通量配对相消；导体式边界上 $(E\times H)\cdot n=(n\times E)\cdot H=0$，也无边界贡献。积分时用 $|J\cdot E|\le\sigma|E|^2/2+|J|^2/(2\sigma)$，即得 (8.4)。$\sigma|E|^2$ 的符号固定；外加电流的项须看 $J,E$ 的相对方向，不能一律称为热。

点值上仍有
$$
|S|\le|E||H|\le\frac{e}{\sqrt{\varepsilon\mu}} .
\tag{8.5}
$$
设 $c_*=\sup_x 1/\sqrt{\varepsilon(x)\mu(x)}<\infty$。如第七章，在一个半径以 $c_*$ 缩小的球上积分 (8.3)，若球内无外源，边界项为 $-\int(S\cdot n+c_* e)$，非正；内部导电项也非正。因而在这样的反向圆锥里，零底部能量无法变成正数。两份解的差采用同一材料系数，此结论也给出它们何时在目标点必须重合。能量通量观念的早期出处见 [Poynting 的原论文](https://doi.org/10.1098/rstl.1884.0016)。

## 8.3 无限增大电导率，不等于任意加快消失

在周期区域取均匀正 $\varepsilon,\mu$、常 $\sigma\ge0$，且 $J=0$。对非零波数 $k$ 的横向电场分量（$k\cdot\widehat E=0$），对 (8.1) 再作一次时间导数并消掉磁场，得到
$$
\partial_t^2\widehat E+\gamma\partial_t\widehat E+\omega_k^2\widehat E=0,\qquad
\gamma=\sigma/\varepsilon,\quad \omega_k=\frac{|k|}{\sqrt{\varepsilon\mu}}.
\tag{8.6}
$$
所用恒等式是 $\nabla\times\nabla\times E=\nabla(\nabla\cdot E)-\Delta E$，横向条件去掉第一项。常系数下初始横向条件由散度方程保持；电场方程中的初速度由 (8.1) 读出，并不是独立任选的边界条件。本节讨论的是属于 (8.1) 的模式，不以二阶方程替代原本的约束。

在 $\gamma>2\omega_k$ 时，根为 $(-\gamma\pm\sqrt{\gamma^2-4\omega_k^2})/2$。较慢的根还可写成
$$
-\frac{2\omega_k^2}{\gamma+\sqrt{\gamma^2-4\omega_k^2}}
\sim-\frac{\omega_k^2}{\gamma}\quad(\gamma\to\infty).
$$
因此这个模态的慢分支在极大电导率时反而趋近零衰减率；某个具体初态也可能恰好不含慢分支。零频又是另一回事：空间均匀的静磁场不会由 $\sigma|E|^2$ 直接扣掉。这就是 (8.4) 控制电场耗散却不等于全能量统一指数趋零的原因之一。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 均匀 $\varepsilon,\sigma$、周期空间、$J=0$ 时，若初始电荷密度满足 Gauss 约束，求 $\rho(t,x)$；说明非零常数电荷背景为何不能出自一个周期 $\varepsilon E$ 的散度。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 取均匀场初值 $E_0,H_0$、常正 $\varepsilon,\mu,\sigma$ 且 $J=0$。写出其时间解以及单位体积能量的极限，核对 (8.3)。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 一个非零横向模态的标量幅度满足 (8.6)，取 $\gamma=5,\omega_k=2$，初值 $u(0)=1,u'(0)=0$。求解并指出长期留下的衰减率。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 给出 (8.5) 取等的全部条件（包含零的情形）。证明均匀无导电介质中，一支纯横向自由平面波的能流方向和能量输运速度满足这一等式。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 对全空间中的光滑有源解，设初始场和整个时间区间内的 $J$ 均支撑在固定半径 $R$ 的球内，且 $c_*<\infty$。应用缩球估计证明时刻 $t$ 的场为零于半径 $R+c_*t$ 之外。

</div>
