# 第七十七章　归一化 Loewner 映射链与二阶系数估计

上一章的演化映射 $\varphi_{s,t}$ 在原点的导数为 $e^{-(t-s)}$。为从长期演化构造归一化单叶映射，本章首先证明补偿原点导数衰减后的映射具有局部一致极限，并满足 Loewner 链的组合关系及像域包含性。进而，通过分析微分方程的 Taylor 系数，建立归一化映射二阶系数与驱动函数一阶系数的带权积分公式及其等号刻画。

## 77.1 重标度演化的局部一致收敛

沿用[第七十六章](76_radial_loewner_evolution_and_straight_slit_flows.md)对连续驱动 $p$ 的假设。固定 $s\ge0$，记 $w(t)=\varphi_{s,t}(z)$。若 $z\ne0$，由唯一性解不会在有限时间到达零。令 $r(t)=|w(t)|$、$J(r)=r/(1-r)^2$。由式（76.3），
$$
 \frac d{dt}\log J(r(t))
   =-\frac{1+r(t)}{1-r(t)}\operatorname{Re}p(w(t),t)\le-1.
$$
积分得 $J(r(t))\le e^{-(t-s)}J(|z|)$，同时 $r(t)\le J(r(t))$。对于 $z=0$，相应估计亦成立，因为此时演化轨迹恒为零。

**定理 77.1（归一化链的构造）。** 对每个 $s\ge0$，极限
$$
 f_s(z)=\lim_{t\to\infty} e^t\varphi_{s,t}(z)
 \tag{77.1}
$$
在 $\mathbb D$ 中局部一致存在。每个 $f_s$ 全纯单射，且 $f_s(0)=0,f_s'(0)=e^s$。此外，对 $s\le t$，
$$
 f_t\circ\varphi_{s,t}=f_s,\qquad f_s(\mathbb D)\subseteq f_t(\mathbb D).
 \tag{77.2}
$$

**证明。** 固定 $0<r<1$，考察 $|z|\le r$ 的初值。定义 $v(t)=e^{t-s}w(t)$，由上述径向估计得 $|v(t)|\le J(r)$。又因 $|w(t)|\le r$，应用式（76.3）得到
$$
 |v'(t)|=|v(t)|\,|1-p(w(t),t)|
 \le \frac{2J(r)^2}{1-r}\,e^{-(t-s)}.
$$
右端为对终止时间可积且与初值无关的上界。因此 $v(t)$ 在闭圆盘 $|z|\le r$ 上随时间一致满足 Cauchy 收敛条件，故其极限存在；再乘以 $e^s$ 即得式（77.1）。各近似映射均全纯且单射，局部一致极限全纯，由式（76.2）及 Cauchy 公式知其原点导数为 $e^s$，从而非恒定。为证单射，固定 $z_0$，考察近似映射之差 $e^t(\varphi_{s,t}(z)-\varphi_{s,t}(z_0))$，该函数在 $\mathbb D\setminus\{z_0\}$ 上无零点。由 [Hurwitz 定理](12_normal_families_and_hurwitz.md)，其非恒零的极限在同一集合上仍无零点，故 $f_s$ 为单射。

对任意 $u\ge t$，组合律给 $\varphi_{s,u}=\varphi_{t,u}\circ\varphi_{s,t}$。将两边乘 $e^u$ 后取 $u\to\infty$，得到等式（77.2），并由 $\varphi_{s,t}(\mathbb D)\subseteq\mathbb D$ 得到像域的包含关系。

演化映射与归一化映射链具有不同的像域性质：$\varphi_{s,t}$ 是圆盘自映射，而归一化链 $f_t$ 所对应的像域随时间递增。二者通过式（77.2）的函数复合关系相联系。

## 77.2 二阶系数的时间积分公式与等号判据

将驱动展开为 $p(z,t)=1+b_1(t)z+\cdots$，并将 $f_0$ 展开为 $f_0(z)=z+a_2z^2+\cdots$。

**定理 77.2（由演化产生的二阶系数界）。** 有
$$
 a_2=-\int_0^\infty e^{-t} b_1(t)\,dt,\qquad |a_2|\le2.
 \tag{77.3}
$$
等号成立当且仅当存在 $|\xi|=1$，使对所有 $t$ 都有 $p(z,t)=(1+\xi z)/(1-\xi z)$。此时 $f_0(z)=z/(1+\xi z)^2$。

**证明。** 写 $\varphi_{0,t}(z)=c_1(t)z+c_2(t)z^2+\cdots$。在式（76.1）中比较系数，得到 $c_1'(t)=-c_1(t)$ 与 $c_2'(t)=-c_2(t)-b_1(t)c_1(t)^2$。这一步可先在任意较小圆周上用 Cauchy 公式取系数，再对时间积分，因而只要求给定的连续性。初值为 $c_1(0)=1,c_2(0)=0$，所以 $c_1(t)=e^{-t}$，并有
$$
 e^t c_2(t)=-\int_0^t e^{-u}b_1(u)\,du .
$$
令 $t\to\infty$，由定理 77.1 的局部一致收敛及 Cauchy 公式得式（77.3）的第一个等式。对 Cayley 变换 $q=(p-1)/(p+1)$，有 $q'(0,t)=b_1(t)/2$。根据 Schwarz 引理得 $|b_1(t)|\le2$，故 $|a_2|\le2$。

若 $|a_2|=2$，取单位复数 $\xi=-a_2/|a_2|$。因为
$$
 \int_0^\infty e^{-t}\bigl(2-\operatorname{Re}(\bar\xi b_1(t))\bigr)\,dt=0
$$
其中 $b_1(t)$ 的连续性由驱动的联合连续性与关于 $z$ 的 Cauchy 系数公式得到。积分中的括号连续非负，所以它必须处处为零。因此 $b_1(t)=2\xi$ 对所有 $t$ 成立，再由 Schwarz 等号情形得 $q(z,t)=\xi z$，即所声称的驱动。反之这种驱动给 $a_2=-2\xi$。令 $k_\xi(z)=z/(1+\xi z)^2$，代入式（76.1）得 $k_\xi(\varphi_{0,t}(z))=e^{-t}k_\xi(z)$。由于 $\varphi_{0,t}(z)=O(e^{-t})$ 且 $k_\xi(w)=w+O(w^2)$ 近原点成立，乘 $e^t$ 后取极限得到 $f_0=k_\xi$。

上述系数界及等号判据适用于由本章连续驱动函数经式（77.1）构造的归一化单叶映射。本章并未证明任意归一化单叶映射均可由这一类驱动函数生成；若要将结论推广至全部归一化单叶函数，尚需另行建立相应的 Loewner 表示定理。

## 习题

<div data-mb-exercise="ch77-ex01">

**77.1** 对 $p(z,t)=1+\alpha z$、$|\alpha|\le1$，利用习题 76.3 的流求 $f_s$，并核对 $a_2$ 是否吻合式（77.3）。

</div>

<div data-mb-exercise="ch77-ex02">

**77.2** 设 $c\in\mathbb C$、$|c|\le1$、$\rho\ge0$，取 $p(z,t)=(1+ce^{-\rho t}z)/(1-ce^{-\rho t}z)$。求 $f_0$ 的二阶系数，说明何时可以达到模长 $2$。

</div>

<div data-mb-exercise="ch77-ex03">

**77.3** 给定 $T\ge0$，假设两份合法驱动在 $0\le t\le T$ 完全一致。证明它们生成的归一化映射的二阶系数之差至多为 $4e^{-T}$。若只要求两份驱动在该时间区间内的一阶 Taylor 系数相同，是否仍有同一个保证？

</div>

<div data-mb-exercise="ch77-ex04">

**77.4** 取常驱动 $p(z,t)=(1+iz)/(1-iz)$，求 $f_0$、它的二阶系数以及像域中裂缝的方向。用 $f_0$ 与 §76.3 的 $k$ 的关系核对方向。

</div>

<div data-mb-exercise="ch77-ex05">

**77.5** 写 $e^{-s}f_s(z)=z+d_2(s)z^2+\cdots$。求 $d_2(s)$ 的积分表达式。若 $b_1(t)$ 随 $t\to\infty$ 趋于 $L$，求 $\lim_{s\to\infty}d_2(s)$。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
