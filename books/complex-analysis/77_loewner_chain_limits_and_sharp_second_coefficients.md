# 第七十七章　从演化到归一化映射链：二阶系数怎样记住整个驱动

上一章的演化 $\varphi_{s,t}$ 把原点附近的尺度缩成 $e^{-(t-s)}$。若把这个因子乘回来，再令终止时间趋于无穷，便有机会读出一个不退化的单叶映射。这里真正需要证明的是重标度后的轨迹会收敛，而不是只知道原轨迹趋于零。完成这一点，二阶 Taylor 系数就能从驱动的一阶系数按时间作带权积分。

## 77.1 重标度后的轨迹为什么有极限

沿用[第七十六章](76_radial_loewner_evolution_and_straight_slit_flows.md)对连续驱动 $p$ 的假设。固定 $s\ge0$，记 $w(t)=\varphi_{s,t}(z)$。若 $z\ne0$，由唯一性解不会在有限时间到达零。令 $r(t)=|w(t)|$、$J(r)=r/(1-r)^2$。由式（76.3），
$$
 \frac d{dt}\log J(r(t))
   =-\frac{1+r(t)}{1-r(t)}\operatorname{Re}p(w(t),t)\le-1.
$$
因而 $J(r(t))\le e^{-(t-s)}J(|z|)$，并且 $r(t)\le J(r(t))$。这条界对 $z=0$ 也成立，因为轨迹恒为零。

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

**证明。** 固定 $0<r<1$ 并限制 $|z|\le r$。令 $v(t)=e^{t-s}w(t)$。上面的径向估计给 $|v(t)|\le J(r)$。又 $|w(t)|\le r$，由式（76.3），
$$
 |v'(t)|=|v(t)|\,|1-p(w(t),t)|
 \le \frac{2J(r)^2}{1-r}\,e^{-(t-s)}.
$$
右边是关于终止时间可积的统一上界，所以 $v(t)$ 在闭圆盘 $|z|\le r$ 上一致满足 Cauchy 条件，极限存在；再乘 $e^s$ 得式（77.1）。各近似映射全纯且单射，局部一致极限仍全纯，导数在原点由式（76.2）及 Cauchy 公式给 $e^s$，因此不恒定。要证单射，固定 $z_0$，近似映射之差 $e^t(\varphi_{s,t}(z)-\varphi_{s,t}(z_0))$ 在 $\mathbb D\setminus\{z_0\}$ 上无零点。用 [Hurwitz 定理](12_normal_families_and_hurwitz.md)，其不恒零的极限在同一集合仍无零点，所以 $f_s$ 单射。

对任意 $u\ge t$，组合律给 $\varphi_{s,u}=\varphi_{t,u}\circ\varphi_{s,t}$。将两边乘 $e^u$ 后取 $u\to\infty$，得到等式（77.2），并由 $\varphi_{s,t}(\mathbb D)\subseteq\mathbb D$ 得到像域的包含关系。

这条链与上一章“像圆盘随正向时间收缩”的演化不是同一对象。$\varphi_{s,t}$ 作用在圆盘自身，归一化链 $f_t$ 则把该演化嵌入越来越大的像域；式（77.2）是连接两种视角的精确等式。

## 77.2 二阶系数是一个时间平均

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
令 $t\to\infty$，由定理 77.1 的局部一致收敛及 Cauchy 公式得式（77.3）的第一个等式。对 Cayley 变换 $q=(p-1)/(p+1)$，有 $q'(0,t)=b_1(t)/2$。Schwarz 引理给 $|b_1(t)|\le2$，从而 $|a_2|\le2$。

若 $|a_2|=2$，取单位复数 $\xi=-a_2/|a_2|$。因为
$$
 \int_0^\infty e^{-t}\bigl(2-\operatorname{Re}(\bar\xi b_1(t))\bigr)\,dt=0
$$
且积分中的括号连续非负，它必须处处为零。因此 $b_1(t)=2\xi$ 对所有 $t$ 成立，再由 Schwarz 等号情形得 $q(z,t)=\xi z$，即所声称的驱动。反之这种驱动给 $a_2=-2\xi$。令 $k_\xi(z)=z/(1+\xi z)^2$，代入式（76.1）得 $k_\xi(\varphi_{0,t}(z))=e^{-t}k_\xi(z)$。由于 $\varphi_{0,t}(z)=O(e^{-t})$ 且 $k_\xi(w)=w+O(w^2)$ 近原点成立，乘 $e^t$ 后取极限得到 $f_0=k_\xi$。

这里的量词是：从本章假设下的驱动依式（77.1）产生的映射，都服从这一系数界。我们没有证明每个归一化的单叶映射必由此类连续驱动生成；这样的表示需要单独的论证，不能把本章构造直接反用。

## 习题

<div data-mb-exercise="ch77-ex01">

**77.1** 对 $p(z,t)=1+\alpha z$、$|\alpha|\le1$，利用习题 76.3 的流求 $f_s$，并核对 $a_2$ 是否吻合式（77.3）。

</div>

<div data-mb-exercise="ch77-ex02">

**77.2** 设 $c\in\mathbb C$、$|c|\le1$、$\rho\ge0$，取 $p(z,t)=(1+ce^{-\rho t}z)/(1-ce^{-\rho t}z)$。求 $f_0$ 的二阶系数，说明何时可以达到模长 $2$。

</div>

<div data-mb-exercise="ch77-ex03">

**77.3** 假设两份合法驱动在 $0\le t\le T$ 完全一致。证明它们生成的归一化映射的二阶系数之差至多为 $4e^{-T}$。若驱动只在一阶系数上相同，是否仍有同一个保证？

</div>

<div data-mb-exercise="ch77-ex04">

**77.4** 取常驱动 $p(z,t)=(1+iz)/(1-iz)$，求 $f_0$、它的二阶系数以及像域中裂缝的方向。用 $f_0$ 与 §76.3 的 $k$ 的关系核对方向。

</div>

<div data-mb-exercise="ch77-ex05">

**77.5** 写 $e^{-s}f_s(z)=z+d_2(s)z^2+\cdots$。求 $d_2(s)$ 的积分表达式。若 $b_1(t)$ 随 $t\to\infty$ 趋于 $L$，求 $\lim_{s\to\infty}d_2(s)$。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
