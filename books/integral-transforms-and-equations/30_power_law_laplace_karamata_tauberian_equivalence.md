# 第三十章　从 Laplace 变换的小参数幂律，能否反推出质量的长程增长

此前的反演公式通常利用变换在一条竖线或某个区域中的信息恢复原对象。但很多实际数学问题只知道 Laplace 变换在参数趋零时的主要发散阶；这样的少量渐近信息是否足以读出原始累计质量的增长？一般带符号数据可能因抵消而隐藏大量信息，正测度却能够把变换渐近与增长渐近严格连接。这里证明 Karamata Tauberian 定理的纯幂律版本，通过缩放测度和指数加权矩将问题重新化为单位区间上的多项式测试，再用上一章的紧支撑矩唯一性思想得到反向推导。

## 30.1 两种渐近记号及正测度表示

设 $\mu$ 为 $[0,\infty)$ 上非负局部有限 Borel 测度，记
$$
 U(t)=\mu([0,t]),\quad
 L(s)=\int_{[0,\infty)}e^{-sx}\,d\mu(x),\qquad s>0.
$$
假设 $L(s)$ 对所有正 $s$ 有限。对正函数，这正是 Laplace–Stieltjes 变换的定义；这里允许原测度在零点有原子，也允许总质量无穷。记 Gamma 函数
$$
 \Gamma(\alpha)=\int_0^\infty e^{-u}u^{\alpha-1}\,du
 \quad(\alpha>0),
$$
满足 $\Gamma(\alpha+1)=\alpha\Gamma(\alpha)$（分部积分所得）。

**命题 30.1（累计质量的 Laplace 表示）。**
$$
 L(s)=s\int_0^\infty e^{-st}U(t)\,dt . \tag{30.1}
$$

**证明。** 对每个 $x\ge0$，有 $e^{-sx}=\int_x^\infty se^{-st}\,dt$。把它代入 $L(s)$，非负性使 Tonelli 换序合法，得到
$$
 \int_{[0,\infty)}\int_x^\infty se^{-st}\,dt\,d\mu(x)
 =s\int_0^\infty e^{-st}\mu([0,t])\,dt.
$$
故得 (30.1)。此证明无需假设累计函数可微，也正确计入零点原子。证毕。

## 30.2 Abel 方向：已知累计增长，求变换渐近

**定理 30.2（纯幂律 Abel 极限）。** 若 $\alpha>0,C>0$ 且
$$
 U(t)\sim \frac C{\Gamma(\alpha+1)}t^\alpha\quad(t\to\infty),
$$
则
$$
 L(s)\sim C s^{-\alpha}\quad(s\downarrow0).
$$

**证明。** 由 (30.1) 令 $v=st$，
$$
 s^\alpha L(s)=\int_0^\infty e^{-v}s^\alpha U(v/s)\,dv.
$$
对每个固定 $v>0$，渐近式使 $s^\alpha U(v/s)\to C v^\alpha/\Gamma(\alpha+1)$。此外局部有限性、$U$ 单调性及给定的增长渐近保证存在常数 $K$ 使 $U(t)\le K(1+t^\alpha)$ 对所有 $t\ge0$ 成立。因此 $0<s\le1$ 时
$$
 e^{-v}s^\alpha U(v/s)\le K e^{-v}(1+v^\alpha),
$$
右侧可积。支配收敛给
$$
 \lim_{s\downarrow0}s^\alpha L(s)
 =\frac C{\Gamma(\alpha+1)}\int_0^\infty e^{-v}v^\alpha\,dv=C.
$$
证毕。

这一方向的核平滑消除了局部的不规则变化；只要已经知道累计质量的主幂律，代入变换便能读出标准化常数。困难的是反向：一个渐近条件是否可能由许多差异很大的累计函数共同产生？

## 30.3 Tauber 方向：用指数坐标恢复缩放测度

**定理 30.3（纯幂律 Laplace–Karamata Tauber 极限）。** 若 $\alpha>0,C>0$ 且
$$
 L(s)\sim C s^{-\alpha}\quad(s\downarrow0),
$$
则
$$
 U(t)\sim\frac C{\Gamma(\alpha+1)}t^\alpha\quad(t\to\infty).
 \tag{30.2}
$$

**证明。** 对 $T>0$，定义缩放测度 $\nu_T$ 为将 $x\mapsto x/T$ 推前原测度，再将质量除以 $T^\alpha$。于是
$$
 \nu_T([0,a])=\frac{U(Ta)}{T^\alpha},\qquad
 \int_0^\infty e^{-b y}\,d\nu_T(y)=T^{-\alpha}L(b/T)
 \longrightarrow C b^{-\alpha}
$$
对每个固定 $b>0$ 成立。目标极限测度是
$$
 d\nu(y)=\frac C{\Gamma(\alpha)}y^{\alpha-1}\,dy,\quad y>0,
$$
因为换元 $u=by$ 给它相同目标 Laplace 变换。

直接比较无界空间上总质量可能无穷的 $\nu_T$ 不方便。先乘权 $e^{-y}$，再经映射 $z=e^{-y}$ 推到 $[0,1]$，在零处另置零质量。得到有限非负测度 $\rho_T,\rho$，满足
$$
 \int_{[0,1]} z^k\,d\rho_T(z)
 =\int_0^\infty e^{-(k+1)y}\,d\nu_T(y)
 \longrightarrow C(k+1)^{-\alpha}
 =\int_{[0,1]}z^k\,d\rho(z).
$$
特别是总质量（$k=0$）收敛到 $C$，从而一致有界。对任意多项式，积分由上述各阶矩逐项收敛；再由 Weierstrass 一致逼近以及测度总质量有界，积分对每个连续测试函数都收敛。因此 $\rho_T$ 弱收敛到 $\rho$。这里复用的是上一章证明紧支撑矩唯一性的核心机制。

现取任意固定 $a>0$。根据定义，
$$
 \nu_T([0,a])=\int_{[0,1]}\frac{1_{[e^{-a},1]}(z)}{z}\,d\rho_T(z),
$$
其中函数在 $z<e^{-a}$ 取零，所以整体有界。其唯一可能的连续性失效点 $z=e^{-a}$ 在极限测度下为零质量，因为原 $\nu$ 有密度且 $a>0$。故可在该点两侧用连续函数从上、下夹住这个测试（在宽度趋零的邻域里平滑跳跃，其余部分不变），两夹函数在 $\rho$ 下的积分差趋零。由弱收敛，所给积分趋向同一测试在 $\rho$ 下的积分，也就是
$$
 \nu([0,a])=\frac C{\Gamma(\alpha)}\int_0^a y^{\alpha-1}\,dy
 =\frac{Ca^\alpha}{\Gamma(\alpha+1)}.
$$
令 $a=1$ 即得 (30.2)。证毕。

从证明可以看出，Laplace 渐近不是只给一个矩：在每一个固定倍数 $(k+1)/T$ 上使用同样的渐近，就获得了整个离散矩列的极限。非负测度与一致有界总质量保证这些信息能推广到所有连续测试，然后再恢复区间累计。

## 30.4 统一的缩放增长与正性的意义

**推论 30.4（局部统一的增长轮廓）。** 在定理 30.3 的条件下，对任意 $0<a_0<a_1<\infty$，
$$
 \sup_{a_0\le a\le a_1}\left|
 \frac{U(Ta)}{T^\alpha}-\frac{Ca^\alpha}{\Gamma(\alpha+1)}
 \right|\longrightarrow0.
$$

**证明。** 已证明对每个固定的 $a>0$ 成立点态收敛。左侧第一函数关于 $a$ 非减，目标函数在紧区间连续非减。对给定 $\varepsilon$，取有限分割使目标函数在每小区间的振幅小于 $\varepsilon$。在有限多个分割端点，充分大的 $T$ 令误差均小于 $\varepsilon$。对任意夹在两个端点之间的 $a$，用两侧的单调界即可令误差不超过 $2\varepsilon$。故得统一收敛。证毕。

非负性是反向的核心，它使指数加权测度的总变差等于总质量，从而可以用固定的多项式逼近测试函数。如果允许有正负抵消，观察到变换某种渐近并不能同样控制缩放后的累计测度总变差。所以本章没有给出任意带符号测度的同类反向结论。更一般的正则变化（附加缓慢变化因子）属于 Karamata 理论的后续部分；这里证明的是其精确纯幂律版本，未隐含对任意额外因子的断言。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1** 设 $d\mu(x)=3x^2dx$，求 $U(t)$ 和 $L(s)$，核对两个幂律常数的 Gamma 关系。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2** 若已知正测度满足 $L(s)\sim12s^{-2}$，求累计质量的渐近，并求 $U(3t)/U(t)$ 的极限。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3** 若 $L(s)\sim C s^{-\alpha}$ 且 $\alpha>0$，证明在定理 30.3 的指数坐标下，极限测度 $\rho$ 的零阶及一阶矩分别是 $C$ 和 $C2^{-\alpha}$。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4** 给定 $\mu=\delta_0+x^{\alpha-1}1_{\{x>0\}}dx$，其中 $\alpha>0$。求其 Laplace 变换，说明固定零点原子为何不改变本章的主幂律。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5** 在 Tauber 定理条件下，求 $t^{-\alpha}\mu((t,2t])$ 的极限，并解释该结论为何不要求测度有密度。

</div>

[本章习题解答](SOLUTIONS.md#第三十章)
