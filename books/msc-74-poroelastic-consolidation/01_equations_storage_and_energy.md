# 第一章　应力、孔隙压力和流体储量怎样耦合

设一根含流体的弹性杆从端部受到压缩。刚加载时，若流体来不及离开孔隙，压力就会承担部分载荷。时间稍久，压力差推动流动，骨架的应变也随之变化。要把这两个时段放进同一个模型，需要明确孔隙压力怎样进入应力，以及骨架的压缩怎样反过来改变流体储量。把两组变量放在同一个功率恒等式里，还可确定压力差造成的内部耗散。

## 1.1　一个符号明确的标量模型

在区间 $0<x<L$ 上，令 $u(x,t)$ 表示轴向位移，$e=u_x$，把拉伸应变记为正。$\sigma$ 为相同符号约定下的轴向应力，$p$ 为孔隙压力增量，$\zeta$ 为流体储量增量，$q$ 为沿正 $x$ 方向的通量。材料参数为 $E>0$、$\alpha>0$、$c_0\ge0$ 和 $\kappa>0$。采用关系

$$
\sigma=Ee-\alpha p,\qquad
\zeta=c_0p+\alpha e,\qquad q=-\kappa p_x. \tag{1.1}
$$

当压力 $p>0$ 而应力固定时，式 (1.1) 给出更大的 $e$。例如受压应力为负时，正压力会使骨架的压缩量减小。忽略惯性、体力和内部流体源时，平衡与守恒是

$$
\sigma_x=0,\qquad \zeta_t+q_x=0. \tag{1.2}
$$

应力因此只依赖时间。根据边界条件，它可以是给定的外载荷，也可以是为满足端点位移而产生的反力。

## 1.2　给定应力时消去哪一个未知量

**命题 1.1（有效储量系数）。** 若给定空间常量应力 $\sigma=s(t)$，令 $S=c_0+\alpha^2/E$。则压力满足

$$
S p_t-\kappa p_{xx}=-\frac{\alpha}{E}\dot s(t),\qquad
e=\frac{s(t)+\alpha p}{E}. \tag{1.3}
$$

在给定应力保持常值的时段，压力按扩散系数 $\kappa/S$ 演化。

**证明。** 由应力公式可得所列应变公式。代入储量表达式，得到 $\zeta=Sp+\alpha s/E$。再把它与 $q=-\kappa p_x$ 代入 (1.2)，即得 (1.3)。由于 $\alpha>0$、$E>0$，即使 $c_0=0$ 也有 $S>0$。$\square$

例如取 $E=4,\alpha=1,c_0=1/4,\kappa=2$。有效储量系数为 $1/2$，扩散系数为 $4$。在固定应力下，改变压力会引起应变调整，所以储量变化包含骨架提供的一项 $\alpha^2/E$。

## 1.3　流固耦合项怎样在功率中抵消

**定理 1.2（能量恒等式）。** 对足够光滑的解，令

$$
\mathcal E(t)=\frac12\int_0^L(Ee^2+c_0p^2)\,dx .
$$

则

$$
\frac{d\mathcal E}{dt}
=[\,\sigma u_t-pq\,]_0^L-\kappa\int_0^L(p_x)^2\,dx. \tag{1.4}
$$

**证明。** 逐点使用 (1.1)，有 $\sigma e_t+p\zeta_t=Ee e_t+c_0p p_t$。其中 $-\alpha p e_t$ 与 $+\alpha p e_t$ 相消。对第一项积分，
$\int_0^L\sigma e_tdx=[\sigma u_t]_0^L-\int_0^L\sigma_xu_tdx=[\sigma u_t]_0^L$。对第二项用 $\zeta_t=-q_x$，
$\int_0^L p\zeta_tdx=-[pq]_0^L+\int_0^L p_x q\,dx=-[pq]_0^L-\kappa\int_0^L(p_x)^2dx$。相加即得 (1.4)。$\square$

式 (1.4) 将机械边界功率、流体边界功率和内部耗散放在一起。若在某端维持 $p=0$，该端的流体功率为零，仍可能有流体通过。若在端部维持 $q=0$，该端同样没有流体功率，但此时禁止的是通量。两种边界条件对压力随时间的变化有不同后果。

## 习题

<div data-mb-exercise="poro-effective-storage-numeric">

**1.1　计算一次有效储量。** 取 $E=6,\alpha=2,c_0=1/3,\kappa=3$，算 $S$ 和固定载荷下的扩散系数。若压力增量是 $1$ 而应力增量为零，求应变和储量增量。

</div>

<div data-mb-exercise="poro-zero-direct-storage">

**1.2　直接储量为零。** 取 $c_0=0$ 而 $\alpha>0$，从 (1.1) 消去应变，说明给定常值应力时仍有正的压力时间导数系数。若另外把 $\alpha$ 取为零，指出压力方程怎样改变。

</div>

<div data-mb-exercise="poro-compressive-power-sign">

**1.3　端部做功的符号。** 设左端 $u(0,t)$ 固定，右端 $\sigma(L,t)=-P$、$u_t(L,t)=-V$，其中 $P,V>0$。两端压力均为零。求 (1.4) 的净边界功率。

</div>

<div data-mb-exercise="poro-pressure-mode-dissipation">

**1.4　一条正弦压差的耗散。** 某时刻 $p=A\sin(\pi x/L)$，两端压力零，机械边界功率恰为零。由 (1.4) 求这个时刻的能量变化率。

</div>

<div data-mb-exercise="poro-storage-conservation-window">

**1.5　一个区间内的储量变化。** 对任意固定的 $0\le a<b\le L$，积分 (1.2)，写出 $\int_a^b\zeta\,dx$ 的变化率。若两端封闭，整杆总储量如何变化？

</div>
