# 第四十二章　极大的粒子偶尔出现，还能按体积开平方吗

用卫星图估计一片区域的覆盖率时，最麻烦的未必是小面积遮挡，而是偶尔有一整片云层盖住许多相隔很远的像素。之前把地图切块时，依赖范围有确定的上界；对于无界粒径，任何固定宽度的小缝都有可能被同一个粒子跨过。本章先求出决定误差尺度的体积矩，再用独立标记拆分证明：即使依赖范围不固定，覆盖量仍然可能有标准的中心极限定理。

## 42.1 两点同被一个粒子影响的机会

沿用[第十六章](16_poisson_boolean_coverage_and_contact.md)的 Boolean 模型。粒子中心以强度 $\lambda>0$ 形成 $\mathbb R^d$ 上的均匀泊松过程，各中心配一个独立同分布的半径 $R\ge0$。起始球为 $K=B_R$，其体积为 $V=|B_R|$，假定 $m=\mathbb E V\in(0,\infty)$，不设确定的半径上界。令 $I(x)$ 表示 $x$ 是否落在至少一个平移后的球内，定义平均覆盖率 $p=1-e^{-\lambda m}$ 与平均重叠
$$
q(h)=\mathbb E|B_R\cap(B_R+h)|.
$$
泊松空事件公式给定域不被任一中心覆盖的概率，特别地两点同时未被覆盖的概率为 $\exp[-\lambda(2m-q(h))]$。因此覆盖指标的协方差为
$$
C(h)=e^{-2\lambda m}\bigl(e^{\lambda q(h)}-1\bigr).
$$
这是因为覆盖与未覆盖的两个指标差同是取负号。用 $e^u-1$ 在 $u\ge0$ 时介于 $u$ 与 $u e^u$ 之间，以及 $q(h)\le m$，得到
$$
\lambda e^{-2\lambda m}q(h)\le C(h)\le\lambda q(h).
$$

**命题 42.1（长期方差的体积矩阈值）。** 有 $\int_{\mathbb R^d}q(h)\,dh=\mathbb E V^2$。因此 $\Gamma=\int_{\mathbb R^d}C(h)\,dh$ 有限当且仅当 $\mathbb E V^2<\infty$，即 $\mathbb E R^{2d}<\infty$。

**证明。** 对固定球，$\int |B_R\cap(B_R+h)|\,dh=\int\!\!\int \mathbf1_{B_R}(x)\mathbf1_{B_R}(x-h)\,dx\,dh=V^2$。非负性允许用 Tonelli 在半径和积分之间交换。再用协方差的双边估计。$\square$

## 42.2 精确方差显示阈值，但不能单独决定分布

令 $W_L=[0,L]^d$，$\widehat p_L=|W_L|^{-1}\int_{W_L}I(x)\,dx$。对任意方差有限的有界窗口，[第十七章](17_boolean_covered_volume_fluctuations.md)的重叠公式仍成立：取双重积分、利用平移不变并令 $h$ 为两点之差，可得这里的
$$
L^d\operatorname{Var}(\widehat p_L)=
\int_{\mathbb R^d} C(h)\prod_{i=1}^d(1-|h_i|/L)_+\,dh.
$$
窗口因子随 $L$ 增大逐点上升到一，故由单调收敛，右端趋于 $\Gamma$（允许无穷）。$\Gamma$ 有限时，它也严格为正：$q(0)=m>0$，对给定半径球内的指标随平移在 $L^1$ 连续，并可用 $V$ 支配取期望，故近零时协方差正。

即使 $\mathbb E V^2=\infty$，覆盖比例仍在均方中趋于 $p$。因为每个有限球的远距重叠最终为零，取期望时用 $V$ 支配可得 $q(h)\to0$ 及 $C(h)\to0$。将覆盖比例的方差改写成单位置换后单位立方体上的 $\int\!\!\int C(L(x-y))\,dx\,dy$，除了对角的零测集外被积函数逐点趋零，又有统一有界性。因此比例一致性只用一阶体积矩，不用二阶；二阶阈值决定的是平方根体积尺度的方差，而不是覆盖率能否收敛。

## 42.3 先切掉大粒子，再把遗漏误差放回

取截断半径 $r_0$，把中心按 $R\le r_0$ 与 $R>r_0$ 分为两个独立的泊松标记过程。令 $I_s,I_\ell$ 是两种覆盖指标，$U_s=1-I_s$，$p_\ell=\mathbb E I_\ell$。全覆盖与小球覆盖之差不是简单的 $I_\ell$：若某处已经被小球覆盖，再出现大球不会多计一次。真正的差为
$$
D(x)=I(x)-I_s(x)=U_s(x)I_\ell(x).
$$
用两子过程独立性，记各自覆盖的协方差为 $C_s,C_\ell$，直接展开有
$$
\operatorname{Cov}(D(0),D(h))=
\mathbb E[U_s(0)U_s(h)]\,C_\ell(h)+p_\ell^2 C_s(h).
$$
两项均非负，且第一项的系数不超过一。应用第 42.1 节的协方差上界与积分恒等式，
$$
\int\operatorname{Cov}(D(0),D(h))\,dh
\le\lambda\,\mathbb E[V^2\mathbf1\{R>r_0\}]
  +p_\ell^2\lambda\,\mathbb E[V^2\mathbf1\{R\le r_0\}].
$$
若 $\mathbb E V^2<\infty$，右端随 $r_0\to\infty$ 趋零；其中 $p_\ell\le\lambda\mathbb E[V\mathbf1\{R>r_0\}]\to0$。把这一协方差代入窗口公式，便控制了全模型与小球模型的**中心化差**在平方根体积尺度的均方：
$$
\mathbb E\left[\left(L^{-d/2}\int_{W_L}(D(x)-\mathbb ED(x))\,dx\right)^2\right]
\le\int\operatorname{Cov}(D(0),D(h))\,dh.
$$
界不依赖 $L$。若直接省略中心化，由大球带来的平均覆盖差乘上 $L^{d/2}$，哪怕原覆盖差很小也会产生不受控的偏移。

**定理 42.2（无界半径的覆盖 CLT）。** 若 $\mathbb E V^2<\infty$，则
$$
L^{d/2}(\widehat p_L-p)\ \Rightarrow\ \mathcal N(0,\Gamma).
$$

**证明。** 固定足够大的 $r_0$，小球过程有确定的影响距离，由[第十七章有界粒径的中心极限定理](17_boolean_covered_volume_fluctuations.md)，其中心化半径截断结果收敛到方差 $\Gamma_s=\int C_s$ 的高斯。随 $r_0\to\infty$，小球平均体积和平均重叠均逐点趋于全模型，故 $C_s(h)\to C(h)$；上界 $\lambda q(h)$ 可积，推出 $\Gamma_s\to\Gamma$。对有界 Lipschitz 检验函数，用上一式的均方界控制全模型与截断结果之差，对固定 $r_0$ 先取 $L\to\infty$，再取 $r_0\to\infty$，得到结论。$\square$

延伸阅读：Hug、Last 与 Schulte 的[布尔模型几何量的二阶性质及中心极限定理](https://doi.org/10.1214/14-AAP1086)处理更一般的凸粒子和几何泛函。下一章具体算出二阶矩不足时 Pareto 粒径造成的慢方差尺度。

## 42.4 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 一维粒子半径等概率取 $1,3$，$\lambda=1/2$，截断阈值 $r_0=2$。求 $m,\mathbb E V^2,p_\ell$ 与第 42.3 节中余项方差的上界。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 若误把全覆盖与小球覆盖之差记成 $I_\ell$，在哪一种事件上会多计？直接为交乘形式 $D=U_s I_\ell$ 展开两点期望，核对协方差里为什么保留了一项 $p_\ell^2 C_s$。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 半径取 $2^k$（$k\ge0$），概率与 $2^{-3dk/2}$ 成比例。判定 $\mathbb E V$ 与 $\mathbb E V^2$ 的有限性；再分别说明覆盖比例的一致性与平方根体积尺度的方差为何结论不同。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 用窗口公式和一个固定半径的积分下界证明：若 $\int_{\mathbb R^d} C(h)\,dh=\infty$，则 $L^d\operatorname{Var}(\widehat p_L)\to\infty$。为什么这不单独给出其他归一化下的完整极限分布？

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 已知 $\mathbb E V^2<\infty$，用 $p_\ell\le\lambda\mathbb E[V\mathbf1\{R>r_0\}]$ 写一个仅用截断尾部体积二阶矩与全体积二阶矩的均方余项上界。

</div>

[查看本章题解](SOLUTIONS.md#第四十二章)
