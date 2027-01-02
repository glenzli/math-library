# 第一百零四章　JKO 步的一阶最优性条件与反射 Fokker–Planck 方程的弱形式

演化变分不等式刻画了分位空间中的抽象运动，但实际扩散方程如何由离散最小化产生，仍需要从最优性导出具体的积分恒等式。直接假设最小点的密度处处可微并对密度求变分，会将尚需建立的正则性当成已知条件。本章改用保持区间端点的光滑空间变换，在只有有限熵的条件下精确计算变分。离散 Taylor 误差由上一章的步长预算控制，最终得到带反射边界的 Fokker–Planck 弱方程。

## 104.1 保持区间的双向变分

仍取 $I=[a,b]$，$V\in C^2(I)$，$\gamma=Z^{-1}e^{-V(x)}dx$。给定当前分位 $x$，$u=J_\tau x$ 是唯一下一步，且 $H(u)<\infty$。记 $\mu=u_\#ds$（$0<s<1$ 上 Lebesgue 概率），具有密度 $\rho$，$\int_I\rho\log\rho$ 有限。选任意 $\xi\in C^1(I)$、$\xi(a)=\xi(b)=0$，定义
$$
T_\epsilon(z)=z+\epsilon\xi(z).
$$
若 $|\epsilon|\|\xi'\|_\infty<1$，其导数 $1+\epsilon\xi'$ 严格正，端点固定，因此 $T_\epsilon$ 是 $I$ 到自身的保序 $C^1$ 微分同胚，正负两向参数都允许。特别推前测度 $\mu_\epsilon=(T_\epsilon)_\#\mu$ 的分位为 $u_\epsilon=T_\epsilon\circ u$；这来自保序变换和分位的单调性，亦可验证 $u_\epsilon$ 的推前为 $\mu_\epsilon$，且几乎处处单调，故是其唯一分位。

由变量代换，$\rho_\epsilon(T_\epsilon(z))=\rho(z)/(1+\epsilon\xi'(z))$ 几乎处处。这条等式只需要密度存在，不要求 $\rho$ 可微；在 $\rho=0$ 处采用 $0\log0=0$。所以熵变化的准确公式为
$$
H(\mu_\epsilon\mid\gamma)-H(\mu\mid\gamma)
=\int_I\left[V(T_\epsilon(z))-V(z)-\log(1+\epsilon\xi'(z))\right]d\mu(z).
$$
对小 $\epsilon$，差商有统一界，因为 $V'$ 和 $\xi'$ 有界，且分母远离零；故可支配收敛并得到
$$
\left.\frac{d}{d\epsilon}H(\mu_\epsilon\mid\gamma)\right|_{\epsilon=0}
=\int_I(V'\xi-\xi')\,d\mu .
$$
这既涵盖严格正光滑密度，也涵盖仅有限熵的密度，因而适于直接处理离散最小点。

## 104.2 时间离散的积分 Euler 方程

由分位等距，
$$
\frac1{2\tau}W_2^2(\mu_\epsilon,x_\#ds)
=\frac1{2\tau}\int_0^1|u(s)+\epsilon\xi(u(s))-x(s)|^2ds.
$$
右侧是 $\epsilon$ 的二次多项式，零点处导数为 $\tau^{-1}\int_0^1(u-x)\xi(u)ds$。熵变分与距离变分相加并因双向最小性令导数为零，得到
$$
\boxed{\frac1\tau\int_0^1(u-x)\xi(u)ds=\int_I(\xi'-V'\xi)\,d\mu.}
$$
这里不存在对 $\rho$ 的偏导数。若取 $\psi\in C^2(I)$ 满足 Neumann 条件 $\psi'(a)=\psi'(b)=0$，令 $\xi=\psi'$，则
$$
\int_0^1(u-x)\psi'(u)ds=\tau\int_I L\psi\,d\mu,\qquad L\psi=\psi''-V'\psi'.
$$
测试导数端点为零是使位置变分保持区间的条件；它并非对概率密度预设的边界条件。

## 104.3 Taylor 余项与连续弱方程

设 $\mu^k=(x^k)_\#ds$。对任意 $\psi$ 如上，在每个分位参数处以 $u=x^{k+1}$ 为展开中心，有
$$
|\psi(u)-\psi(x^k)-(u-x^k)\psi'(u)|\le \frac{\|\psi''\|_\infty}{2}|u-x^k|^2.
$$
积分并用离散一阶最优性，以 $\langle\psi,\mu\rangle=\int_I\psi\,d\mu$ 简记，
$$
\langle\psi,\mu^{k+1}\rangle-\langle\psi,\mu^k\rangle
=\tau\langle L\psi,\mu^{k+1}\rangle+r_k,\qquad
|r_k|\le\frac{\|\psi''\|_\infty}{2}\|x^{k+1}-x^k\|^2 .
$$
因此从 $k=n$ 到 $m-1$ 求和，
$$
\left|\langle\psi,\mu^m\rangle-\langle\psi,\mu^n\rangle
-\int_{n\tau}^{m\tau}\langle L\psi,(U_\tau(r))_\#ds\rangle dr\right|
\le\tau\|\psi''\|_\infty H(x^0).
$$
右边在任意有限时间上趋零，这是位移预算在方程辨识中的具体作用。对固定 $s<t$，以网格点向内逼近两端；第103章的一致分位收敛给对应概率在 $W_2$ 中一致收敛。由于 $L\psi$ 是紧区间上的连续函数，其概率积分对弱拓扑连续且在紧概率空间上一致连续，故右边积分（包括端点近似）收敛。两端同理，最终得到
$$
\boxed{\langle\psi,\mu_t\rangle-\langle\psi,\mu_s\rangle
=\int_s^t\langle\psi''-V'\psi',\mu_r\rangle dr}
$$
对一切 $0\le s<t$ 与 $\psi\in C^2(I)$、$\psi'(a)=\psi'(b)=0$ 成立。这是反射扩散的弱积分方程，每一时刻 $\mu_t$ 有有限熵并具概率密度。常数函数测试给质量守恒；使用 $C_c^\infty((a,b))$ 测试则给内部的分布方程 $\partial_t\rho=\partial_{zz}\rho+\partial_z(V'\rho)$（时间方向可进一步乘以紧支撑光滑时间测试并分部积分）。本章的构造同时给出 EVI 类中的唯一性，未以此直接断言任意弱解类中的唯一性或经典光滑性。

## 104.4 若解光滑，反射即无通量

在额外假设密度足以对时间求导、对空间两次求导且有连续边界迹时，可辨认弱方程的边界意义。令通量
$$
J=-\partial_z\rho-V'\rho .
$$
内部方程为 $\partial_t\rho=-\partial_z J$。对 Neumann 测试通过两次分部积分得
$$
\int_I L\psi\,\rho\,dz
=\int_I\psi(\rho''+(V'\rho)')dz-[\psi(\rho'+V'\rho)]_a^b
=\int_I\psi\,\partial_t\rho\,dz+[\psi J]_a^b .
$$
弱方程的时间导数意味着 $[\psi J]_a^b=0$。具有零端点导数的测试函数可以独立指定两端值，例如取常数及经仿射换元的三次多项式 $3y^2-2y^3$（$y=(z-a)/(b-a)$）。两端值独立性给 $J(a)=J(b)=0$，即反射边界的无通量形式。反过来若光滑密度满足内部方程和无通量条件，分部积分便立即给弱方程。

参考密度 $r=Z^{-1}e^{-V}$ 满足 $r'=-V'r$，故两端和内部皆 $J=0$。不借助经典解，亦可直接验证弱测试积分
$$
\int_I(\psi''-V'\psi')\,d\gamma=\int_I(\psi'r)'\,dz=[\psi'r]_a^b=0.
$$
所以这一弱形式的静态平衡与分位 EVI 的熵最小者一致。我们并未从测试空间本身假定密度导数存在：只有在额外光滑性条件下，才将积分条件转为点态边界条件。

## 习题

<div data-mb-exercise="ch104-ex01">

证明 $T_\epsilon$ 的双向可微变分保持概率区间支撑，并在有限熵条件下严格求得熵导数。

</div>
<div data-mb-exercise="ch104-ex02">

从 JKO 最小性和分位距离展开推出离散积分 Euler 方程。解释端点固定与测试函数的 Neumann 条件之间的关系。

</div>
<div data-mb-exercise="ch104-ex03">

证明一阶 Taylor 余项的累积误差不超过 $\tau\|\psi''\|_\infty H(x^0)$，并完成弱方程的取极限。

</div>
<div data-mb-exercise="ch104-ex04">

设密度具有充分光滑性，从弱方程推出内部方程与无通量边界，说明怎样构造端点值可独立指定的 Neumann 测试。

</div>
<div data-mb-exercise="ch104-ex05">

在 $I=[0,1]$、$V=0$ 时，证明弱方程推出每个余弦矩 $a_n(t)=\int\cos(n\pi z)d\mu_t$ 的精确衰减，并说明为什么这些矩决定整个概率测度。

</div>

[本章习题解答](SOLUTIONS.md#第一百零四章)
