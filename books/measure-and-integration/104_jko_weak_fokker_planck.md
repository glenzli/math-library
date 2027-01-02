# 第一百零四章　JKO 步的一阶最优性条件与反射 Fokker–Planck 方程的弱形式

本章从 JKO 离散变分步的一阶最优性导出反射扩散的弱积分方程。为避免对极小点的密度附加尚未建立的光滑性条件，采用保持区间端点的光滑空间变换，在有限相对熵的条件下计算一阶变分。利用累积运动能量估计控制离散 Taylor 余项，进而推导 Fokker–Planck 方程的弱形式。

## 104.1 保持区间端点的双向变分

仍取 $I=[a,b]$、$a<b$，$V\in C^2(I)$、$V''\ge\kappa$，并设 $\tau>0$ 且 $1+\kappa\tau>0$，$\gamma=Z^{-1}e^{-V(x)}dx$。给定当前分位数函数 $x$，$u=J_\tau x$ 为下一步唯一极小点对应的分位数函数，且 $H(u)<\infty$。记 $\mu=u_\#ds$（$0<s<1$ 上的 Lebesgue 概率测度），具有密度 $\rho$，$\int_I\rho\log\rho$ 有限。任取 $\xi\in C^1(I)$、$\xi(a)=\xi(b)=0$，定义
$$
T_\epsilon(z)=z+\epsilon\xi(z).
$$
若 $|\epsilon|\|\xi'\|_\infty<1$，其导数 $1+\epsilon\xi'$ 严格正，端点固定，因此 $T_\epsilon$ 是 $I$ 到自身的严格递增 $C^1$ 微分同胚，允许参数取零的两侧的值。特别地，推前测度 $\mu_\epsilon=(T_\epsilon)_\#\mu$ 的分位数函数为 $u_\epsilon=T_\epsilon\circ u$；这是由严格递增变换及分位数函数的单调性得到的，亦可验证 $u_\epsilon$ 的推前为 $\mu_\epsilon$，且存在非减代表，故几乎处处等于其分位数函数。

由变量代换，$\rho_\epsilon(T_\epsilon(z))=\rho(z)/(1+\epsilon\xi'(z))$ 几乎处处。该等式只需要密度存在，不要求 $\rho$ 可微；在 $\rho=0$ 处采用 $0\log0=0$。从而相对熵之差可表示为
$$
H(\mu_\epsilon\mid\gamma)-H(\mu\mid\gamma)
=\int_I\left[V(T_\epsilon(z))-V(z)-\log(1+\epsilon\xi'(z))\right]d\mu(z).
$$
对绝对值充分小的 $\epsilon$，差商一致有界；势能项由 $\|V'\|_\infty\|\xi\|_\infty$ 控制，而当 $|\epsilon|\|\xi'\|_\infty\le1/2$ 时对数差商由 $2\|\xi'\|_\infty$ 控制；由支配收敛定理得到
$$
\left.\frac{d}{d\epsilon}H(\mu_\epsilon\mid\gamma)\right|_{\epsilon=0}
=\int_I(V'\xi-\xi')\,d\mu .
$$
上述公式对任意有限熵的密度成立，特别适用于 JKO 步的极小点。

## 104.2 JKO 步的一阶最优性积分方程

由分位数等距表示，
$$
\frac1{2\tau}W_2^2(\mu_\epsilon,x_\#ds)
=\frac1{2\tau}\int_0^1|u(s)+\epsilon\xi(u(s))-x(s)|^2ds.
$$
右侧是 $\epsilon$ 的二次多项式，在参数零处的导数为 $\tau^{-1}\int_0^1(u-x)\xi(u)ds$。对熵项与距离惩罚项的变分求和；由于参数零处是允许区间的内点且为极小值，总目标函数的导数为零，得到
$$
\boxed{\frac1\tau\int_0^1(u-x)\xi(u)ds=\int_I(\xi'-V'\xi)\,d\mu.}
$$
该式不涉及 $\rho$ 的导数。若取 $\psi\in C^2(I)$ 满足 Neumann 条件 $\psi'(a)=\psi'(b)=0$，令 $\xi=\psi'$，则
$$
\int_0^1(u-x)\psi'(u)ds=\tau\int_I L\psi\,d\mu,\qquad L\psi=\psi''-V'\psi'.
$$
测试函数导数在两端为零，使相应的位置变分保持区间端点。这不是预先施加于概率密度的边界条件。

## 104.3 Taylor 余项估计与连续时间弱方程

设 $x^0$ 为有限熵初值，$\mu^k=(x^k)_\#ds$。对任意满足上述条件的 $\psi$，在每个分位参数处以 $u=x^{k+1}$ 为展开中心，有
$$
|\psi(u)-\psi(x^k)-(u-x^k)\psi'(u)|\le \frac{\|\psi''\|_\infty}{2}|u-x^k|^2.
$$
积分并代入离散一阶最优性条件，记 $\langle\psi,\mu\rangle=\int_I\psi\,d\mu$ ，得到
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
该余项上界在步长趋零时趋于零，对有限时间区间一致成立。对固定 $s<t$，选取网格点从内部趋近两端；第103章的分位数函数一致收敛蕴含对应概率测度在 $W_2$ 中一致收敛。由于 $L\psi$ 是紧区间上的连续函数，其积分泛函对概率测度弱拓扑连续，因而在紧概率测度空间上一致连续，故时间积分收敛（亦可控制区间端点近似误差）；两端的测试积分同样收敛，最终得到
$$
\boxed{\langle\psi,\mu_t\rangle-\langle\psi,\mu_s\rangle
=\int_s^t\langle\psi''-V'\psi',\mu_r\rangle dr}
$$
对一切 $0\le s<t$ 与 $\psi\in C^2(I)$、$\psi'(a)=\psi'(b)=0$ 成立。这是反射扩散的弱积分方程，在每个时刻 $\mu_t$ 均具有有限熵及概率密度。取常数测试函数可得质量守恒；取 $C_c^\infty((a,b))$ 测试函数则得到区间内部的分布方程 $\partial_t\rho=\partial_{zz}\rho+\partial_z(V'\rho)$（曲线 $t\mapsto\mu_t$ 弱连续，对时间区间的测度积分定义 $dt\,d\mu_t$，该测度关于 $dt\,dz$ 绝对连续，取其联合可测密度代表 $\rho$；对空间测试的积分方程再取紧支撑光滑时间测试并分部积分）。本章构造的解在 EVI 解类中唯一，但尚未证明任意弱解类中的唯一性或经典光滑性。

## 104.4 光滑解的无通量边界条件

若进一步假设密度具有一阶时间导数、二阶空间导数及相关导数的连续边界迹，则可由弱方程导出边界条件。令通量
$$
J=-\partial_z\rho-V'\rho .
$$
内部方程为 $\partial_t\rho=-\partial_z J$。对满足 Neumann 条件的测试函数作两次分部积分，得到
$$
\int_I L\psi\,\rho\,dz
=\int_I\psi(\rho''+(V'\rho)')dz-[\psi(\rho'+V'\rho)]_a^b
=\int_I\psi\,\partial_t\rho\,dz+[\psi J]_a^b .
$$
弱方程的时间导数给出 $[\psi J]_a^b=0$。可构造两端导数为零而端点值可任意指定的 $C^2$ 测试函数，例如取常数及经仿射换元的三次多项式 $3y^2-2y^3$（$y=(z-a)/(b-a)$）。分别选取两端值即得 $J(a)=J(b)=0$，即反射边界的无通量形式。反过来若光滑密度满足内部方程和无通量条件，由分部积分即得弱方程。

参考密度 $r=Z^{-1}e^{-V}$ 满足 $r'=-V'r$，故在区间内部及两端均有 $J=0$。也可直接验证弱方程中的测试积分
$$
\int_I(\psi''-V'\psi')\,d\gamma=\int_I(\psi'r)'\,dz=[\psi'r]_a^b=0.
$$
因此参考概率测度既是弱方程的平稳解，也是分位数 EVI 的相对熵极小点。上述点态边界条件的推导依赖额外正则性；弱方程的定义本身不要求密度具有导数。

## 104.5 习题

<div data-mb-exercise="ch104-ex01">

证明 $T_\epsilon$ 的双向变分保持概率测度的区间支撑，并在有限熵条件下计算熵导数。

</div>
<div data-mb-exercise="ch104-ex02">

利用 JKO 极小性质与分位数距离展开导出离散一阶最优性积分方程。解释端点固定与测试函数的 Neumann 条件之间的关系。

</div>
<div data-mb-exercise="ch104-ex03">

证明一阶 Taylor 余项的累积误差不超过 $\tau\|\psi''\|_\infty H(x^0)$，并由离散积分方程取极限得到连续时间弱方程。

</div>
<div data-mb-exercise="ch104-ex04">

设密度具有充分光滑性，从弱方程推出内部方程与无通量边界，说明如何构造端点值可独立指定的 Neumann 测试函数。

</div>
<div data-mb-exercise="ch104-ex05">

在 $I=[0,1]$、$V=0$ 时，证明弱方程推出各阶余弦矩 $a_n(t)=\int\cos(n\pi z)d\mu_t$ 的精确衰减，并证明这些矩唯一确定概率测度。

</div>

[本章习题解答](SOLUTIONS.md#第一百零四章)
