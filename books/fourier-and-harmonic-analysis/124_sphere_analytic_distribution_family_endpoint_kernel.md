# 第一百二十四章 球面限制的解析分布族及端点核界

第122章已经证明球面严格次临界的 Tomas–Stein 型限制估计，但二进绝对求和恰在端点失败。本章构造一个含球面测度的解析分布族，并在一条适当的复参数竖线上证明其 Fourier 核一致有界（带可控的虚参数增长）。下一章通过解析插值将这条界与另一竖线的 Plancherel 界结合，完成遗漏的端点。

## 124.1 规范化的一侧复幂分布

对复数 $\zeta$ 且 $\operatorname{Re}\zeta>-1$，令

$$
D_\zeta(u)=\frac{u_+^\zeta}{\Gamma(\zeta+1)},\qquad
u_+^\zeta=
\begin{cases} e^{\zeta\log u},&u>0,\\0,&u<0.\end{cases}
$$

这是局部可积函数所定义的分布。对任意参数紧集，选择正整数 $k$ 使 $\operatorname{Re}(\zeta+k)>-1$，定义

$$
D_\zeta=\partial_u^k D_{\zeta+k}.
$$

对于初始定义区域，分布微分恒等式 $\partial_u D_{\zeta+1}=D_\zeta$ 由分部积分和 Gamma 递推给出；当 $\operatorname{Re}\zeta>-1$，被微分的幂在零端消失，无额外边界项。这也使不同 $k$ 的延拓相容。对紧支撑光滑测试函数的配对积分关于 $\zeta$ 全纯，因为紧参数块内幂的实部有可积下界，任意参数微分增加对数因子仍局部可积，反复从积分中求导合法。因此 $\zeta\mapsto D_\zeta$ 是整解析分布族。

特别由于 $D_0=\mathbf1_{u>0}$，其分布导数为 Dirac 测度，

$$
\boxed{D_{-1}=\delta_0.}
$$

Γ 规范化极为关键：若直接延拓 $u_+^\zeta$ 则在负整数附近通常出现极点，而规范化后的族在这些参数仍有有限分布值。

## 124.2 单位球内的一族 Fourier 乘子

在 $\mathbb R^d$、$d\ge2$，定义

$$
M_z(\xi)=\frac{(1-|\xi|^2)_+^z}{\Gamma(z+1)},\quad \operatorname{Re}z>-1.
$$

将其延拓为整解析紧支撑分布的方法如下。在单位球边界附近使用径向变量 $u=1-r^2$。若测试函数为 $\varphi(\xi)$，径向积分的 Jacobian 给

$$
\frac12(1-u)^{(d-2)/2}\int_{S^{d-1}}\varphi(\sqrt{1-u}\,\omega)d\sigma(\omega).
$$

它在 $u=0$ 两侧的充分小邻域内光滑。乘一个局部光滑截断（在 $u=0$ 等于一）后，将边界部分定义为 $D_z$ 与这一光滑紧支撑函数的配对。其余球内部分远离边界，直接用原可积函数表达式，作为 $z$ 的函数整解析。因在 $\operatorname{Re}z>-1$ 与原积分一致，整个延拓独立于分割选择，由全纯函数唯一性确保。其支撑始终在闭单位球内。

代入 $z=-1$，球内远离边界部分因 $1/\Gamma(0)=0$ 而为零，边界部分由 $D_{-1}=\delta_0$ 选择径向 Jacobian 的 $u=0$ 值。因此

$$
\boxed{M_{-1}=\tfrac12\,\sigma_{S^{d-1}}}
$$

作为 $\mathbb R^d$ 上的分布。这解释为何解析族可在复参数中穿越从体积分变为曲面积分的点。

定义不带逆变换常数的核

$$
K_z(x)=\langle M_z(\xi), e^{ix\cdot\xi}\rangle .
$$

由于分布支撑紧，此配对可在指数函数前乘一个等于一于支撑邻域的紧支撑截断，与截断选择无关。对固定 $x$，$K_z(x)$ 为 $z$ 的整函数；对固定 $z$，它关于 $x$ 光滑。这个规范下 $K_{-1}$ 等于第122章球面核的一半。

## 124.3 通过横截面化为一维振荡积分

由旋转不变性，$K_z$ 只依赖 $R=|x|$。当 $\operatorname{Re}z>-1$，旋转取 $x=Re_1$，把 $\xi$ 写成 $(t,\eta)$，$\eta\in\mathbb R^{d-1}$。固定 $|t|<1$，对半径 $\sqrt{1-t^2}$ 的横截面以极坐标积分，Beta 积分给

$$
\frac1{\Gamma(z+1)}
\int_{|\eta|^2<1-t^2}(1-t^2-|\eta|^2)^z d\eta
=\frac{\pi^{(d-1)/2}}{\Gamma(z+(d+1)/2)}
(1-t^2)^{z+(d-1)/2}.
$$

因此

$$
K_z(R)=\pi^{(d-1)/2}\int_{-1}^1e^{iRt}
\frac{(1-t^2)^{z+(d-1)/2}}{\Gamma(z+(d+1)/2)}dt.
$$

将一维分布
$(1-t^2)_+^\zeta/\Gamma(\zeta+1)$ 延拓：在右端点令 $u=1-t$，于是 $1-t^2=u(2-u)$，用 $D_\zeta(u)(2-u)^\zeta$ 加局部截断定义；左端点用 $u=1+t$ 同样处理；内部远离两端点的部分直接定义。这里 $(1-t^2)_+^\zeta$ 的含义始终为 $|t|<1$ 内的幂及外面零。光滑正因子 $(2-u)^\zeta$ 在端点邻域合法。这样右侧配对整解析于 $\zeta=z+(d-1)/2$，且在原参数范围成立，故由全纯唯一性，横截面公式对所有 $z$ 成立（以分布配对解释积分）。

## 124.4 一个端点振幅的 Fourier 估计

为控制下节的左竖线，先证明如下初等估计：若 $a\in C_c^\infty([0,\infty))$（此处表示在闭半轴光滑、支撑紧，允许 $a(0)\ne0$），固定支撑于 $[0,c]$，则对 $\tau\in\mathbb R,R\ge1$，

$$
\left|\int_0^\infty e^{\pm iRu}u^{i\tau}a(u)du\right|
\le\frac{C_c(1+|\tau|)^2}{R}\max_{0\le j\le2}\|a^{(j)}\|_\infty.
$$

取光滑截断 $\chi(Ru)$ 在 $u\le1/R$ 等于一、$u\ge2/R$ 等于零。近零部分由 $|u^{i\tau}|=1$ 直接界为 $2\|a\|_\infty/R$。远离零的部分振幅 $b(u)=(1-\chi(Ru))u^{i\tau}a(u)$ 光滑紧支撑于开半轴，可对 $e^{\pm iRu}$ 积分分部两次，得到 $R^{-2}\int|b''|du$。其中

$$
|(u^{i\tau})'|\le|\tau|/u,\qquad
|(u^{i\tau})''|\le|\tau|(|\tau|+1)/u^2.
$$

远零部分积分 $\int_{1/R}^{c} u^{-2}du\le R$（若区间为空按零）。一阶因子积分 $\int_{1/R}^{c}u^{-1}du$ 至多 $C_c(1+\log R)\le C'_cR$。截断导数支撑在 $u\asymp1/R$，一阶导数 $O(R)$、二阶 $O(R^2)$，支撑长度 $O(R^{-1})$，因此相应二阶 Leibniz 展开项积分均不超过 $C_cR(1+|\tau|)^2\max_{j\le2}\|a^{(j)}\|_\infty$。除以 $R^2$ 即得所需估计。这里两次分部避免一次分部后出现不必要的对数增长。

## 124.5 左竖线的有界核

取

$$
z=-\frac{d+1}{2}+i\tau ,
$$

则横截面幂次 $\zeta=z+(d-1)/2=-1+i\tau$。在右端点用 $u=1-t$ 及固定光滑截断 $\chi(u)$，因 $D_{-1+i\tau}=\partial_u D_{i\tau}$，局部配对为（忽略单位相位及常数 $\pi^{(d-1)/2}$）

$$
-\frac1{\Gamma(1+i\tau)}\int_0^\infty
u^{i\tau}\frac{d}{du}\bigl(e^{-iRu}\chi(u)(2-u)^{-1+i\tau}\bigr)du.
$$

记 $a_\tau=\chi(u)(2-u)^{-1+i\tau}$，令 $\chi$ 支撑于 $u<1/2$。其各阶有限导数满足 $\|a_\tau^{(j)}\|_\infty\le C_j(1+|\tau|)^j$，因为正因子 $2-u$ 一致远离零，虚幂模长为一。导数展开为 $-iRe^{-iRu}a_\tau+e^{-iRu}a_\tau'$ 两项。对 $R\ge1$，第一项用第4节的 $R^{-1}$ 估计抵消 $R$，第二项直接以 $L^1$ 控制即可。$R\le1$ 时二者都直接可积。左端点同理只是指数符号相反。中间部分远离奇点，普通积分绝对值至多 $C/|\Gamma(i\tau)|$，因为 $(1-t^2)^{-1}$ 有界。由 Gamma 递推 $1/\Gamma(i\tau)=i\tau/\Gamma(1+i\tau)$，在 $\tau=0$ 按整函数值零解释。

**Gamma 输入。** 使用标准 Gamma 反射及递推公式（不在本章重证），有 $|\Gamma(1+i\tau)|^2=\pi\tau/\sinh(\pi\tau)$，零处连续取一。因此倒数至多 $C e^{C|\tau|}$。把有限阶多项式增益吸收到指数常数，可得

$$
\boxed{\sup_{x\in\mathbb R^d}|K_{-(d+1)/2+i\tau}(x)|
\le C_d e^{C_d(1+|\tau|)}.}
$$

此端点核界来自一个规范化的边界分布，而非把不可积的实幂函数机械地当成普通积分。下一章将使用它证明严格次临界之外的 Tomas–Stein 等号端点。

## 习题

<div data-mb-exercise="ch124-ex01">

证明 $D_\zeta$ 的整解析分布延拓及 $D_{-1}=\delta_0$，解释 Gamma 规范化的作用。

</div>

<div data-mb-exercise="ch124-ex02">

利用径向坐标及边界截断构造 $M_z$ 的解析延拓，严格计算 $M_{-1}=\sigma/2$。

</div>

<div data-mb-exercise="ch124-ex03">

用横截面极坐标和 Beta 积分推导 $K_z(R)$ 的一维表达，并说明如何延拓到任意参数。

</div>

<div data-mb-exercise="ch124-ex04">

证明闭半轴复幂振幅的 $R^{-1}$ 振荡估计，特别控制远零区间的二阶导数积分。

</div>

<div data-mb-exercise="ch124-ex05">

通过端点分布导数形式及上题估计证明左竖线核一致有界，并用 Gamma 公式控制虚参数增长。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十四章)
