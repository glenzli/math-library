# 第九十六章　正则变化 Bernstein 指数的倾斜局部极限与鞍点渐近

第91章对一般正则变化的 Bernstein 指数建立了小值概率的对数渐近公式，第92至95章进一步计算了稳定指数的乘法首项和修正。本章把倾斜密度的一致局部极限定理推广到一般正则变化的 Bernstein 指数。利用 Lévy 尾部的 Tauber 渐近式，在与频率匹配的尺度区间估计测度质量，从而获得全频一致可积控制；不要求 Lévy 测度绝对连续。

## 96.1　Lévy 表示与倾斜特征指数

设 $X$ 为非负有限随机变量，其 Laplace 变换为 $\mathbb E e^{-tX}=e^{-\psi(t)}$，其中 $\psi$ 为 Bernstein 函数，$\psi(0+)=0$，且在无穷端以指数 $\alpha\in(0,1)$ 正则变化。由第69章的表示与第86章的导数渐近，

$$
\psi(t)=\int_{(0,\infty)}(1-e^{-ts})\,d\nu(s),\qquad
\int(1\wedge s)\,d\nu(s)<\infty .
$$

由 $\psi(0+)=0$ 得常数项为零；又由于 $\psi(t)/t\to0$，且表示中的漂移非负，故漂移系数为零。由内部指数和单调性，$\psi(t)\to\infty$；又 $\psi(t)\le\nu((0,\infty))$，故 $\nu((0,\infty))=\infty$；Lévy 条件同时保证 $\nu$ 为 $\sigma$-有限正 Borel 测度。

定义指数倾斜概率 $d\mathbb P_t=e^{-tX+\psi(t)}d\mathbb P$，沿用

$$
m_t=\psi'(t),\quad \sigma_t^2=-\psi''(t)>0,\quad
H_t=t\sigma_t,\quad Y_t=\frac{X-m_t}{\sigma_t}.
$$

由第86章，

$$
H_t^2\sim\alpha(1-\alpha)\psi(t)\longrightarrow\infty,\qquad
m_t\sim\alpha\psi(t)/t,\qquad \sigma_t/m_t\longrightarrow0.
$$

对任意固定 $k\ge1$，记 $M_k(t)=\int s^k e^{-ts}d\nu(s)$，则

$$
M_k(t)=(-1)^{k-1}\psi^{(k)}(t)\sim
\alpha(1-\alpha)\cdots(k-1-\alpha)\frac{\psi(t)}{t^k}.
$$

$k=1$ 时系数为 $\alpha$。可在积分号下求导，因为在零附近 $s^k=O(s)$，在 $s\ge1$ 处，任取紧正参数区间 $[t_0,t_1]$，$s^ke^{-ts}\le s^ke^{-t_0s}$ 有界，且远端 Lévy 测度有限。特别 $M_1=m_t,M_2=\sigma_t^2$。

记 $\chi_t(u)=\mathbb E_t e^{iuY_t}$，$\psi$ 的积分式在 $\operatorname{Re}z>0$ 可全纯延拓：对紧子集，有 $|1-e^{-zs}|\le |z|s$（$s\le1$）、$|1-e^{-zs}|\le2$（$s>1$），各正阶导数也满足上述一致可积控制。Laplace 变换亦全纯且在正实轴上等于 $e^{-\psi}$，由恒等定理知等式在整个右半平面成立。于是令 $v=u/\sigma_t$，由 $\chi_t(u)=\exp[\psi(t)-\psi(t-iv)-ivm_t]$。将 Lévy 积分式及 $m_t=\int se^{-ts}d\nu(s)$ 代入，并用 $|e^{ivs}-1-ivs|\le v^2s^2/2$ 及 $M_2(t)<\infty$ 确认积分绝对收敛，得到连续指数的精确表示

$$
\log\chi_t(u)=\int e^{-ts}(e^{ivs}-1-ivs)d\nu(s).
$$

此处的对数指在频率零点取零的连续对数，无须逐点选择主值对数分支。

## 96.2　Lévy 尾质量与全频控制

记 $N(s)=\nu((s,\infty))$。由第87章的正则变化 Tauber 反演，

$$
N(1/t)\sim\frac{\psi(t)}{\Gamma(1-\alpha)},\qquad
\nu((1/t,2/t])=N(1/t)-N(2/t)
\sim\frac{1-2^{-\alpha}}{\Gamma(1-\alpha)}\psi(t).
$$

后一个系数严格正，故对所有充分大 $w$，区间 $(1/w,2/w]$ 的质量不小于 $c_0\psi(w)$，其中 $c_0>0$ 可由上述正极限比例的一半选取。该估计不要求 $\nu$ 具有密度。

由倾斜特征函数的表达，

$$
-\log|\chi_t(u)|=\int e^{-ts}(1-\cos(vs))d\nu(s).
$$

若 $|v|\le t$，考虑 $s\in(1/t,2/t]$，有 $|vs|\le2$，函数 $(1-\cos a)/a^2$ 在 $a=0$ 连续延拓为 $1/2$，在 $[-2,2]$ 的最小值严格正，故 $1-\cos(vs)\ge c_1v^2s^2\ge c_1(v/t)^2$。同时， $e^{-ts}\ge e^{-2}$。因此

$$
-\log|\chi_t(u)|\ge c_2\psi(t)(v/t)^2\ge c_3u^2
\quad(|u|\le H_t).
$$

最后一个不等式利用 $H_t^2\asymp\psi(t)$。若 $|v|\ge t$，则考虑 $s\in(1/|v|,2/|v|]$，此时 $|vs|\in(1,2]$，$1-\cos(vs)\ge1-\cos1>0$，$e^{-ts}\ge e^{-2}$。故

$$
-\log|\chi_t(u)|\ge c_4\psi(|v|).
$$

利用 $\psi$ 的正则变化和单调性，对任意 $w\ge t$ 且 $t$ 充分大，有

$$
\frac{\psi(w)}{\psi(t)}\ge c_5(w/t)^{\alpha/2}.
$$

证明如下：由 $\psi(2t)/\psi(t)\to2^\alpha$，参数超过固定阈值时比值至少 $2^{\alpha/2}$。取整数 $j\ge0$ 使 $2^j\le w/t<2^{j+1}$，由迭代估计及单调性得到上述不等式（常数 $2^{-\alpha/2}$）。所以在 $|u|\ge H_t$ 时，

$$
-\log|\chi_t(u)|\ge c_6 H_t^2(|u|/H_t)^{\alpha/2}\ge c_6|u|^{\alpha/2}
$$

在 $H_t\ge1$ 时成立。综合两种频率区域的估计，得到统一上界

$$
\boxed{|\chi_t(u)|\le \exp[-c\min(u^2,|u|^{\alpha/2})]}
\quad(t\ge t_0,\ u\in\mathbb R).
$$

右端乘任意固定频率幂后仍可积。该上界的常数和阈值依赖固定的指数及实际 $\psi$。因此全频估计来自连续尺度上的尾部质量下界，而非测度密度的光滑性。

## 96.3　倾斜密度的一致局部极限定理

**定理（正则变化 Bernstein 倾斜局部极限）。** 在上述条件下，原变量 $X$ 有全实轴光滑密度 $f$。对充分大的 $t$，$Y_t$ 有全实轴光滑密度 $p_t$，且对每个固定非负整数 $k$，

$$
\sup_{y\in\mathbb R}|p_t^{(k)}(y)-\varphi^{(k)}(y)|\longrightarrow0,\qquad
\varphi(y)=\frac{e^{-y^2/2}}{\sqrt{2\pi}}.
$$

**证明。** 对实数 $a$，$e^{ia}-1-ia=-a^2/2+O(|a|^3)$，全实轴余项可取 $|a|^3/6$（由积分形式 Taylor 余项）。故

$$
\log\chi_t(u)=-u^2/2+O\left(|u|^3M_3(t)/\sigma_t^3\right)
=-u^2/2+O(|u|^3/H_t).
$$

第二个等号，利用 $M_3\sim\alpha(1-\alpha)(2-\alpha)\psi(t)/t^3$ 以及 $H_t^2\asymp\psi(t)$。对每个固定 $u$，$\chi_t(u)\to e^{-u^2/2}$。由上一节的一致可积控制及带权支配收敛定理得

$$
\int_{\mathbb R}(1+|u|^k)|\chi_t(u)-e^{-u^2/2}|du\longrightarrow0.
$$

由可积特征函数 Fourier 反演，倾斜标准变量具有光滑密度（各阶导数通过带权可积性），且上述积分控制密度及其各阶导数的全局一致误差。任取一个充分大固定 $t$，通过逆测度变换得到原变量的密度

$$
f(x)=e^{tx-\psi(t)}\sigma_t^{-1}p_t((x-m_t)/\sigma_t).
$$

该式定义原分布在全实轴上的光滑密度。对不同充分大 $t$ 所得密度都代表同一测度，因连续性而逐点相等；由于原分布在负半轴无质量，该密度在那里恒为零。证毕。

## 96.4　小值概率的乘法首项与条件短缺量

对于充分小的 $x>0$，记 $t=t_x$ 为唯一满足 $m_t=x$ 的鞍点，$I(x)=\psi(t)-tx$。存在性与唯一性由第91章的严格递减导数及其趋零性得到；$x\downarrow0$ 时 $t_x\to\infty$。代入上述密度公式与 $p_t(0)\to\varphi(0)$，得到

$$
f(x)\sim\frac{e^{-I(x)}}{\sqrt{2\pi}\sigma_t}.
$$

将原密度积分作变量代换 $v=t(x-z)$（密度在负实轴为零），得到精确表示

$$
F(x)=\mathbb P(X\le x)=\frac{e^{-I(x)}}{H_t}
\int_0^\infty e^{-v}p_t(-v/H_t)dv .
$$

由于 $p_t$ 在全实轴上一致收敛、$H_t\to\infty$，且 $\sup_y p_t(y)$ 对充分大 $t$ 一致有界，由 $Ce^{-v}$ 的可积控制，支配收敛给出上式积分趋于 $\varphi(0)$，从而

$$
\boxed{F(x)\sim\frac{e^{-I(x)}}{\sqrt{2\pi}H_t}.}
$$

特别 $F(x)>0$ 对充分小的正 $x$ 成立，且 $f(x)/(tF(x))\to1$。该式将第91章的对数首项加强为精确乘法首项。

在条件 $X\le x$ 下定义短缺量 $V_x=t_x(x-X)$。它在 $v\ge0$ 的密度为

$$
g_x(v)=\frac{e^{-v}p_t(-v/H_t)}{\int_0^\infty e^{-z}p_t(-z/H_t)dz}.
$$

分母趋于严格正的 $\varphi(0)$，除去因子 $e^{-v}$ 后的分子一致有界且逐点趋 $\varphi(0)$，故对任意固定实数 $k\ge0$，由支配收敛得到

$$
\int_0^\infty (1+v^k)|g_x(v)-e^{-v}|dv\to0,\qquad
\mathbb E[V_x^k\mid X\le x]\to\Gamma(k+1).
$$

其中 $g_x$ 已经是条件密度，后一式的期望仍明确标出原条件。这里的首项适用于一般指数 $\psi$，鞍点和方差须由实际的 $\psi$ 计算；并不要求 $\psi$ 为纯幂函数。

## 96.5　习题

<div data-mb-exercise="ch96-ex01">

**习题 96.1（零漂移及原点无原子）。** 由 $\psi(t)/t\to0$ 和 Bernstein 表示证明漂移为零；并由 $\psi(t)\to\infty$ 证明 $X$ 在零点没有原子。

</div>
<div data-mb-exercise="ch96-ex02">

**习题 96.2（Lévy 尾的区间质量比例）。** 用第87章的尾部渐近，推广第96.2节的区间质量估计至 $\nu((a/t,b/t])$，$0<a<b<\infty$，求其相对于 $\psi(t)$ 的极限比例。

</div>
<div data-mb-exercise="ch96-ex03">

**习题 96.3（低频与高频阻尼估计）。** 仔细证明两段频率下界。解释为什么只用一次围绕 $1/t$ 的固定跳跃区间不能保证所有高频的余弦阻尼下界。

</div>
<div data-mb-exercise="ch96-ex04">

**习题 96.4（阈值左移与条件概率比值）。** 利用密度局部极限与指数测度还原，计算有限 $\lambda\ge0$ 时 $F(x-\lambda/t_x)/F(x)$ 的极限，并证明 $x-\lambda/t_x>0$ 对充分小 $x$ 成立。

</div>
<div data-mb-exercise="ch96-ex05">

**习题 96.5（混合幂的真实鞍点及指数差）。** 取 $\psi(t)=a t^\alpha+b t^\beta$，$a,b>0,0<\beta<\alpha<1$。证明其满足所需条件，写出真实鞍点方程及 $H_t^2$，说明为何在一般情形不能只凭 $\psi(t)\sim a t^\alpha$ 就把乘法首项中的指数 $I(x)$ 替成其等价首项。

</div>

[本章习题解答](SOLUTIONS.md#第九十六章)
