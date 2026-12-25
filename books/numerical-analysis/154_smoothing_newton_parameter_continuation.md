# 第一百五十四章 随平滑尺度缩小的 Newton 续算

正部函数的折点被圆滑以后，Newton 法不再需要挑选活动面。但把圆滑区缩小十倍，并不意味着原来的近似解还能落在同样宽的快速收敛区域：函数本身变化小了，转折处的曲率却更大了。适当的策略不是每次把平滑参数骤降后从头求解，而是算出根随参数移动多远，以及当前误差要控制到多小，才能在每次缩尺度之后只做一个校正步。

## 154.1 参数变化时根移动多少

以下 $C=[0,\infty)^n$、$n\ge1$，$F(x)=Ax+b$，其中 $A$ 为实矩阵，$(A+A^T)/2\succeq mI$、$\|A\|\le L$、$0<m\le L$。固定 $a>0,\beta\in\mathbb R^n$。对 $\mu>0$ 记

$$
g_\mu(z)=\Phi_{\mu,a}(z)-a\beta
        =z-(I-aA)p_\mu(z)+a(b-\beta)
$$

并以 $z_\mu$ 表示其唯一根，存在性见[第153章](153_smooth_orthant_complementarity_central_path.md)。用 $g_0$ 和 $z_0$ 表示硬投影方程及其唯一根。记 $\kappa=\|I-aA\|$，所以 $\kappa\le q_a$；取 $K=K_a=1+q_a/(am)$，用同一个 $K$ 控制所有平滑尺度的方程误差，也控制硬投影的误差。这里 $z_0$ 只表示参数零的**精确**根，迭代将用另一符号。

对固定标量 $s$、$\mu>0$，$\partial_\mu p_\mu(s)=2\mu/\sqrt{s^2+4\mu^2}\le1$。由中值定理以及 $\mu\downarrow0$ 时 $p_\mu(s)\to p_0(s)$，对任意 $\mu,\nu\ge0$ 都有 $|p_\mu(s)-p_\nu(s)|\le|\mu-\nu|$。逐坐标得到

$$
\|g_\mu(z)-g_\nu(z)\|\le \kappa\sqrt n\,|\mu-\nu|.
$$

在 $z=z_\mu$ 处应用此式，再对 $g_\nu$ 用第147或153章的方程误差界，

$$
\|z_\mu-z_\nu\|\le M|\mu-\nu|,\qquad M=K\kappa\sqrt n.
$$

这不要求 $a$ 处于收缩范围。如果 $\kappa=0$，则 $g_\mu(z)=z+a(b-\beta)$ 与 $\mu$ 完全无关，硬方程和所有平滑方程共享同一个可直接求出的根。下文只讨论 $\kappa>0$ 的情况。

## 154.2 曲率上界随 $1/\mu$ 增长

固定 $\mu>0$，平滑导数为

$$
G_\mu(z)=Dg_\mu(z)=I-D_\mu(z)+aAD_\mu(z),\qquad
D_\mu(z)=\operatorname{diag}\bigl(p_\mu'(z_j)\bigr).
$$

由 $0\prec D_\mu(z)\prec I$ 与[第148章](148_polyhedral_normal_map_newton_finite_termination.md)的逆界，$G_\mu(z)$ 处处可逆、$\|G_\mu(z)^{-1}\|\le K$。但逆界不等于曲率界。再求一阶标量导数，

$$
p_\mu''(s)=\frac{2\mu^2}{(s^2+4\mu^2)^{3/2}}\le\frac1{4\mu}.
$$

利用对角矩阵范数是对角绝对值的最大值，得到

$$
\|G_\mu(z)-G_\mu(z')\|
\le \frac{\kappa}{4\mu}\max_j|z_j-z_j'|
\le \frac{\kappa}{4\mu}\|z-z'\|.
$$

**命题（一次平滑 Newton 校正的误差）。** 记 $c=K\kappa/8$。对任何 $z\in\mathbb R^n$，精确步 $z^+=z-G_\mu(z)^{-1}g_\mu(z)$ 满足

$$
\|z^+-z_\mu\|\le \frac c\mu \|z-z_\mu\|^2 .
$$

**证明。** 令 $e=z-z_\mu$，沿线段积分 $g_\mu(z)-g_\mu(z_\mu)=\int_0^1G_\mu(z_\mu+t e)e\,dt$。因此

$$
\|G_\mu(z)e-g_\mu(z)\|
\le\frac{\kappa}{4\mu}\|e\|^2\int_0^1(1-t)\,dt
=\frac{\kappa}{8\mu}\|e\|^2.
$$

对恒等式 $z^+-z_\mu=G_\mu(z)^{-1}(G_\mu(z)e-g_\mu(z))$ 取范数即得。证毕。

如果 $\|e\|\le\mu/(2c)$，这一步至少减半；不在此范围内时，上式仍成立，但不保证误差缩小。因此一个能保证减半的邻域随平滑尺度成比例缩小。

## 154.3 按比例缩尺度，每次只校正一步

选 $\eta=1/(8c)>0$，并选 $0<\sigma<1$ 满足

$$
1-\sigma\le\frac{\eta}{M+2\eta}.
$$

先取任意 $\mu_0>0$，并求一个近似 $w^0$，要求 $K\|g_{\mu_0}(w^0)\|\le\eta\mu_0$；这是对 $\|w^0-z_{\mu_0}\|\le\eta\mu_0$ 的可算充分条件。以后用 $\mu_{k+1}=\sigma\mu_k$，以 $w^k$ 为初值对 $g_{\mu_{k+1}}$ 做一个 Newton 校正得到 $w^{k+1}$。

**定理（单步续算的误差不变量）。** 以上设置下，若各阶段用精确 Newton 校正，则对每个整数 $k\ge0$ 有 $\|w^k-z_{\mu_k}\|\le\eta\mu_k$。若校正步 $p_k$ 只满足

$$
\|G_{\mu_{k+1}}(w^k)p_k+g_{\mu_{k+1}}(w^k)\|
\le \frac{\eta\mu_{k+1}}{2K}
$$

并令 $w^{k+1}=w^k+p_k$，同一不变量仍成立。返回硬投影可行点 $p_0(w^k)$ 时，与原变分不等式解 $x_*=p_0(z_0)$ 的距离不超过 $(\eta+M)\mu_k$。

**证明。** 初始化证书给基例。若旧阶段误差不超过 $\eta\mu_k$，预报误差满足

$$
\|w^k-z_{\mu_{k+1}}\|
\le\bigl(\eta+M(1-\sigma)\bigr)\mu_k
\le 2\eta\mu_{k+1}.
$$

最后一步正是将所给比例条件移项。一次精确校正后误差不超过 $4c\eta^2\mu_{k+1}=(\eta/2)\mu_{k+1}$。若采用近似步，它与精确步的差是同一 Jacobian 的逆作用在线性系统残差上，故距离至多 $\eta\mu_{k+1}/2$。相加得到下一阶段的归纳命题。最后由参数根的移动界和投影非扩张，

$$
\|p_0(w^k)-p_0(z_0)\|
\le\|w^k-z_{\mu_k}\|+\|z_{\mu_k}-z_0\|
\le(\eta+M)\mu_k .
$$

证毕。

因 $\mu_k=\mu_0\sigma^k$，想使上界不超过 $\varepsilon>0$，只需最小的非负整数 $k$ 使 $\sigma^k\le\varepsilon/((\eta+M)\mu_0)$。比例条件是保守的充分条件，不是必须采用的实际步幅；较大胆试步若失败，应重新验证残差或回退，而不是套用这一归纳保证。

## 154.4 一个可核算的初次缩放

取一维 $F(x)=2x$、$\beta=0,a=1$。可用 $m=L=2,q_a=1,K=3/2,\kappa=1$，所以 $M=3/2,c=3/16,\eta=2/3$；比例条件化为 $\sigma\ge13/17$。此时正乘积等式为 $x_\tau (2x_\tau)=\tau^2$、$\tau=\mu$，故 $x_\tau=\mu/\sqrt2$、$z_\mu=x_\tau-2x_\tau=-\mu/\sqrt2$。从 $\mu_0=1$ 的精确根出发，取 $\sigma=4/5$，则前向误差 $\|z_1-z_{4/5}\|=1/(5\sqrt2)$（这里下标为平滑参数）。用第154.2节的公式，第一次精确校正后误差至多

$$
\frac{3}{16}\,\frac{5}{4}\,\frac1{50}=\frac3{640}.
$$

原解为0。虽然平滑方程在这个例子的参数曲线上精确可解，但 Newton 邻域的尺度效应确实存在：例如在转折处 $z=0$，$g_\mu''(0)=1/(4\mu)$，全局曲率不能用一个与 $\mu$ 无关的常数界住。

## 习题

<div data-mb-exercise="ch154-ex01">

证明对标量 $p_\mu(s)$，以 $1$ 作为关于 $\mu$ 的全局 Lipschitz 常数是最优的。用第154.4节的根路径计算实际漂移系数，并与该例的理论 $M$ 对照。

</div>

<div data-mb-exercise="ch154-ex02">

在一维比较两种仿射场：$a=1,F(x)=x+b$ 与 $a=1,F(x)=2x+b$。分别求 $G_\mu$、平滑二阶导数的全局上界，并说明第二种情况下 $1/(4\mu)$ 确实达到、而第一种的平滑曲率完全抵消。

</div>

<div data-mb-exercise="ch154-ex03">

假设已经得到续算常数 $M=3,c=1/4$，取 $\mu_0=1,\sigma=7/8$。检查它是否满足比例条件，并求能保证原可行误差不超过 $1/10$ 的最小非负步数（用第154.3节上界，不假定实际误差取等）。

</div>

<div data-mb-exercise="ch154-ex04">

为初始化，给定较小的收缩尺度 $s>0$ 和相配的 $\nu=\sqrt s\,\tau$，已算出近似方程变量 $z_s$。记 $x=p_\nu(z_s)$、$y=(x-z_s)/s$。若在另一个尺度 $a>0$ 取 $\mu=\sqrt a\,\tau,z_a=x-ay$，证明新尺度的平滑残差恰是旧尺度的 $a/s$ 倍，并给出如何认证初始化的式子。

</div>

<div data-mb-exercise="ch154-ex05">

假设续算比例已通过，从预报点 $w^k$ 对下一个尺度求近似线性步，只知道线性残差不超过 $\theta$ 乘该点的平滑方程残差。用第153章的上界与第154.3节的预报误差，给出使不变量继续成立的一个统一相对容限 $\theta$。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十四章)
