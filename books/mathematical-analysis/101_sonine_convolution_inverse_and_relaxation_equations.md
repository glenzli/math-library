# 第一百零一章　Sonine 卷积互逆与广义松弛方程

上章构造了 Laplace 变换为 $1/\psi$ 的势测度。本章引入 Laplace 变换为 $\psi(\lambda)/\lambda$ 的 Lévy 尾核测度，建立二者的 Sonine 型卷积互逆关系，从而研究广义记忆导数及其 Volterra 积分方程。在无界完全 Bernstein 指数的条件下证明松弛方程解的存在唯一性，并求得幂指数情形的 Mittag–Leffler 级数解。

## 101.1　Lévy 尾核与势测度的互逆关系

设非零 Bernstein 函数 $\psi$ 的表示为

$$
\psi(\lambda)=a+b\lambda+\int_{(0,\infty)}(1-e^{-\lambda s})d\nu(s).
$$

定义局部有限正测度

$$
K=b\delta_0+k(t)dt,\qquad
k(t)=a+\nu((t,\infty)),\quad t>0.
$$

注意对每个 $R>0$，Tonelli 给

$$
\int_0^R\nu((t,\infty))\,dt
=\int_{(0,\infty)}\min(R,s)\,d\nu(s)<\infty,
$$

故即使核函数在零点附近发散，仍局部可积。其 Laplace 变换为

$$
\widehat K(\lambda)=b+\frac a\lambda+
\int\int_0^s e^{-\lambda t}dt\,d\nu(s)
=\frac{\psi(\lambda)}{\lambda}.
$$

记 $\ell$ 为半轴 Lebesgue 测度。由第100章的势变换 $\widehat U(\lambda)=1/\psi(\lambda)$，由卷积的 Laplace 变换乘法公式及唯一性得

$$
\boxed{K*U=\ell.}
$$

此即广义 Sonine 核对的互逆关系。对 $z\ge0$，令 $K_z=K+z\ell$，则同理有

$$
K_z*U_z=\ell.
$$

这些等式是正测度恒等式。在两测度均绝对连续于 Lebesgue 测度时，方可直接写成两种局部可积密度的普通函数卷积，不能一律忽略 $b\delta_0$ 或 $U$ 的零点原子。

如果 $\psi$ 完全 Bernstein 且 $b=0,\ \psi(\infty)=\infty$，由第100章，$U=u(t)dt$，$K=k(t)dt$，均为局部可积非负非增函数；由测度恒等式知 $\int_0^t k(t-s)u(s)ds=1$ 几乎处处。进一步可将等式推广至每个 $t>0$：在 $t$ 的小紧邻域内，把积分两端各长 $\varepsilon$ 的区间去掉，端部由于另一因子的变量远离零点而一致有界（固定 $t\in[t_0,t_1]$，取 $0<\varepsilon<t_0/2$），积分分别由 $C\int_0^\varepsilon u$、$C\int_0^\varepsilon k$ 控制，趋于零；中部两个因子在正轴连续（完全 Bernstein 的 Lévy 密度与势密度完全单调，其尾核也连续），由支配收敛定理知截断卷积连续。因此卷积在正轴上连续，几乎处处等式可提升为逐点等式。

对幂指数 $\psi(\lambda)=\lambda^\alpha$、$0<\alpha<1$，$k(t)=t^{-\alpha}/\Gamma(1-\alpha)$、$u(t)=t^{\alpha-1}/\Gamma(\alpha)$，可由 Laplace 变换唯一性确定。Beta 积分验证

$$
\int_0^t\frac{(t-s)^{-\alpha}s^{\alpha-1}}{\Gamma(1-\alpha)\Gamma(\alpha)}ds=1.
$$

## 101.2　广义记忆导数及积分逆

对局部绝对连续函数 $f:[0,\infty)\to\mathbb R$ 定义

$$
D_\psi f(t)=(K*f')(t)=b f'(t)+\int_0^t k(t-s)f'(s)ds.
$$

右端卷积几乎处处有定义并局部可积：在有限区间上，$k,f'$ 均可积，利用 Tonelli 定理估计绝对值卷积的积分。对局部有限正测度 $\eta$ 与局部可积函数 $h$ 的半轴卷积，取 $\int_{[0,t]}h(t-s)d\eta(s)$ 的几乎处处定义；各 $[0,T]$ 的 $L^1$ 范数不超过 $\eta([0,T])\|h\|_{L^1([0,T])}$，故不依赖所选函数的零测集代表。

设 $g$ 局部连续，以下微分方程均按几乎处处意义理解。若局部绝对连续函数 $f$ 满足 $D_\psi f=g$、$f(0)=f_0$，则由卷积互逆关系及有限区间上的绝对可积性，应用 Fubini 定理（复合卷积的 $L^1$ 界由局部质量及 $\|f'\|_{L^1}$ 控制）得

$$
U*D_\psi f=U*K*f'=\ell*f'=f-f_0.
$$

因此任何此类解必在几乎处处意义下满足积分方程 $f=f_0+U*g$。在以下正则性假设下，逆命题亦成立。若 $\psi$ 完全 Bernstein、$\psi(\infty)=\infty$ 且 $g\in C^1([0,\infty))$，则 $U=u(t)dt$，无原子。于是

$$
h(t)=(U*g)(t)=\int_0^t u(s)g(t-s)ds,\qquad h(0)=0.
$$

写 $g(v)=g(0)+\int_0^v g'(r)dr$，由 Fubini 定理得到

$$
h'(t)=g(0)u(t)+(U*g')(t)\quad\text{几乎处处},
$$

且 $h$ 局部绝对连续。对 $K*h'$ 作从零到 $t$ 的积分，结合 $h(0)=0$ 和互逆式，

$$
(\ell*K*h')(t)=(K*h)(t)=(K*U*g)(t)=(\ell*g)(t)
$$

几乎处处成立。其中最左端和最右端是局部可积函数的累积积分，故具有局部绝对连续的代表元。二者几乎处处相等，由连续性知处处相等，取两端几乎处处存在的导数得 $D_\psi h=g$。故 $f=f_0+U*g$ 为满足初值的唯一局部绝对连续解（任意两个这类解由上述必要积分方程几乎处处相等，再由连续性得处处相等）。证明只在有限时间区间交换局部卷积，因此无须对 $g$ 额外假设全轴指数增长。

## 101.3　带反应项的 Volterra 松弛方程

继续假定 $\psi$ 完全 Bernstein 且无界。取 $z\ge0$ 与局部 $C^1$ 函数 $g$，考虑

$$
D_\psi f(t)+zf(t)=g(t),\quad f(0)=f_0.
$$

由于 $K_z=K+z\ell$，对局部绝对连续 $f$ 有

$$
K_z*f'=D_\psi f+z(f-f_0).
$$

方程等价于 $K_z*f'=g-zf_0$。$K_z*U_z=\ell$，且 $\psi+z$ 仍是无界完全 Bernstein 函数，因此上一节的构造和唯一性论证可用于新核。结论为

$$
\boxed{f(t)=f_0+(U_z*(g-zf_0))(t).}
$$

右端局部绝对连续，满足初值，微分方程在几乎处处意义成立。

对齐次问题 $g=0,f_0=1,z>0$，记解为 $r_z$：

$$
r_z(t)=1-z\int_0^t u_z(s)ds.
$$

由 $U_z([0,\infty))=1/(z+a)$，得到 $r_z(t)\ge1-z/(z+a)\ge0$，且单调不增。又 $r_z'(t)=-zu_z(t)$，完全单调密度使对于每个 $k\ge1$，

$$
(-1)^kr_z^{(k)}(t)=z(-1)^{k-1}u_z^{(k-1)}(t)\ge0.
$$

所以 $r_z$ 在正轴上完全单调，且 $\lim_{t\to\infty}r_z(t)=a/(z+a)$。该极限反映杀灭项 $a$ 的影响：当 $a>0$ 时，记忆导数中存在 $a(f-f_0)$ 项，因而齐次解未必衰减至零。直接取 Laplace 变换得到

$$
\widehat r_z(\lambda)=\frac1\lambda-\frac{z}{\lambda(z+\psi(\lambda))}
=\frac{\psi(\lambda)}{\lambda(z+\psi(\lambda))}.
$$

无界性假设保证 $U_z$ 没有原点原子，从而 $r_z(0)=1$。若 $\psi$ 有界，则 $U_z$ 含正的原点原子 $B_z>0$；将原测度版公式 $1-zU_z([0,t])$ 用于 $t>0$ 时，零点右极限为 $1-zB_z\ne1$，不能与连续初值1相容，此情形需重新指定初值概念，而不能继续声称有上述连续初值解。

## 101.4　幂指数与 Mittag–Leffler 级数

取 $\psi(\lambda)=\lambda^\alpha$，$0<\alpha<1$。其逆势核为 $u(t)=t^{\alpha-1}/\Gamma(\alpha)$，广义导数便是

$$
D_\psi f(t)=\frac1{\Gamma(1-\alpha)}
\int_0^t(t-s)^{-\alpha} f'(s)ds,
$$

即 Caputo 型分数阶导数。齐次松弛问题等价于积分方程

$$
r_z=1-z\,u*r_z.
$$

第100章或 Beta 积分给 $u^{*j}(t)=t^{j\alpha-1}/\Gamma(j\alpha)$ 对 $j\ge1$ 成立，所以对常数1作卷积幂，

$$
(u^{*j}*1)(t)=\frac{t^{j\alpha}}{\Gamma(1+j\alpha)}.
$$

因此考虑级数

$$
E_\alpha(-zt^\alpha)
=\sum_{j=0}^\infty\frac{(-z)^j t^{j\alpha}}{\Gamma(1+j\alpha)}.
$$

由 Stirling 公式，$\Gamma(1+j\alpha)^{1/j}$ 与 $j^\alpha$ 同阶且趋无穷，故对任意有界时间区间，该级数绝对一致收敛。由于 $u$ 局部可积，可以逐项卷积；利用上一式看出 $1-z u*E_\alpha(-z\,\cdot^\alpha)$ 等于原级数。所得函数亦局部绝对连续：第 $j\ge1$ 项导数的绝对值在 $[0,T]$ 上的积分恰为 $|z|^jT^{j\alpha}/\Gamma(1+j\alpha)$，其级数和有限，故导数级数在 $L^1$ 中收敛。由 $r-r(0)=-zU*r$、局部绝对连续性及 $K*U=\ell$，用第101.2节的积分后取导数论证，知其满足微分方程，并由第101.3节的唯一性，

$$
r_z(t)=E_\alpha(-zt^\alpha).
$$

本章从完全 Bernstein 势密度得出的完全单调性表明，尽管该级数在 $z>0$ 时各项符号交替，$E_\alpha(-zt^\alpha)$ 自身在 $t>0$ 始终非负且完全单调。对于 $\alpha=1$，核是 $K=\delta_0$，导数为通常导数，级数简化为 $e^{-zt}$。该卷积构造统一涵盖通常的常微分方程与分数阶松弛方程。

## 101.5　习题

<div data-mb-exercise="ch101-ex01">

**习题 101.1（Lévy 尾核与 Sonine 互逆）。** 证明 Lévy 尾核局部可积并计算 $\widehat K$。对 $\psi(\lambda)=\lambda/(1+\lambda)$ 明确写出 $K,U$，直接验证 $K*U=\ell$，说明势测度原子不可忽略。

</div>
<div data-mb-exercise="ch101-ex02">

**习题 101.2（一般记忆方程的解及唯一性）。** 在无界完全 Bernstein 假设下证明 $f=f_0+U*g$ 的局部绝对连续性及方程 $D_\psi f=g$ 的唯一性（$g$ 局部 $C^1$）。

</div>
<div data-mb-exercise="ch101-ex03">

**习题 101.3（漂移和杀灭下的松弛解）。** 取 $\psi(\lambda)=a+b\lambda$，$b>0$，$z>0$，直接计算齐次解 $r_z(t)$，并用常微分方程核对其极限和初值。

</div>
<div data-mb-exercise="ch101-ex04">

**习题 101.4（分数阶导数与 Mittag–Leffler 解）。** 对 $\psi(\lambda)=\lambda^\alpha$、$0<\alpha<1$ 由 Beta 积分证明 $D_\psi(t^\gamma)=\Gamma(1+\gamma)t^{\gamma-\alpha}/\Gamma(1+\gamma-\alpha)$（$\gamma>0$）。进一步从卷积级数验证 Mittag–Leffler 松弛解。

</div>
<div data-mb-exercise="ch101-ex05">

**习题 101.5（有界指数与连续初值的冲突）。** 若 $\psi(\lambda)=\lambda/(1+\lambda)$ 有界且 $z>0$，利用第100章的 $U_z$ 求形式松弛解 $1-zU_z([0,t])$ 的零点右极限，证明不存在同时满足 $f(0)=1$、局部绝对连续及 $D_\psi f+zf=0$ 的解。

</div>

[本章习题解答](SOLUTIONS.md#第一百零一章)
