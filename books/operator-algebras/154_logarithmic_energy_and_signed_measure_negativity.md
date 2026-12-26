# 第一百五十四章　对数能量与零质量符号测度的 Fourier 负定性

单个自伴变量的自由概率研究可以通过其谱测度转化为实轴上的相互作用问题。与普通方差相比，对数能量不仅受支撑和尺度影响，还对各谱点之间的间距敏感：如果大量概率质量集中于同一个点，能量会因对数核的奇性而趋向负无穷。本章定义紧支撑概率测度的对数能量，用正则化核严谨处理对角奇性，证明两个有限能量测度的交互能量必有限，并建立零总质量测度差的严格 Fourier 负定性。这一二次型性质随后可用于证明半圆分布的唯一极大变分原理。

## 154.1　对数能量的扩展实定义

设 $\mu,\nu$ 为紧支撑实轴概率测度。记其交互对数能量为
$$
E(\mu,\nu)=\iint\log|x-y|\,d\mu(x)d\nu(y),\qquad
E(\mu)=E(\mu,\mu).
$$
在 $x=y$ 时取 $\log0=-\infty$。因两支撑包含于一个有界区间，对数核有有限上界，故其正部积分有限，扩展实积分定义良好，可能等于 $-\infty$，但不可能为正无穷。

**命题 154.1（原子能量与尺度）。** 若 $\mu$ 有原子，则 $E(\mu)=-\infty$。若 $D_{a,b}\mu$ 为经 $x\mapsto ax+b$ 的推前，其中实数 $a\ne0$，则
$$
E(D_{a,b}\mu)=E(\mu)+\log|a|.
$$

**证明。** 若 $\mu(\{x_0\})=d>0$，则乘积测度 $\mu\otimes\mu$ 在 $(x_0,x_0)$ 有质量 $d^2$，核在那里取负无穷，故能量负无穷。另一方面，
$$
\log|(ax+b)-(ay+b)|=\log|a|+\log|x-y|
$$
在扩展实意义下也包括对角上的负无穷。两边积分并利用推前测度定义，总概率质量一，使常数项贡献 $\log|a|$。证毕。

原子消失并不保证对数能量有限，因为测度在越来越小区间上的聚集速度仍可能使对数奇性不可积。另一方向，若 $\nu$ 支撑在紧区间且有有界密度 $f$，记 $U_\nu(x)=\int\log|x-y|\,d\nu(y)$。对任意 $x$，
$$
\int_{|x-y|<1}-\log|x-y|\,f(y)\,dy
\le2\|f\|_\infty\int_0^1-\log t\,dt=2\|f\|_\infty.
$$
结合在任意紧 $x$ 区间上的对数上界，得 $U_\nu$ 在该区间有界；所以对任何紧支撑概率测度 $\mu$，$E(\mu,\nu)$ 是有限实数。

## 154.2　正则化和 Fourier 公式

对 $\varepsilon>0$，引入连续核
$$
k_\varepsilon(u)=\frac12\log(u^2+\varepsilon^2).
$$
它随 $\varepsilon\downarrow0$ 单调下降至 $\log|u|$；在紧区间及 $0<\varepsilon\le1$ 上有统一有限上界。因此对正测度的交互积分，可以用上界减去核后单调收敛得到
$$
\lim_{\varepsilon\downarrow0}E_\varepsilon(\mu,\nu)
=E(\mu,\nu),\qquad
E_\varepsilon(\mu,\nu)=\iint k_\varepsilon(x-y)\,d\mu(x)d\nu(y).
\tag{154.1}
$$

**引理 154.2（正则化对数核）。** 对 $u\in\mathbb R,\varepsilon>0$，
$$
k_\varepsilon(u)-\log\varepsilon
=\int_0^\infty e^{-\varepsilon r}\frac{1-\cos(ru)}{r}\,dr.
\tag{154.2}
$$

**证明。** 右侧在 $r=0$ 附近因 $1-\cos(ru)=O_u(r^2)$ 可积，且无穷端有指数衰减。对 $u$ 求导可在紧 $u$ 区间内交换积分与微分，因为导数积分核 $e^{-\varepsilon r}\sin(ru)$ 的绝对值不超过 $e^{-\varepsilon r}$，可积。其导数为
$$
\int_0^\infty e^{-\varepsilon r}\sin(ru)\,dr
=\operatorname{Im}\frac1{\varepsilon-iu}
=\frac{u}{\varepsilon^2+u^2}.
$$
这与 $k_\varepsilon'(u)$ 相等；两边在 $u=0$ 时均为零，故等式成立。证毕。

对紧支撑有限实符号测度 $\eta$，记 Fourier 变换为
$$
\widehat\eta(r)=\int e^{irx}\,d\eta(x).
$$
对于 $\varepsilon>0$，核在 $\eta$ 支撑的差集上有界，$E_\varepsilon(\eta,\eta)$ 是定义良好的有限实数。

**命题 154.3（零质量正则化负定性）。** 若 $\eta(\mathbb R)=0$，则
$$
E_\varepsilon(\eta,\eta)
=-\int_0^\infty e^{-\varepsilon r}\frac{|\widehat\eta(r)|^2}{r}\,dr
\le0.
\tag{154.3}
$$

**证明。** 在 (154.2) 中取 $u=x-y$ 并对有限实符号测度 $\eta\otimes\eta$ 积分。紧支撑保证 $|x-y|$ 统一有界，所以 $r$ 近零的核由常数乘 $r$ 控制；在无穷端，核由 $2e^{-\varepsilon r}/r$ 控制。对总变差测度应用 Fubini 定理可交换积分。因总质量为零，常数 $\log\varepsilon$ 以及 $1-\cos$ 中的一项均贡献零。另一方面
$$
\iint\cos(r(x-y))\,d\eta(x)d\eta(y)=|\widehat\eta(r)|^2,
$$
因为 $\eta$ 为实符号测度，两个指数因子积分互为共轭。由此得 (154.3)。证毕。

## 154.3　有限能量的差测度

**定理 154.4（严格负定性与交互能量有限性）。** 若紧支撑概率测度 $\mu,\nu$ 的能量均有限，则其交互能量 $E(\mu,\nu)$ 也有限。对 $\eta=\mu-\nu$，定义
$$
E(\eta,\eta)=E(\mu)+E(\nu)-2E(\mu,\nu).
$$
此时有
$$
E(\eta,\eta)=-\int_0^\infty\frac{|\widehat\eta(r)|^2}{r}\,dr
\le0,
\qquad E(\eta,\eta)=0\Longleftrightarrow\mu=\nu.
\tag{154.4}
$$

**证明。** $\eta$ 总质量为零，由 (154.3)，
$$
E_\varepsilon(\mu)+E_\varepsilon(\nu)-2E_\varepsilon(\mu,\nu)\le0.
$$
因 $E_\varepsilon(\mu)\ge E(\mu)$、$E_\varepsilon(\nu)\ge E(\nu)$，得到所有 $0<\varepsilon\le1$ 时
$$
E_\varepsilon(\mu,\nu)\ge\frac{E(\mu)+E(\nu)}2>-\infty.
$$
结合正测度的 (154.1) 和统一上界，得交互能量有限。于是差测度正则化双线性展开的各个积分都趋于有限实数，故 $E_\varepsilon(\eta,\eta)\to E(\eta,\eta)$。在 (154.3) 右侧，非负积分核随 $\varepsilon\downarrow0$ 单调增至 $|\widehat\eta(r)|^2/r$，单调收敛给出 (154.4) 的恒等式，且积分有限。

若能量等于零，则 $\widehat\eta(r)$ 在 $r>0$ 上几乎处处为零。由 Fourier 变换连续性（对有限测度用支配收敛），它在所有正数处均零；因为 $\eta$ 为实测度且总质量零，负实轴与零点亦为零。紧支撑保证可对 Fourier 变换逐阶微分，由所有导数在零处为零得到 $\int x^n\,d\eta(x)=0$ 对每个整数 $n\ge0$ 成立。取包含两个支撑的紧区间，多项式一致逼近连续函数，故 $\eta$ 对连续函数积分全零，从而 $\mu=\nu$。反向等测度时显然 $\eta=0$，能量为零。证毕。

负定性在这里限于总质量为零的差测度；任意单个概率测度的能量可随尺度增大而变为正数，不能把 (154.4) 用于总质量不为零的测度。

## 154.4　凹性与简单计算

**推论 154.5（严格凹性）。** 设 $\mu,\nu$ 为紧支撑有限能量概率测度，$0<\theta<1$。则混合 $\mu_\theta=(1-\theta)\mu+\theta\nu$ 能量有限，且
$$
E(\mu_\theta)\ge(1-\theta)E(\mu)+\theta E(\nu),
$$
等号当且仅当 $\mu=\nu$。

**证明。** 定理 154.4 使全部交互能量有限，因此可以对正则化能量二次型展开取极限，或直接展开有限积分。得到
$$
E(\mu_\theta)-(1-\theta)E(\mu)-\theta E(\nu)
=-\theta(1-\theta)E(\mu-\nu,\mu-\nu).
$$
由严格负定性即得所述结论。证毕。

例如取 $[0,1]$ 上的均匀分布 $\mathsf U$。其密度有界，所以能量有限，且
$$
E(\mathsf U)=2\int_0^1\int_0^x\log(x-y)\,dy\,dx
=2\int_0^1(x\log x-x)\,dx=-\frac32.
$$
在长度 $L>0$ 的任一区间上均匀分布，由命题 154.1 具有能量 $\log L-3/2$。

## 习题

[查看本章题解](SOLUTIONS.md#第一百五十四章)

<div data-mb-exercise="ch154-ex01">

**练习 154.1（正则化核的导数）。** 证明 $k_\varepsilon'(u)=u/(\varepsilon^2+u^2)$，并从 (154.2) 独立推出同一结果。

</div>

<div data-mb-exercise="ch154-ex02">

**练习 154.2（简单零质量测度）。** 取 $\eta=\delta_a-\delta_b$，其中 $a\ne b$，直接计算 $E_\varepsilon(\eta,\eta)$，并说明 $\varepsilon\downarrow0$ 后为什么不能得到有限能量差。

</div>

<div data-mb-exercise="ch154-ex03">

**练习 154.3（交互能量下界）。** 若 $E(\mu)=A,E(\nu)=B$ 为有限实数，证明 $E(\mu,\nu)\ge(A+B)/2$，并给出取等条件。

</div>

<div data-mb-exercise="ch154-ex04">

**练习 154.4（均匀分布的尺度）。** 对中心零、方差 $v>0$ 的均匀分布，计算其支撑区间和对数能量。

</div>

<div data-mb-exercise="ch154-ex05">

**练习 154.5（加线性势后的凹性）。** 对连续实函数 $V$，令 $J_V(\mu)=E(\mu)-\int V\,d\mu$，定义于紧支撑有限能量概率测度。证明 $J_V$ 严格凹，并说明为何在凸的约束集合内至多有一个有限能量最大化测度。

</div>
