# 第六十七章　浴缸原理与向量测度的支撑函数

在固定测度约束下最大化标量可积函数在可测子集上的积分，是一个变分问题。浴缸原理（bathtub principle）给出对应松弛问题的最优阈值：应选取函数值严格超过阈值的超水平集，并在相应水平集上选取适当权重以满足剩余积分约束；若测度无原子，则可进一步选取该水平集的可测子集实现最优值。该原理亦可用于计算带有测度约束的有限维向量测度值域的支撑函数。

## 67.1 固定积分约束下的松弛变分问题

设 $(\Omega,\mathcal A,\mu)$ 是有限测度空间，$M=\mu(\Omega)>0$，实函数 $f\in L^1(\mu)$。对 $0\le\alpha\le M$ 定义下列上确界，其中权重 $\theta$ 均为可测函数

$$
S_f(\alpha)=\sup\left\{\int\theta f\,d\mu:
0\le\theta\le1,\ \int\theta\,d\mu=\alpha\right\}.
$$

允许 $0$ 与 $1$ 之间的权重，可保证即使在有原子的空间上，指定的积分约束也可实现。约束集非空（常权重 $\alpha/M$ 即可），目标泛函绝对值不超过 $\|f\|_1$。端点 $\alpha=0,M$ 分别蕴含 $\theta=0,1$ 几乎处处，所以 $S_f(0)=0$、$S_f(M)=\int f\,d\mu$。

对 $0<\alpha<M$，记 $A(t)=\mu(f>t)$。它非增、右连续，且有 $A(t)\to0$ 当 $t\to+\infty$、$A(t)\to M$ 当 $t\to-\infty$，因为 $f$ 几乎处处有限。令 $a=\inf\{t:A(t)\le\alpha\}$，则 $a$ 有限。对 $t>a$ 有 $A(t)\le\alpha$，对 $t<a$ 有 $A(t)>\alpha$。令 $t\downarrow a$ 时集合 $\{f>t\}$ 递增至 $\{f>a\}$，令 $t\uparrow a$ 时这些集合递减至 $\{f\ge a\}$（测度有限），由测度连续性可得

$$
\mu(f>a)\le\alpha\le\mu(f\ge a).
$$

如果 $\mu(f=a)>0$，令 $\beta=(\alpha-\mu(f>a))/\mu(f=a)\in[0,1]$；若水平集测度为零则令 $\beta=0$。定义 $\theta_*=\mathbf1_{\{f>a\}}+\beta\mathbf1_{\{f=a\}}$。其积分等于 $\alpha$。

## 67.2 浴缸原理与最优解的刻画

对任意可行的 $\theta$，由于 $\theta_*-\theta$ 在 $f>a$ 时非负、在 $f<a$ 时非正，在 $f=a$ 处乘以相应函数差为零，得到

$$
\int(\theta_*-\theta)f\,d\mu
=\int(\theta_*-\theta)(f-a)\,d\mu\ge0.
$$

第一个等式由两个权重的积分相同得到，第二个不等式由被积函数非负得到。因此 $\theta_*$ 达到上确界，并且

$$
S_f(\alpha)=a\alpha+\int(f-a)_+\,d\mu.
$$

这里 $(s)_+=\max(s,0)$。等号判据也由上述非负被积函数得到：任意可行 $\theta$ 最优，当且仅当 $\theta=1$ 在 $\{f>a\}$ 上几乎处处成立，$\theta=0$ 在 $\{f<a\}$ 上几乎处处成立；水平集上的权重只需满足总积分约束。如果 $\mu(f=a)=0$，最优权重几乎处处唯一。若 $\mu$ 无原子，应用第65章的精确分割，在 $\{f=a\}$ 选取测度为 $\alpha-\mu(f>a)$ 的子集 $E_0$，则 $E=\{f>a\}\cup E_0$ 测度为 $\alpha$ 并达到最优。因此在无原子空间中，存在达到松弛问题最优值的可测集指标函数。

对任意实数 $t$ 和可行权重，$\theta(f-t)\le(f-t)_+$，所以 $\int\theta f\le t\alpha+\int(f-t)_+$。所构造的阈值使该上界达到，得到对偶最小化公式

$$
S_f(\alpha)=\inf_{t\in\mathbb R}
\left(t\alpha+\int(f-t)_+\,d\mu\right),\qquad0<\alpha<M.
$$

最优阈值未必唯一：例如函数在某个数值区间内几乎处处不取值，而指定测度恰与该区间上方的超水平集测度相同，区间内每个阈值都可以对应同一最优集合（模零测集）。但是只要某个最优阈值的水平集测度为零，最优权重几乎处处唯一。

## 67.3 向量测度值域与支撑函数

设 $\mu$ 有限无原子，$f=(f_1,\ldots,f_m)\in L^1(\mu;\mathbb R^m)$，令 $R=\{\int_E f\,d\mu:E\in\mathcal A\}$。由第66章，$R$ 紧凸。对 $v\in\mathbb R^m$，其支撑函数为

$$
h_R(v)=\sup_{y\in R} v\cdot y=\int(v\cdot f)_+\,d\mu.
$$

理由是 $v\cdot\int_E f=\int_E v\cdot f$，该积分在选取 $\{v\cdot f>0\}$ 时达到最大，而其他可测集合上的积分至多为这个正部积分。取集合的补集得到对称关系 $y\mapsto F-y$（$F=\int_\Omega f$）：如果 $y\in R$，则 $F-y\in R$。因此中心为 $F/2$ 的平移集合 $R-F/2$ 关于原点对称，支撑函数为

$$
h_{R-F/2}(v)=\frac12\int|v\cdot f|\,d\mu.
$$

对 $0\le\alpha\le\mu(\Omega)$，进一步令 $R_\alpha=\{\int_E f\,d\mu:\mu(E)=\alpha\}$。将常值函数一作为向量密度的附加坐标，由上一章 Lyapunov 定理，包含测度坐标的联合值域紧凸，取测度坐标等于 $\alpha$ 的闭截面（由第65章精确分割定理非空）并作投影，得到 $R_\alpha$ 仍为非空紧凸集。由 67.2 的最优指标选取，

$$
h_{R_\alpha}(v)=S_{v\cdot f}(\alpha).
$$

一个非空紧凸集可由支撑函数唯一确定，即 $R_\alpha=\{y:v\cdot y\le h_{R_\alpha}(v)\text{ 对每个 }v\}$。为证明反向包含，对任意 $y_{\mathrm{out}}\notin R_\alpha$，紧性给出 $R_\alpha$ 中到该点距离最小的 $y_0$；沿方向 $y-y_0$ 的线段计算平方距离的单侧导数，得 $v\cdot(y-y_0)\le0$ 其中 $v=y_{\mathrm{out}}-y_0$，故 $v\cdot y_{\mathrm{out}}>h_{R_\alpha}(v)$。各个方向上的支撑函数共同确定该有限维凸值域。

## 67.4 固定测度集合的一阶矩取值范围

取 $\Omega=[0,1]$、Lebesgue 测度，密度为 $f(x)=x$。当 $\alpha\in[0,1]$ 时，达到最大值的区间为 $E=[1-\alpha,1]$，其最大积分为

$$
S_f(\alpha)=\int_{1-\alpha}^1x\,dx=\alpha-\alpha^2/2.
$$

最小积分则由 $-\!f$ 的阈值选取得到，在 $[0,\alpha]$ 上达到，为 $\alpha^2/2$。所以对所有长度为 $\alpha$ 的可测集，其一阶矩的取值集合为 $[\alpha^2/2,\alpha-\alpha^2/2]$，中间值由凸值域性质保证。也可显式验证：对长度为 $\alpha$ 的平移区间，令 $E=[b,b+\alpha]$（$0\le b\le1-\alpha$），则 $\int_E x\,dx=\alpha b+\alpha^2/2$ 连续取遍整个范围。

## 67.5 习题

<div data-mb-exercise="ch67-ex01">

对有限测度空间中的实可积函数 $f$ 与 $0<\alpha<M$，证明存在阈值 $a$ 使 $\mu(f>a)\le\alpha\le\mu(f\ge a)$。说明有原子时为什么仍可构造松弛权重。

</div>

<div data-mb-exercise="ch67-ex02">

利用权重差与 $f-a$ 的符号证明阈值最优性，并写出所有最优解的判据。若 $\mu$ 无原子，构造一个最优指标函数。

</div>

<div data-mb-exercise="ch67-ex03">

在三个原子组成的概率空间上，各原子的概率依次为 $1/2,1/3,1/6$，函数值依次为 $3,1,-1$。求 $\alpha=2/3$ 时的最优松弛权重及 $S_f(\alpha)$，并比较指标函数约束下的最优值。

</div>

<div data-mb-exercise="ch67-ex04">

证明 $R=\{\int_E f\}$ 的支撑函数以及中心对称平移后的支撑函数表达式，并说明在无原子假设下如何由支撑函数确定 $R$。

</div>

<div data-mb-exercise="ch67-ex05">

在 $[0,1]$ 上固定测度 $\alpha=1/3$，求 $\int_E x^2\,dx$ 的精确最大值、最小值，并证明中间每个值都能达到。

</div>

[本章习题解答](SOLUTIONS.md#第六十七章)
