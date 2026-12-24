# 第六十七章　阈值最优选取与向量测度的支撑函数

上一章的凸值域定理告诉我们，多个积分读数组成的向量可以通过真正的可测子集实现。但当目标是最大化某个读数，并且选取的物质总量受到约束时，还需要一种可计算的选取方式。对于单个标量读数，最优方式是优先保留超过某个阈值的部分，再在恰等于阈值的水平集上补足质量。这一原理通常称为 bathtub principle（浴缸原理）。它还可以用来确定有限维向量测度值域在各个方向的支撑值。

## 67.1 固定质量的松弛选取问题

设 $(\Omega,\mathcal A,\mu)$ 是有限测度空间，$M=\mu(\Omega)>0$，实函数 $f\in L^1(\mu)$。对 $0\le\alpha\le M$ 定义

$$
S_f(\alpha)=\sup\left\{\int\theta f\,d\mu:
0\le\theta\le1,\ \int\theta\,d\mu=\alpha\right\}.
$$

允许 $0$ 与 $1$ 之间的权重，是为了在有原子的空间上也能准确满足质量约束。约束集非空（常权重 $\alpha/M$ 即可），目标泛函绝对值不超过 $\|f\|_1$。端点 $\alpha=0,M$ 分别强制 $\theta=0,1$ 几乎处处，所以 $S_f(0)=0$、$S_f(M)=\int f\,d\mu$。

对 $0<\alpha<M$，记 $A(t)=\mu(f>t)$。它非增、右连续，并有 $A(t)\to0$ 当 $t\to+\infty$、$A(t)\to M$ 当 $t\to-\infty$，因为 $f$ 几乎处处有限。令 $a=\inf\{t:A(t)\le\alpha\}$，则 $a$ 有限。对 $t>a$ 有 $A(t)\le\alpha$，对 $t<a$ 有 $A(t)>\alpha$。右连续性以及从下方趋近阈值时的集合连续性给出

$$
\mu(f>a)\le\alpha\le\mu(f\ge a).
$$

如果 $\mu(f=a)>0$，令 $\beta=(\alpha-\mu(f>a))/\mu(f=a)\in[0,1]$；若等值集测度为零则令 $\beta=0$。定义 $\theta_*=\mathbf1_{\{f>a\}}+\beta\mathbf1_{\{f=a\}}$。其质量恰为 $\alpha$。

## 67.2 阈值最优性与等号结构

对任意可行的 $\theta$，由于 $\theta_*-\theta$ 在 $f>a$ 时非负、在 $f<a$ 时非正，在 $f=a$ 时不影响乘积，得到

$$
\int(\theta_*-\theta)f\,d\mu
=\int(\theta_*-\theta)(f-a)\,d\mu\ge0.
$$

第一步使用两权重具有相同质量；第二步由逐点非负性得到。因此 $\theta_*$ 达到上确界，并且

$$
S_f(\alpha)=a\alpha+\int(f-a)_+\,d\mu.
$$

这里 $(s)_+=\max(s,0)$。等号判据也由同一个非负被积函数得到：任意可行 $\theta$ 最优，当且仅当 $\theta=1$ 在 $\{f>a\}$ 上几乎处处成立，$\theta=0$ 在 $\{f<a\}$ 上几乎处处成立；等值集上的权重可以任意，只要保持总质量。如果 $\mu(f=a)=0$，最优权重几乎处处唯一。若 $\mu$ 无原子，利用第65章的精确分割，在 $\{f=a\}$ 选取测度为 $\alpha-\mu(f>a)$ 的子集 $E_0$，则 $E=\{f>a\}\cup E_0$ 质量为 $\alpha$ 并达到最优。因此在无原子空间中，松弛权重不必作为最终的选取方式。

对任意其他实数 $t$ 和可行权重，$\theta(f-t)\le(f-t)_+$，所以 $\int\theta f\le t\alpha+\int(f-t)_+$。阈值给出等号，得到对偶最小化公式

$$
S_f(\alpha)=\inf_{t\in\mathbb R}
\left(t\alpha+\int(f-t)_+\,d\mu\right),\qquad0<\alpha<M.
$$

最优阈值并不必唯一：当某段数值区间没有函数值而质量恰好落在间隙位置，区间内每个阈值都可以给出同一个选取集合。但是只要某个阈值的等值集无质量，上面的选取权重就是唯一的。

## 67.3 向量测度值域与支撑函数

设 $\mu$ 有限无原子，$f=(f_1,\ldots,f_m)\in L^1(\mu;\mathbb R^m)$，令 $R=\{\int_E f\,d\mu:E\in\mathcal A\}$。由第66章，$R$ 紧凸。对 $v\in\mathbb R^m$，其支撑函数为

$$
h_R(v)=\sup_{y\in R} v\cdot y=\int(v\cdot f)_+\,d\mu.
$$

理由是 $v\cdot\int_E f=\int_E v\cdot f$，它在选取 $\{v\cdot f>0\}$ 时达到最大，而其他选取至多达到这个正部积分。补集给出对称关系 $y\mapsto F-y$（$F=\int_\Omega f$）：如果 $y\in R$，则 $F-y\in R$。因此中心为 $F/2$ 的平移集合 $R-F/2$ 关于原点对称，支撑函数为

$$
h_{R-F/2}(v)=\frac12\int|v\cdot f|\,d\mu.
$$

进一步令 $R_\alpha=\{\int_E f\,d\mu:\mu(E)=\alpha\}$。将常函数一添加到向量密度中，由上一章 Lyapunov 定理，带有质量坐标的联合值域紧凸，切取质量坐标 $\alpha$ 再投影，得到 $R_\alpha$ 仍为非空紧凸集。由 67.2 的最优指标选取，

$$
h_{R_\alpha}(v)=S_{v\cdot f}(\alpha).
$$

一个非空紧凸集可由支撑函数唯一确定，即 $R_\alpha=\{y:v\cdot y\le h_{R_\alpha}(v)\text{ 对每个 }v\}$。为说明反向，对不属于该集合的点，紧性给出到集合的最短点 $y_0$；沿任意 $y-y_0$ 的可行线段求平方距离的单侧导数，得 $v\cdot(y-y_0)\le0$ 其中 $v=y_{\mathrm{out}}-y_0$，故 $v\cdot y_{\mathrm{out}}>h_{R_\alpha}(v)$。这说明所有方向的标量阈值问题足以恢复这个有限维凸值域。

## 67.4 区间中固定长度的矩

取 $\Omega=[0,1]$、Lebesgue 测度，密度为 $f(x)=x$。当 $\alpha\in[0,1]$ 时，大值优先的区间为 $E=[1-\alpha,1]$，其最大积分为

$$
S_f(\alpha)=\int_{1-\alpha}^1x\,dx=\alpha-\alpha^2/2.
$$

最小积分则由 $-\!f$ 的阈值选取得到，在 $[0,\alpha]$ 上达到，为 $\alpha^2/2$。所以对所有长度为 $\alpha$ 的可测集，其一阶矩的确切可取范围为 $[\alpha^2/2,\alpha-\alpha^2/2]$，中间值由凸值域性质保证。也可显式验证：把长度为 $\alpha$ 的区间从左移到右，令 $E=[b,b+\alpha]$（$0\le b\le1-\alpha$），则 $\int_E x\,dx=\alpha b+\alpha^2/2$ 连续遍历整个范围。

## 67.5 习题

<div data-mb-exercise="ch67-ex01">

对有限测度空间中的实可积函数 $f$ 与 $0<\alpha<M$，证明存在阈值 $a$ 使 $\mu(f>a)\le\alpha\le\mu(f\ge a)$。说明有原子时为什么仍可构造松弛权重。

</div>

<div data-mb-exercise="ch67-ex02">

从权重差与 $f-a$ 的符号证明阈值最优性，并写出所有最优解的判据。若 $\mu$ 无原子，构造一个最优指标函数。

</div>

<div data-mb-exercise="ch67-ex03">

在三个原子组成的概率空间上，三原子概率分别为 $1/2,1/3,1/6$，函数值依次为 $3,1,-1$。求 $\alpha=2/3$ 时的最优松弛权重及 $S_f(\alpha)$，并比较可行指标函数的最优值。

</div>

<div data-mb-exercise="ch67-ex04">

证明 $R=\{\int_E f\}$ 的支撑函数以及中心对称平移后的支撑函数表达式，并说明在无原子假设下如何由支撑函数恢复 $R$。

</div>

<div data-mb-exercise="ch67-ex05">

在 $[0,1]$ 上固定测度 $\alpha=1/3$，求 $\int_E x^2\,dx$ 的精确最大值、最小值，并证明中间每个值都能达到。

</div>

[本章习题解答](SOLUTIONS.md#第六十七章)
