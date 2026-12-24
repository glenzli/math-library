# 第八十七章　Bernstein 的 Lévy 尾部正则变化与双端 Tauber 反演

前几章处理的是完全 Bernstein 函数的 Stieltjes 表示及其累积质量，上一章则直接由所有 Bernstein 函数的导数单调性得到渐近信息。一般 Bernstein 函数还有独立于完全性的 Lévy 测度表示，其中指数核和远端尾部之间存在另一条精确关系。本章将 Lévy 尾写成 Laplace 积分，并扩展第49章的紧化反演到任意端点，最终恢复尾概率的首项常数。

## 87.1 Lévy 尾的 Laplace 表达

设非零 Bernstein 函数的积分部分

$$
I(x)=\int_{(0,\infty)}(1-e^{-xs})d\nu(s),
\qquad
\int_{(0,\infty)}(1\wedge s)d\nu(s)<\infty,\quad \nu\ne0.
$$

实际函数为 $F(x)=a+bx+I(x)$，$a,b\ge0$。令 $N(t)=\nu((t,\infty))$，$t>0$ 是严格右尾。它有限且非增，在 $t\downarrow0$ 时允许无穷极限。利用

$$
1-e^{-xs}=\int_0^s x e^{-xt}dt
$$

及 Tonelli 得

$$
I(x)=x\int_0^\infty e^{-xt}N(t)dt
=\int_0^\infty e^{-u}N(u/x)du.
$$

这里可用严格尾，因为内积分端点 $t=s$ 对 Lebesgue 积分无影响。另记 $A(t)=\int_0^tN(v)dv$，则

$$
A(t)=\int( s\wedge t )d\nu(s)<\infty
$$

仍由 Tonelli；Lévy 积分条件使该式局部有限。故 $Z(x)=I(x)/x$ 是正测度 $dA=N(t)dt$ 的 Laplace 变换，在所有 $x>0$ 有限。

## 87.2 从尾部得到积分的正则变化

固定 $0<\alpha<1$。设 $N(t)$ 在某一端点最终正且以指数 $-\alpha$ 正则变化。令 $y=1/x$ 趋于同一端点，取 $0<\epsilon<1-\alpha$。由正则变化，足够接近相应端点时 $N(t/2)/N(t)\le2^{\alpha+\epsilon}$。若 $0<u<1$ 且 $y,yu$ 均处于有余量的有效尺度区，选 $j$ 使 $2^{-j-1}<u\le2^{-j}$。由非增性及二进迭代，

$$
N(yu)/N(y)\le N(y2^{-j-1})/N(y)
\le2^{(j+1)(\alpha+\epsilon)}
\le2^{\alpha+\epsilon}u^{-\alpha-\epsilon}.
$$

对 $u\ge1$ 无须迭代，非增性直接给 $N(yu)/N(y)\le1$。在零端 $y$ 足够小，所有 $u<1$ 的尺度均有效；在无穷端固定充分大的 $T$，对 $yu\ge T$ 可用该估计（将有效阈值取得比 $T$ 小一倍，以便多作一步二进迭代）。

所以 $\int e^{-u}N(yu)/N(y)du$ 中有效尺度部分由近零处的 $Cu^{-\alpha-\epsilon}$ 和无穷处的 $e^{-u}$ 控制，可积。无穷端的例外区域 $yu<T$ 则

$$
\int_0^{T/y}e^{-u}\frac{N(yu)}{N(y)}du\le\frac{A(T)}{yN(y)}\to0.
$$

这里 $yN(y)$ 具有严格正指数 $1-\alpha$，且趋无穷：从 $N(2t)/N(t)\ge2^{-\alpha-\epsilon}$ 的迭代与单调性即可给 $N(y)\ge C y^{-\alpha-\epsilon}$ 对充分大 $y$ 成立。因此支配收敛得

$$
\boxed{I(x)\sim\Gamma(1-\alpha)N(1/x).}
$$

所以 $I$ 于互换后的端点具有指数 $\alpha$。这是 Lévy 尾而非 Stieltjes 累积质量的比例常数。

## 87.3 Laplace 累积反演的两个端点

我们需要第49章的紧化证明在另一个端点也成立。一般地，假设 $A(t)$ 是 $[0,\infty)$ 上局部有限正测度的累积质量，$Z(x)=\int e^{-xt}dA(t)$ 有限且严格正。假设 $H(y)=Z(1/y)$ 在零端或无穷端以指数 $\gamma>0$ 正则变化。

把 $dA$ 按 $t=ys$ 缩放、除以 $H(y)$ 得测度 $\theta_y$，再乘 $e^{-s}$ 将其变成概率，推到 $v=e^{-s}\in[0,1]$ 得概率 $\tau_y$。对每个非负整数 $k$，

$$
\int v^k d\tau_y(v)
=\frac{Z((k+1)/y)}{Z(1/y)}
=\frac{H(y/(k+1))}{H(y)}
\longrightarrow(k+1)^{-\gamma}.
$$

这一计算对两端完全相同。候选极限取缩放原测度 $\theta_*(ds)=s^{\gamma-1}ds/\Gamma(\gamma)$，再按同样的指数权与坐标变换得到 $\tau_*$。Gamma 积分给它的所有矩正是上述极限（含零阶矩一）。多项式在 $[0,1]$ 上一致稠密，且各 $\tau_y,\tau_*$ 总质量为一，所以对所有连续函数的积分趋于确定极限，即 $\tau_y\Rightarrow\tau_*$。

最后恢复累积质量，

$$
\frac{A(y)}{H(y)}=\int_{[0,1]}\frac{\mathbf1_{[e^{-1},1]}(v)}{v}d\tau_y(v).
$$

在 $v=0$ 处定义积分函数为零。它有界、仅在 $v=e^{-1}$ 不连续，而 $\tau_*$ 在该点无原子。由弱收敛的相应测试函数结论（或连续斜坡夹逼）得极限为

$$
\theta_*([0,1])=\frac1{\Gamma(\gamma)}\int_0^1 s^{\gamma-1}ds
=\frac1{\Gamma(1+\gamma)}.
$$

所以两端均有 $A(y)\sim H(y)/\Gamma(1+\gamma)$。注意这里直接从变换假设得到累积量渐近，不需要事先假定累积量的正则变化。$\gamma>0$ 是下面应用所需范围，本证明并未诉诸某一方向的传统约定。

## 87.4 Tauber 方向与完整等价

回到 Lévy 表示，假设 $I(x)$ 在某端点以指数 $\alpha\in(0,1)$ 正则变化。则 $H(y)=Z(1/y)=yI(1/y)$ 在互换后端点以指数 $\gamma=1-\alpha>0$ 正则变化。应用 87.3 得

$$
A(y)\sim\frac{y I(1/y)}{\Gamma(2-\alpha)}.
$$

于是 $A$ 正则变化指数 $1-\alpha$。尽管其导数 $N$ 可能不连续，$N$ 非增足以给每一点的差商夹逼：对 $\lambda>1$，

$$
\frac{A(\lambda y)-A(y)}{(\lambda-1)y}\le N(y)
\le\frac{A(y)-A(y/\lambda)}{(1-1/\lambda)y}.
$$

因为这两个区间中的 $N(t)$ 分别至多或至少为 $N(y)$，不依赖于 $N$ 何时有跳跃。由第86章同样的夹逼过程（除以 $A(y)/y$，取端点极限，再令 $\lambda\downarrow1$），得到 $yN(y)/A(y)\to1-\alpha$。所以

$$
\boxed{N(y)\sim\frac{I(1/y)}{\Gamma(1-\alpha)}.}
$$

因此 $N$ 在互换后端点最终正，正则变化指数 $-\alpha$。联合 87.2，证明一般 Bernstein 积分部分的内部指数与 Lévy 尾相反方向的负指数正则变化完全等价。

若目标为全部 $F(x)$，需排除边界贡献：在无穷端 $F$ 指数 $\alpha\in(0,1)$ 给 $F\to\infty$、$F/x\to0$，因 $b x\le F$ 必 $b=0$，且 $I\sim F$；在零端给 $F\to0$、$x/F\to0$，因 $a\le F$ 必 $a=0$，也有 $I\sim F$。这些增长比较来自固定倍数二进迭代及单调性（与第82章相同）。反过来若 $I$ 指数 $\alpha$ 并且相应的 $b=0$（无穷端）或 $a=0$（零端），则另一项可忽略，$F\sim I$。

例如 $\nu(ds)=\alpha s^{-1-\alpha}ds$，则 $N(t)=t^{-\alpha}$，Lévy 条件由 $0<\alpha<1$ 保证。经尾核计算直接得 $I(x)=x^\alpha\Gamma(1-\alpha)$。此例验证两个方向的比例常数恰好互反。

## 87.5 习题

<div data-mb-exercise="ch87-ex01">

证明 Lévy 条件保证尾部有限、$A(t)=\int_0^tN(v)dv$ 局部有限，并推导 $I(x)$ 的尾核表示及 $Z(x)=I(x)/x$ 的 Laplace 形式。

</div>

<div data-mb-exercise="ch87-ex02">

证明从负指数正则变化的尾到积分的两个端点 Abel 公式，核对无穷端的小尺度余项。

</div>

<div data-mb-exercise="ch87-ex03">

证明 87.3 对两端均成立的紧化 Laplace Tauber 反演，包括候选极限的矩和最后累积恢复常数。

</div>

<div data-mb-exercise="ch87-ex04">

由积分部分正指数增长导出 Lévy 尾的精确首项，解释分布尾可能有跳跃时如何用单调差商代替导数。

</div>

<div data-mb-exercise="ch87-ex05">

对密度 $\alpha s^{-1-\alpha}$ 求 $N,A,I$ 并验证两个方向的常数。若整体 Bernstein 函数在无穷端或零端指数介于零与一之间，分别说明常数项与漂移项的处理。

</div>

[本章习题解答](SOLUTIONS.md#第八十七章)
