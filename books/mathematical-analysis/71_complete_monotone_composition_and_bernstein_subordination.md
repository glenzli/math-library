# 第七十一章　完全单调函数、Bernstein 函数的复合与从属化

完全单调函数关于乘积及以严格正 Bernstein 函数为内层的复合具有闭性，Bernstein 函数自身也具有复合闭性。本章利用正测度表示及有限差分证明这些性质，并将标量复合对应到第70章的卷积半群，建立测度积分从属（subordination，又称从属化）公式。

## 71.1　完全单调函数的乘积与复合

设 $f,g$ 在 $(0,\infty)$ 完全单调，由 Leibniz 法则，

$$
(-1)^k(fg)^{(k)}
=\sum_{j=0}^k\binom kj\bigl((-1)^j f^{(j)}\bigr)
\bigl((-1)^{k-j}g^{(k-j)}\bigr)\ge0.
$$

所以乘积仍完全单调。正测度的 Laplace 表示与 Tonelli 定理亦可证明该性质，即使两表示测度本身总质量可能无穷，只要每个正参数下的 Laplace 积分有限。

再设 $f$ 在 $(0,\infty)$ 完全单调，$\psi$ 为 Bernstein 函数且 $\psi(t)>0$ 对 $t>0$ 成立。由第69章表示，有正测度 $\sigma$ 使

$$
f(\psi(t))=\int_{[0,\infty)}e^{-s\psi(t)}\,d\sigma(s).
$$

即使 $\sigma$ 总质量未必有限，右端对每个 $t>0$ 都有限，因为 $\psi(t)>0$。由第70章，当 $s\ge0$，$e^{-s\psi(t)}$ 作为 $t$ 的函数完全单调。于是对任意 $h>0,k\ge1$，

$$
\nabla_h^k[f(\psi(t))]
=\int\nabla_h^k[e^{-s\psi(t)}]\,d\sigma(s)\ge0.
$$

该交换只涉及有限项的积分，每一项在相应正参数有限，故有限差分与积分可以交换。又 $f\circ\psi$ 光滑，故除以 $h^k$ 后令 $h\downarrow0$ 得各阶交错导数非负，零阶亦非负。因此 $f\circ\psi$ 是完全单调函数。

由 Bernstein 表示的各项非负性，非零 Bernstein 函数在正轴上必严格为正：若在某个正点取零，则常数项、线性项和 $\int(1-e^{-ts})\,d\nu$ 全部为零，且被积核在 $s>0$ 时严格为正，因此其表示中的常数、线性系数及测度均为零，函数恒为零。所以当 $\psi$ 非零时自动有 $\psi(t)>0$。当 $\psi\equiv0$ 时，若要沿自然连续延拓定义复合，须另行要求 $f(0+)$ 有限，并定义 $f(0)=f(0+)$；可能为无穷的 $f(0+)$ 不能用作有限常值函数。

## 71.2　Bernstein 函数的复合闭性

设 $\phi,\psi$ 为 Bernstein 函数，均用 69.2 的有限连续极限延拓至零点。若 $\psi$ 非零，由上节可知，因为 $\phi'$ 完全单调，$\phi'\circ\psi$ 仍完全单调；又 $\psi'$ 完全单调，由乘积闭性可知

$$
(\phi\circ\psi)'(t)=(\phi'\circ\psi)(t)\psi'(t)
$$

完全单调。因 $\phi\circ\psi\ge0$，所以它也是 Bernstein 函数。若 $\psi\equiv0$，取 $\phi$ 在零点的连续延拓值 $\phi(0+)$，复合为非负常数，同样是 Bernstein 函数。

由定义直接可知 Bernstein 函数的非负线性组合也保持此类性质。例如，$\log(1+t)$ 与 $t^\alpha$（$0<\alpha\le1$）均为 Bernstein 函数，所以若 $\psi$ 是 Bernstein 函数，则 $\log(1+\psi)$ 和 $\psi^\alpha$ 也是 Bernstein 函数（恒零内层时相应函数恒零）。而 $(1+t)^{-\beta}$（$\beta>0$）完全单调，故 $(1+\psi(t))^{-\beta}$ 也完全单调（当 $\psi\equiv0$ 时该复合恒为一）。Bernstein 函数不具有任意代数运算下的闭性：例如恒等函数 $t\mapsto t$ 为 Bernstein 函数，但其自乘所得 $t^2$ 的二阶导数为正，不是 Bernstein 函数。

## 71.3　卷积半群的积分从属公式

对两个 Bernstein 函数 $\phi,\psi$，均取零点连续延拓，记第70章构造的有限正测度半群为 $(\mu_t^\phi)_{t\ge0}$、$(\mu_s^\psi)_{s\ge0}$，满足（$\lambda\ge0$）

$$
\int e^{-\lambda u}\,d\mu_t^\phi(u)=e^{-t\phi(\lambda)},\qquad
\int e^{-\lambda v}\,d\mu_s^\psi(v)=e^{-s\psi(\lambda)}.
$$

固定时间 $t\ge0$，对任意 Borel 集 $A\subset[0,\infty)$，定义

$$
\rho_t(A)=\int_{[0,\infty)}\mu_s^\psi(A)\,d\mu_t^\phi(s).
$$

首先验证被积函数的可测性：由时间弱连续性，$s\mapsto\int h\,d\mu_s^\psi$ 对每个有界连续 $h$ 连续。若 $A$ 为开集，其指标可由递增的有界连续函数逐点逼近，例如 $\min\{1,k\,\operatorname{dist}(x,A^c)\}$，全空间的情况取常数一。由单调收敛，$s\mapsto\mu_s^\psi(A)$ 可测。具有该可测性的集合类对取补集及可数不交并封闭（总质量 $\mu_s^\psi([0,\infty))=e^{-s\psi(0+)}$ 连续），且开集构成对有限交封闭且生成 Borel 集族的集合类，故此集合类为包含开集的 Dynkin 系统，由 $\pi$-$\lambda$ 定理，对所有 Borel 集均成立。故 $\rho_t$ 有定义。因为 $0\le\mu_s^\psi(A)\le\mu_s^\psi([0,\infty))\le1$，积分有限；对可数不交的 Borel 集，利用 $\mu_s^\psi$ 的可数可加性及单调收敛交换积分与非负项求和，得到 $\rho_t$ 的可数可加性。故 $\rho_t$ 是有限正测度，总质量至多 $\mu_t^\phi([0,\infty))$。

对非负简单函数先由定义得到积分换序，并用单调逼近推广至非负 Borel 函数（同时证明其内层积分关于 $s$ 可测）。应用于 $e^{-\lambda v}$（$\lambda\ge0$）得

$$
\begin{aligned}
\int e^{-\lambda v}\,d\rho_t(v)
&=\int_{[0,\infty)}\left[\int e^{-\lambda v}\,d\mu_s^\psi(v)\right]d\mu_t^\phi(s)\\
&=\int_{[0,\infty)}e^{-s\psi(\lambda)}\,d\mu_t^\phi(s)
=e^{-t\phi(\psi(\lambda))}.
\end{aligned}
$$

因此由复合 Bernstein 性质和有限 Laplace 表示唯一性，

$$
\mu_t^{\phi\circ\psi}(A)
=\int\mu_s^\psi(A)\,d\mu_t^\phi(s).
$$

这就是卷积测度半群的积分从属公式。该公式表示以外层函数对应的时间参数测度加权混合内层半群；该解释仅依赖测度半群，且无须预先构造随机过程。若任一函数在零点的常数项非零，测度可能不是概率测度，公式仍成立；复合半群的总质量由 $\exp(-t\phi(\psi(0+)))$ 给出（若 $\psi(0+)=0$ 则取外层的零点连续值）。

## 71.4　离散跳跃与 Gamma 时间测度的从属

令 $\phi(\lambda)=c(1-e^{-r\lambda})$、$\psi(\lambda)=b\lambda$，其中 $c,r>0$、$b\ge0$。外层的时间分布是 $\mu_t^\phi=e^{-tc}\sum_{k\ge0}(tc)^k\delta_{kr}/k!$，内层是 $\mu_s^\psi=\delta_{bs}$。从属公式将原离散原子位置 $kr$ 变为 $bkr$，即

$$
\mu_t^{\phi\circ\psi}=e^{-tc}\sum_{k\ge0}\frac{(tc)^k}{k!}\delta_{bkr}.
$$

直接取 Laplace 变换可核对 $\phi(\psi(\lambda))=c(1-e^{-rb\lambda})$。当 $b=0$ 时全部原子均位于零点，故得到 $\delta_0$。

另一例是 $\psi(\lambda)=\log(1+\lambda)$。对于 $t>0$，$\mu_t^\psi$ 具有 Gamma 密度

$$
d\mu_t^\psi(s)=\frac1{\Gamma(t)}s^{t-1}e^{-s}\,ds\quad(s>0),
$$

因为由 Gamma 积分其 Laplace 变换等于 $(1+\lambda)^{-t}=e^{-t\psi(\lambda)}$。若时间为零，则定义半群的零时间测度为 $\delta_0$；Gamma 测度的卷积关系对应形状参数相加，由 Laplace 变换唯一性得到。于是如果把任意 Bernstein 指数 $\psi$ 再复合外层 $\phi(\lambda)=\log(1+\lambda)$，复合指数在正时间 $t$ 对应的半群测度是原半群关于该 Gamma 时间测度的混合，而 Laplace 变换为 $(1+\psi(\lambda))^{-t}$。

## 71.5 习题

<div data-mb-exercise="ch71-ex01">

**习题 71.1（完全单调函数的复合判据）。** 通过有限差分和正测度表示证明：若 $f$ 完全单调、$\psi$ 是处处严格正的 Bernstein 函数，则 $f\circ\psi$ 完全单调。说明外层测度可能无限时为何仍可以交换有限差分和积分。

</div>

<div data-mb-exercise="ch71-ex02">

**习题 71.2（Bernstein 函数的复合闭性）。** 利用乘积与复合闭性证明两个 Bernstein 函数的复合仍为 Bernstein 函数。证明非零 Bernstein 函数在正轴总严格正，并给出 Bernstein 函数的乘积不保持此性质的例子。

</div>

<div data-mb-exercise="ch71-ex03">

**习题 71.3（分数幂复合的例子）。** 对 $0<\alpha<1$、$\beta>0$，说明 $\log(1+t^\alpha)$ 和 $(1+t^\alpha)^{-\beta}$ 分别具有何种完全单调性或 Bernstein 性质，并直接计算其一阶导数及符号加以核对。

</div>

<div data-mb-exercise="ch71-ex04">

**习题 71.4（从属公式及可测性）。** 从时间弱连续性证明 $s\mapsto\mu_s^\psi(A)$ 对任意 Borel 集可测，再独立推导从属公式的 Laplace 变换。强调何处需要非负测度及 Tonelli 型换序。

</div>

<div data-mb-exercise="ch71-ex05">

**习题 71.5（尺度变换的 Gamma 分布）。** 取 $\phi(\lambda)=\log(1+\lambda)$、$\psi(\lambda)=b\lambda$，$b>0$。利用 Gamma 时间混合与内层点质量，求 $\mu_t^{\phi\circ\psi}$ 的显式密度（$t>0$）及其 Laplace 变换。

</div>

[本章习题解答](SOLUTIONS.md#第七十一章)
