# 第七十一章　完全单调函数的复合与 Bernstein 半群的积分从属

完全单调函数与 Bernstein 函数在各自的积分表示中看起来是两类不同事物，但它们在复合运算下存在稳定关系：一个完全单调函数如果取一个 Bernstein 函数作为新自变量，通常仍然保持完全单调；两个 Bernstein 函数进行复合，也保持 Bernstein 性质。这些关系不需要逐阶手工计算复杂的复合导数。借助上一章的卷积半群，我们还可以把标量函数复合翻译为对一族正测度作混合，得到精确的 Laplace 表示，这就是从属（subordination）的基本机制。

## 71.1 完全单调函数的乘积及复合

设 $f,g$ 在 $(0,\infty)$ 完全单调，由 Leibniz 法则，

$$
(-1)^k(fg)^{(k)}
=\sum_{j=0}^k\binom kj\bigl((-1)^j f^{(j)}\bigr)
\bigl((-1)^{k-j}g^{(k-j)}\bigr)\ge0.
$$

所以乘积仍完全单调。也可从正测度的 Laplace 表示及 Tonelli 理解此性质，即使两表示测度本身总质量可能无穷，只要每个正参数下的 Laplace 积分有限。

再设 $f$ 在 $(0,\infty)$ 完全单调，$\psi$ 为 Bernstein 函数且 $\psi(t)>0$ 对 $t>0$ 成立。由第69章表示，有正测度 $\sigma$ 使

$$
f(\psi(t))=\int_{[0,\infty)}e^{-s\psi(t)}\,d\sigma(s).
$$

尽管 $\sigma$ 未必有限，右端对每个 $t>0$ 都有限，因为 $\psi(t)>0$。由第70章，当 $s\ge0$，$e^{-s\psi(t)}$ 作为 $t$ 的函数完全单调。于是对任意 $h>0,k\ge1$，

$$
\nabla_h^k[f(\psi(t))]
=\int\nabla_h^k[e^{-s\psi(t)}]\,d\sigma(s)\ge0.
$$

该交换只涉及有限项的积分，每一项在相应正参数有限，因此合法。又 $f\circ\psi$ 光滑，故除以 $h^k$ 后令 $h\downarrow0$ 得各阶交错导数非负，零阶亦非负。因此 $f\circ\psi$ 是完全单调函数。

由 Bernstein 表示的非负性，非零 Bernstein 函数通常不需要额外检查严格正性：若在某个正点取零，则常数项、线性项和 $\int(1-e^{-ts})\,d\nu$ 全部为零，且被积核在 $s>0$ 严格正，因此其表示参数全为零，函数恒为零。所以当 $\psi$ 非零时自动有 $\psi(t)>0$。若 $\psi\equiv0$，须另外检验外层函数 $f$ 是否在零点有有限定义；不能将可能发散的 $f(0+)$ 当作普通实常数。

## 71.2 Bernstein 函数的复合闭性

设 $\phi,\psi$ 为 Bernstein 函数。若 $\psi$ 非零，由上节且 $\phi'$ 完全单调，$\phi'\circ\psi$ 仍完全单调；又 $\psi'$ 完全单调，利用乘积性质，得到

$$
(\phi\circ\psi)'(t)=(\phi'\circ\psi)(t)\psi'(t)
$$

完全单调。因 $\phi\circ\psi\ge0$，所以它也是 Bernstein 函数。若 $\psi\equiv0$，取 $\phi$ 在零点的连续延拓值 $\phi(0+)$，复合为非负常数，同样是 Bernstein 函数。

从定义直接得到 Bernstein 函数的非负线性组合也保持此类性质。举例，$\log(1+t)$ 与 $t^\alpha$（$0<\alpha\le1$）均为 Bernstein 函数，所以若 $\psi$ 是 Bernstein 函数，则 $\log(1+\psi)$ 和 $\psi^\alpha$ 也是 Bernstein 函数（在恒零情形时相应值均为零）。而 $(1+t)^{-\beta}$（$\beta>0$）完全单调，故 $(1+\psi(t))^{-\beta}$ 也完全单调。这些闭性不是任意函数运算的代数性质：例如 $t$ 自己是 Bernstein 函数，但两者相乘所得 $t^2$ 的二阶导数为正，不是 Bernstein 函数。

## 71.3 从属的测度形式

对两个 Bernstein 函数 $\phi,\psi$，记第70章构造的有限正测度半群为 $(\mu_t^\phi)_{t\ge0}$、$(\mu_s^\psi)_{s\ge0}$，满足

$$
\int e^{-\lambda u}\,d\mu_t^\phi(u)=e^{-t\phi(\lambda)},\qquad
\int e^{-\lambda v}\,d\mu_s^\psi(v)=e^{-s\psi(\lambda)}.
$$

取时间 $t\ge0$，对任意 Borel 集 $A\subset[0,\infty)$，定义

$$
\rho_t(A)=\int_{[0,\infty)}\mu_s^\psi(A)\,d\mu_t^\phi(s).
$$

先说明这个定义有意义：由时间弱连续性，$s\mapsto\int h\,d\mu_s^\psi$ 对每个有界连续 $h$ 连续。若 $A$ 为开集，其指标可由递增的有界连续函数逐点逼近，例如 $\min\{1,k\,\operatorname{dist}(x,A^c)\}$，全空间的情况取常数一。由单调收敛，$s\mapsto\mu_s^\psi(A)$ 可测。进一步，这个可测性条件在取补集及可数互不相交并时保持（总质量 $\mu_s^\psi([0,\infty))=e^{-s\psi(0+)}$ 连续），且开集形成生成 Borel 集的交稳定族，所以由单调类或 $\pi$-$\lambda$ 定理，对所有 Borel 集均成立。故 $\rho_t$ 有定义；由测度的可数可加性及单调收敛，$\rho_t$ 也是有限正测度，其质量至多 $\mu_t^\phi([0,\infty))$。

Tonelli 型换序（先对非负简单函数，再单调逼近）给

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

这就是卷积测度半群的积分从属公式。它可以理解为先由外层函数给出时间尺度 $s$ 的分布，再用这个尺度混合内层半群；这个理解不需要事先构造两个独立随机过程。若任一函数在零点的常数项非零，测度可能不是概率测度，公式仍成立；复合半群的总质量由 $\exp(-t\phi(\psi(0+)))$ 给出（若 $\psi(0+)=0$ 则取外层的零点连续值）。

## 71.4 两个具体的复合

令 $\phi(\lambda)=c(1-e^{-r\lambda})$、$\psi(\lambda)=b\lambda$，其中 $c,r>0$、$b\ge0$。外层的时间分布是 $\mu_t^\phi=e^{-tc}\sum_{k\ge0}(tc)^k\delta_{kr}/k!$，内层是 $\mu_s^\psi=\delta_{bs}$。从属公式将原来的离散跳跃位置 $kr$ 变为 $bkr$，即

$$
\mu_t^{\phi\circ\psi}=e^{-tc}\sum_{k\ge0}\frac{(tc)^k}{k!}\delta_{bkr}.
$$

直接取 Laplace 变换可核对 $\phi(\psi(\lambda))=c(1-e^{-rb\lambda})$。当 $b=0$ 时所有原子重合于零，故得到 $\delta_0$。

另一例是 $\psi(\lambda)=\log(1+\lambda)$。对于 $t>0$，$\mu_t^\psi$ 具有 Gamma 密度

$$
d\mu_t^\psi(s)=\frac1{\Gamma(t)}s^{t-1}e^{-s}\,ds\quad(s>0),
$$

因为由 Gamma 积分其 Laplace 变换等于 $(1+\lambda)^{-t}=e^{-t\psi(\lambda)}$。若时间为零，则以 $\delta_0$ 补足半群；卷积相加的 Gamma 形状参数由 Laplace 唯一性立即得到。于是如果把任意 Bernstein 指数 $\psi$ 再复合外层 $\phi(\lambda)=\log(1+\lambda)$，新的指数半群在正时间 $t$ 是原半群关于这一 Gamma 时间尺度分布的混合，而 Laplace 变换为 $(1+\psi(\lambda))^{-t}$。

## 71.5 习题

<div data-mb-exercise="ch71-ex01">

通过有限差分和正测度表示证明：若 $f$ 完全单调、$\psi$ 是处处严格正的 Bernstein 函数，则 $f\circ\psi$ 完全单调。说明外层测度可能无限时为何仍可以交换有限差分和积分。

</div>

<div data-mb-exercise="ch71-ex02">

利用乘积与复合闭性证明两个 Bernstein 函数的复合仍为 Bernstein 函数。证明非零 Bernstein 函数在正轴总严格正，并给出 Bernstein 函数的乘积不保持此性质的例子。

</div>

<div data-mb-exercise="ch71-ex03">

对 $0<\alpha<1$、$\beta>0$，说明 $\log(1+t^\alpha)$ 和 $(1+t^\alpha)^{-\beta}$ 分别属于哪类函数，并直接计算其一阶导数及符号以作核对。

</div>

<div data-mb-exercise="ch71-ex04">

从时间弱连续性证明 $s\mapsto\mu_s^\psi(A)$ 对任意 Borel 集可测，再独立推导从属公式的 Laplace 变换。强调何处需要非负测度及 Tonelli 型换序。

</div>

<div data-mb-exercise="ch71-ex05">

取 $\phi(\lambda)=\log(1+\lambda)$、$\psi(\lambda)=b\lambda$，$b>0$。利用 Gamma 时间混合与内层点质量，求 $\mu_t^{\phi\circ\psi}$ 的显式密度（$t>0$）及其 Laplace 变换。

</div>

[本章习题解答](SOLUTIONS.md#第七十一章)
