# 第四章　多圆盘上的 Cauchy 估计

在双圆盘 $|z_1|<1,\ |z_2|<1$ 上，函数 $f(z_1,z_2)=1/(1-z_1z_2)$ 沿两条坐标轴都是常数 $1$。沿轴求任意高阶导数也看不到混合项，但 $\partial_1\partial_2 f(0)$ 并不为零。我们能否直接从同一组积分圆周上的函数值读出任意混合导数，而不必先计算完整展开？

第一章已经给出多圆盘的 Cauchy 公式和中心幂级数。这一章从公式出发，说明如何在积分号内求任意阶的混合导数、如何量化截断误差，并用这些估计限制整函数的各坐标次数。

## 4.1 逐个坐标使用 Cauchy 公式

**定义 4.1（回顾：多圆盘、圆周积和多指标）**　沿用[第一章](01_polydiscs_and_holomorphic_expansions.md)定义 1.3 的开多圆盘 $P(a;R)$，即 $|z_j-a_j|<R_j$ 对每个 $j$ 成立。各向量不等式按坐标理解，$n\ge1$，$R_j>0$。记 $K(a;s)=\{z:|z_j-a_j|\le s_j\ \forall j\}$，允许 $s_j=0$，这时该坐标固定在 $a_j$。若 $0<r<R$，以 $\Gamma_j$ 表示第 $j$ 个逆时针圆周 $|\zeta_j-a_j|=r_j$，记 $T(a;r)=\Gamma_1\times\cdots\times\Gamma_n$。$n>1$ 时，$T(a;r)$ 不是 $P(a;r)$ 的整个边界。

对 $\alpha\in\mathbb N_0^n$，写 $|\alpha|=\sum_j\alpha_j$、$\alpha!=\prod_j\alpha_j!$、$w^\alpha=\prod_jw_j^{\alpha_j}$，约定零次因子为 $1$。$\partial^\alpha$ 表示在第 $j$ 个坐标求 $\alpha_j$ 次复偏导；稍后核对次序无关。写在 $T(a;r)$ 上的积分是沿这些圆周的迭代积分；圆周参数化将它化为紧长方体上的积分，连续时可交换次序。

按[第二章](02_holomorphic_differentials_and_identity.md)定义 2.1、命题 2.3，全纯函数连续而且沿每个坐标的切片都全纯：在一个点把复微分的增量限制在一个坐标方向即可。因此可直接使用第一章命题 1.5。

**命题 4.2（回顾：逐坐标 Cauchy 公式）**　设 $f:P(a;R)\to\mathbb C$ 全纯。若 $0<r<R$，则对每个 $z\in P(a;r)$，
$$
f(z)=\frac{1}{(2\pi i)^n}
\int_{T(a;r)}
\frac{f(\zeta)}{\prod_{j=1}^n(\zeta_j-z_j)}
\,d\zeta_1\cdots d\zeta_n.
$$

**证明。** 这是命题 1.5 在闭圆盘积 $K(a;r)\subset P(a;R)$ 上的应用。固定其余坐标，对第一坐标使用一元 Cauchy 公式；然后保持已在圆周上的坐标固定，对第二坐标的切片使用同一公式，如此继续。由于每个 $r_j<R_j$，每一步的切片都有包含积分闭圆盘的全纯邻域。展开命题 1.5 的迭代积分便得上式。

## 4.2 用圆周积上的最大值控制导数

在积分式中，求值点 $z$ 只出现在分母里。每对一个坐标求导一次，就多出一个分母因子。到中心 $a$ 求值时，这个因子的模正好是相应的半径，因此不同坐标上的求导次数要分别记账。

**命题 4.3（多指标 Cauchy 估计）**　设 $n\ge1$，$a\in\mathbb C^n$，$R\in(0,\infty)^n$，$f:P(a;R)\to\mathbb C$ 全纯。取 $0<r<R$，令
$$
M_r=\max_{\zeta\in T(a;r)}|f(\zeta)|.
$$
对每个 $\alpha\in\mathbb N_0^n$ 和 $z\in P(a;r)$，相应的混合复偏导按任意次序都存在，且
$$
\partial^\alpha f(z)=\frac{\alpha!}{(2\pi i)^n}
\int_{T(a;r)}
\frac{f(\zeta)}{\prod_{j=1}^n(\zeta_j-z_j)^{\alpha_j+1}}
\,d\zeta_1\cdots d\zeta_n.
$$
特别地，令 $c_\alpha=\partial^\alpha f(a)/\alpha!$，则
$$
|c_\alpha|\le \frac{M_r}{r^\alpha},
\qquad
|\partial^\alpha f(a)|\le\frac{\alpha!M_r}{r^\alpha}.
$$

**证明。** 从命题 4.2 的积分式出发。为说明为什么能在积分号内求导，固定 $z\in P(a;r)$ 和坐标 $j$。设 $u=\zeta_j-z_j$，$\delta=r_j-|z_j-a_j|>0$。在 $\Gamma_j$ 上有 $|u|\ge\delta$；当 $0<|h|\le\delta/2$ 时，$|u-h|\ge\delta/2$。对正整数 $m$，幂的差因式分解给出
$$
\frac{(u-h)^{-m}-u^{-m}}{h}
=\sum_{\ell=0}^{m-1}\frac{1}{(u-h)^{m-\ell}u^{\ell+1}}.
$$
右边的每一项都在 $\zeta_j\in\Gamma_j,\ |h|\le\delta/2$ 上连续，且这个参数集紧。因此当 $h\to0$ 时，右边在圆周上一致趋于 $m/u^{m+1}$。其余坐标的因子和 $f(\zeta)$ 在积分域上有界，积分误差可用一致误差乘以圆周长度的乘积来控制，故差商的极限可以移进积分号。

由此，每在第 $j$ 个坐标求导一次，就把该坐标的分母幂次从 $m$ 提高到 $m+1$，同时乘上 $m$。从各坐标的初始幂次 $1$ 开始，按任意次序重复这一操作，都得到同一个积分式和因子 $\prod_j\alpha_j!=\alpha!$。

最后在 $z=a$ 处，分母的模为 $\prod_j r_j^{\alpha_j+1}$，各圆周的长度为 $2\pi r_j$。将积分取绝对值，用 $M_r$ 控制分子，圆周长度中的 $r_j$ 恰好各抵消分母中的一个 $r_j$，得到两条估计。

## 4.3 半径留有余量，级数才有统一控制

系数估计中有 $r^{-\alpha}$，而展开式的第 $\alpha$ 项还要乘上 $(z-a)^\alpha$。如果求值范围的半径为 $s$，积分半径为 $r$，两者相乘就给出以 $s_j/r_j$ 为公比的几何因子。这正是选两组半径而不是一组的理由。

**定理 4.4（回顾：Taylor 展开与绝对一致收敛）**　设 $f:P(a;R)\to\mathbb C$ 全纯，$c_\alpha=\partial^\alpha f(a)/\alpha!$。则 $f(z)=\sum_\alpha c_\alpha(z-a)^\alpha$ 在 $P(a;R)$ 上成立。具体地，若 $0\le s<r<R$ 且 $q_j=s_j/r_j$，则
$$
\sum_\alpha\sup_{z\in K(a;s)}|c_\alpha(z-a)^\alpha|
\le M_r\prod_{j=1}^n(1-q_j)^{-1}.
$$

**证明。** 对每个这样的 $r$，第一章定理 1.6 在闭圆盘积 $K(a;r)$ 上给出展开，其系数积分正是命题 4.3 取 $z=a$、除以 $\alpha!$ 后的公式。由命题 4.3，每项的统一上界为 $M_r\prod_j q_j^{\alpha_j}$。各坐标分别求几何和即得上式；绝对值上界可求和，所以按总次数而不是按指标长方体截断也不改变极限。每个 $z\in P(a;R)$ 都能用某个这样的 $s,r$ 覆盖。练习 4.2 进一步计算截去一个指标长方体以外的项时的误差。

**命题 4.5（由单个圆周积识别 Taylor 系数）**　第一章练习 1.4 从一个邻域上的表示取出系数。其实只需一组圆周上的一致收敛：设 $f:P(a;R)\to\mathbb C$ 全纯，若部分和 $\sum_{|\beta|\le N}b_\beta(z-a)^\beta$ 在某个 $T(a;t)$（$0<t<R$）上一致收敛到 $f$，则对每个 $\alpha\in\mathbb N_0^n$，有 $b_\alpha=\partial^\alpha f(a)/\alpha!$。

**证明。** 用命题 4.3 在半径 $t$ 上的积分提取 $c_\alpha=\partial^\alpha f(a)/\alpha!$。由于在 $T(a;t)$ 上一致收敛，可以把 $f$ 换成部分和并取极限。对其中的第 $\beta$ 项，第 $j$ 个圆周给出因子
$$
\frac{1}{2\pi i}\int_{|\zeta_j-a_j|=t_j}
(\zeta_j-a_j)^{\beta_j-\alpha_j-1}\,d\zeta_j
=
\begin{cases}
1,&\beta_j=\alpha_j,\\
0,&\beta_j\ne\alpha_j.
\end{cases}
$$
参数化圆周后，这就是 $t_j^{\beta_j-\alpha_j}$ 乘以 $e^{i(\beta_j-\alpha_j)\theta}$ 在一周上的平均值。只有所有坐标的指数都配对，乘积才不为零。因此只要 $N\ge|\alpha|$，积分就等于 $b_\alpha$，取极限得 $c_\alpha=b_\alpha$。

所以，另一展开即使只在中心附近绝对收敛并表示 $f$，也不能改变任何系数。只需把正半径 $t$ 取得足够小，使 $K(a;t)$ 落在该邻域内；在点 $a+t$ 的绝对收敛给出 $\sum_\beta |b_\beta|t^\beta<\infty$，从而保证 $T(a;t)$ 上所需的一致收敛。

## 4.4 算出混合项，再试到边界

**例题 4.6（混合项的积分与精确最大模）**　第三章练习 3.2 在多圆环上遇到了 $f(z_1,z_2)=1/(1-z_1z_2)$。现在考虑它在 $P(0;(1,1))$ 上的 Taylor 展开。对任意 $0<r_1,r_2<1$，用取系数积分求中心 $0$ 处的 $c_{p,q}$（$p,q\in\mathbb N_0$），并求圆周积上的 $M_r$。

**解。** 在开双圆盘内 $|z_1z_2|<1$，分母不为零，故 $f$ 全纯。按命题 4.3，先在第一个圆周上积分。固定 $|\zeta_2|=r_2$ 时，几何级数在 $|\zeta_1|=r_1$ 上一致收敛，因为 $r_1r_2<1$。逐项积分，并用命题 4.5 证明中的圆周积分计算，得到
$$
\frac{1}{2\pi i}\int_{|\zeta_1|=r_1}
\frac{d\zeta_1}{(1-\zeta_1\zeta_2)\zeta_1^{p+1}}
=\zeta_2^p.
$$
再对 $\zeta_2^p/\zeta_2^{q+1}$ 积分并除以 $2\pi i$，得到 $c_{p,q}=1$ 当 $p=q$，否则为 $0$。于是 Taylor 级数是 $\sum_{m\ge0}z_1^m z_2^m$。两条坐标轴只留下常数项，但例如 $\partial_1\partial_2 f(0)=1$。

在 $T(0;r)$ 上，$|1-\zeta_1\zeta_2|\ge 1-r_1r_2$，取 $\zeta_1=r_1,\ \zeta_2=r_2$ 时等号成立。因此 $M_r=1/(1-r_1r_2)$。用这个最大值可以同时约束所有系数；要判断哪些系数恰为零，则要看积分中的抵消。

**反例 4.7（能在边界点延拓，级数仍可发散）**　例题 4.6 的函数在边界点 $(1,-1)$ 附近仍由同一个分式给出全纯延拓，因为该处分母为 $2$。但 Taylor 级数在这一点的非零次数项依次为 $(-1)^m$，不趋于零，级数发散。它甚至不在整个开双圆盘上一致收敛：对每个 $m\ge1$，项 $(z_1z_2)^m$ 的模在开双圆盘上的上确界都是 $1$，沿 $z_1=z_2\to1$ 即可逼近；而一致收敛会使相邻非零次数的部分和之差一致趋零。

因此，不能仅凭开多圆盘内的全纯性，就把定理 4.4 的 $s<R$ 改为 $s\le R$。若已知函数在更大的同心多圆盘上全纯，原来的闭多圆盘才可以作为定理中的紧子圆盘，在它外面另选积分半径。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（估计中的常数）**　设 $n\ge1$，$a\in\mathbb C^n$，$r\in(0,\infty)^n$，$\gamma\in\mathbb N_0^n$。令
$$
f(z)=\frac{(z-a)^\gamma}{r^\gamma}.
$$
用圆周积上的取系数积分求 $c_\alpha$，并计算 $M_r$，说明估计 $|c_\gamma|\le M_r/r^\gamma$ 中的常数 $1$ 不能改小。若 $n\ge2$，能否把 $M_r$ 换成 $K(a;r)$ 内各条过 $a$ 的坐标轴上的最大模？

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（截去长方体以外的项）**　设 $f$ 在 $P(a;R)$ 上全纯，$0\le s<r<R$，令 $q_j=s_j/r_j$。给定 $\boldsymbol N=(N_1,\ldots,N_n)\in\mathbb N_0^n$，记 $S_{\boldsymbol N}$ 为只保留 $0\le\alpha_j\le N_j$ 的 Taylor 项所得的和。证明
$$
\sup_{z\in K(a;s)}|f(z)-S_{\boldsymbol N}(z)|
\le M_r\prod_{j=1}^n\frac{1}{1-q_j}
\left[1-\prod_{j=1}^n(1-q_j^{N_j+1})\right].
$$
若 $n=2$ 且 $q_1=q_2=1/2$，取 $N_1=N_2=N$，给出一个使误差不超过 $M_r/100$ 的 $N$。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（把估计移到别的中心）**　设 $f$ 在 $P(a;R)$ 上全纯，且 $0\le s<r<R$。先用一元最大模原理证明 $\max_{K(a;r)}|f|=M_r$。再证明对每个 $\alpha\in\mathbb N_0^n$，
$$
\sup_{z\in K(a;s)}|\partial^\alpha f(z)|
\le \frac{\alpha! M_r}{(r-s)^\alpha}.
$$

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（增长限制各坐标的次数）**　第一章练习 1.5 用所有坐标共用一个半径，限制了多项式总次数。本题让各坐标的增长率不同。设 $f:\mathbb C^n\to\mathbb C$ 全纯，$m_1,\ldots,m_n$ 为非负整数。若存在常数 $C>0$，使所有 $z\in\mathbb C^n$ 都满足
$$
|f(z)|\le C\prod_{j=1}^n(1+|z_j|)^{m_j},
$$
证明 $f$ 是多项式，且其中每个非零单项式在第 $j$ 个变量上的次数都不超过 $m_j$。反过来，这样的多项式是否一定满足某个上述估计？

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（旋转不变性留下哪些项）**　设 $f$ 在 $P(0;(1,1))$ 上全纯，且对该双圆盘内所有 $z$ 和所有 $\theta\in\mathbb R$，
$$
f(e^{i\theta}z_1,e^{-2i\theta}z_2)=f(z_1,z_2).
$$
用 Taylor 系数唯一性证明：存在唯一一个在单位圆盘上全纯的函数 $g$，使得在整个双圆盘上有 $f(z_1,z_2)=g(z_1^2z_2)$。

</div>
