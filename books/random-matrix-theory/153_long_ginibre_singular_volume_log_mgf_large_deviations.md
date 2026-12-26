# 第一百五十三章　长 Ginibre 乘积的指数矩与大偏差：Haar 方向误差的精确负矩

上一章证明 Haar 旗标的方向误差在固定维数、长 Ginibre 乘积中统一紧，从而得到全部奇异值的联合中心极限。现在进一步求这个误差控制量的精确矩。通过高斯 QR 分解中方向与体积的独立性，可以求出 Haar 子块行列式的正、负矩；利用这一点，我们将得到最大外幂体积的对数指数矩增长，并严格证明均值附近及整个上尾的一部分大偏差率。

## 153.1　Haar 子块重合量的 Mellin 矩

沿用第 152 章，令 $B_{n,r}=|\det E_r^*UE_r|$，其中 $U$ 为 $n$ 维 Haar 酉阵，$1\le r\le n$。它是顶端 $r\times r$ 子块行列式的模，几乎必然介于零和一之间，$r=n$ 时恒为一。

**定理 153.1（Haar 重合量的精确矩）。** 对 $1\le r<n$，实参数 $p$ 的矩 $\mathbb E B_{n,r}^p$ 有限当且仅当 $p>-2$。在其有限区域，
$$
b_{n,r}(p)=\mathbb E B_{n,r}^p
=\frac{\displaystyle\prod_{j=1}^r\Gamma(j+p/2)/\Gamma(j)}
{\displaystyle\prod_{j=n-r+1}^n\Gamma(j+p/2)/\Gamma(j)}.
\tag{153.1}
$$
当 $r=n$ 时记 $b_{n,n}(p)=1$，对任意实 $p$ 都成立。

**证明。** 取标准复高斯 $n\times r$ 矩阵 $X$，薄 QR 分解 $X=QR$，其中 $R$ 为正对角上三角阵。$Q$ 具有 Haar 正交列的分布，且与 $R$ 独立：对任意固定酉矩阵 $H$，左乘 $HX$ 的分解为 $(HQ,R)$，而 $HX$ 与 $X$ 同分布。对有界可测 $f(Q),g(R)$，在等式 $\mathbb E[f(Q)g(R)]=\mathbb E[f(HQ)g(R)]$ 右侧对 $H$ 再按 Haar 积分。由酉阵对正交列的传递作用，$\int f(HQ)dH$ 为与 $Q$ 无关的常数，正是 Haar 正交列的期望。这给出联合独立性及所述 $Q$ 的边际律。

令 $X_{[r]}$ 是前 $r$ 行的方阵，则 $X_{[r]}=(E_r^*Q)R$，所以 $|\det X_{[r]}|=|\det E_r^*Q|\det R$。两因子独立，第一项服从 $B_{n,r}$，而 $\det R^2$ 是独立 Gamma$(n,1),\ldots,\operatorname{Gamma}(n-r+1,1)$ 的乘积（第 24 章）。另一方面，$X_{[r]}$ 本身是标准复 Ginibre $r\times r$ 方阵，$|\det X_{[r]}|^2$ 的同类分解使用 Gamma$(1,1),\ldots,\operatorname{Gamma}(r,1)$。若 $p>-2$，所有这些 Gamma 的 $p/2$ 阶矩都有限，且各个精确矩为 $\Gamma(k+p/2)/\Gamma(k)$。对行列式等式取 $p$ 阶矩，使用独立性并除以正常数，即得 (153.1)。

对 $r<n$，$\det R^p$ 在 $p=-2$ 时仍有有限严格正的均值，因为 $n-r+1\ge2$。但是 $\mathbb E|\det X_{[r]}|^{-2}=\infty$，由其 Gamma$(1,1)$ 因子积分在零点发散可知。所以独立积等式（用 Tonelli 允许无穷值）迫使 $\mathbb E B_{n,r}^{-2}=\infty$。又 $B_{n,r}\le1$，更小的 $p$ 只会增大被积函数，亦必发散。这验证了可积区的必要性。$r=n$ 时，由酉阵行列式模一直接得结论。证毕。

**推论 153.2（统一指数型方向误差尾界）。** 对 $1\le r<n$ 与任意 $0<h<2$，第 152 章的方向误差满足
$$
\Pr(S_r(P_d)-F_{r,d}>t)\le b_{n,r}(-h)e^{-ht}\quad(t\ge0),
\tag{153.2}
$$
对所有 $d$ 同时成立。

**证明。** 由 (152.3)，上界为 $\Pr(B_{n,r}^{-h}>e^{ht})$，用 Markov 不等式及 (153.1) 的有限矩即得。$r=n$ 的误差恒为零。证毕。

## 153.2　最大奇异体积的对数指数矩增长

固定维数 $n$，$S_{r,d}=S_r(P_d)$，$F_{r,d}$ 为固定旗标 $r$ 体积对数。令
$$
\Lambda_r(p)=\sum_{j=n-r+1}^n\left[\log\Gamma(j+p/2)-\log\Gamma(j)\right].
\tag{153.3}
$$
对 $p>-2$（这里只使用其中一个统一合法区域），由命题 152.1，$\mathbb E e^{pF_{r,d}}=\exp(d\Lambda_r(p))$。我们想求的是 $S_{r,d}$ 而非固定方向的这一精确矩。

**定理 153.3（最大外幂体积的极限对数矩）。** 对每个 $1\le r\le n$、$p>-2$，
$$
\lim_{d\to\infty}\frac1d\log\mathbb E e^{pS_{r,d}}=\Lambda_r(p).
\tag{153.4}
$$
并且存在只依赖 $n,r,p$ 的严格正有限常数 $c,C$，使所有 $d$ 有
$$
c\,e^{d\Lambda_r(p)}\le \mathbb E e^{pS_{r,d}}\le C\,e^{d\Lambda_r(p)}.
\tag{153.5}
$$

**证明。** 需要注意误差控制 (153.2) 本身不保证 $S$ 与误差独立，不能直接将其指数矩分拆。我们使用第 152.3 节同样的独立 Haar 右乘构造。给定 $P_d$，令 $H$ 为独立 Haar，取 $Q=HE_r$。令 $V$ 为 $P_d$ 的右奇异基，$B=|\det E_r^*V^*HE_r|$。条件于 $P_d$（包括其全部奇异值），$B$ 的条件分布是固定的 $B_{n,r}$，所以它独立于 $S_{r,d}$。由 (152.2)，$F_r(P_dH)$ 介于 $S_{r,d}+\log B$ 与 $S_{r,d}$ 之间，并且与 $F_{r,d}$ 同分布。

当 $p\ge0$，取指数并平均，给
$$
b_{n,r}(p)\,\mathbb E e^{pS_{r,d}}\le\mathbb E e^{pF_{r,d}}\le\mathbb E e^{pS_{r,d}}.
$$
$b_{n,r}(p)$ 严格正有限，所以左右比较给 (153.5)。当 $-2<p<0$，指数函数对实自变量递减，不等号反向，得
$$
\mathbb E e^{pS_{r,d}}\le\mathbb E e^{pF_{r,d}}\le b_{n,r}(p)\,\mathbb E e^{pS_{r,d}}.
$$
同样因为 $b$ 有限正，得到常数比较。$r=n$ 时 $S=F$，直接等号成立。最后取对数除以 $d$ 得极限。证毕。

这一指数矩增长使用的是最大奇异体积（前 $r$ 个奇异值之积），而非单个奇异值在 $r>1$ 时的任意矩；后者是两个相邻体积之比，需要额外联合控制。并且定理的负参数区间在 $-2$ 截止，$r<n$ 时这是 Haar 重合负矩失效处。即使某些更负的 $S_{r,d}$ 的矩可能仍有限，以上证明也没有确定它的增长速率。

## 153.3　大偏差的局部变分率和尾部概率

由 Gamma 函数的导数，$\Lambda_r'(p)=\frac12\sum_{j=n-r+1}^n\psi(j+p/2)$，$\Lambda_r''(p)=\frac14\sum_j\psi_1(j+p/2)>0$ 在 $p>-2$。定义 $\ell_r=\lim_{p\downarrow-2}\Lambda_r'(p)$，$\mu_r=\Lambda_r'(0)$（即第 77 章的前 $r$ 个 Lyapunov 指数之和）。$\ell_r$ 在 $r<n$ 时有限，在 $r=n$ 时为 $-\infty$；且 $\Lambda_r'(p)\to\infty$ 当 $p\to\infty$（由 digamma 渐近 $\psi(x)\sim\log x$）。所以 $\Lambda_r'$ 将 $(-2,\infty)$ 严格递增映成 $(\ell_r,\infty)$。对 $x>\ell_r$，存在唯一 $p_x$ 使 $\Lambda_r'(p_x)=x$；定义
$$
I_r(x)=p_x x-\Lambda_r(p_x)=\sup_{p>-2}(px-\Lambda_r(p)).
\tag{153.6}
$$
严格凸性给后一个最大值，且该函数关于 $x$ 连续。$x=\mu_r$ 时 $p_x=0,I_r(x)=0$。

**定理 153.4（可达斜率上的精确尾部指数）。** 对 $x>\mu_r$，
$$
\lim_{d\to\infty}\frac1d\log\Pr(S_{r,d}/d\ge x)=-I_r(x).
\tag{153.7}
$$
对 $\ell_r<x<\mu_r$，
$$
\lim_{d\to\infty}\frac1d\log\Pr(S_{r,d}/d\le x)=-I_r(x).
\tag{153.8}
$$
此外每个 $x>\ell_r$ 的局部概率率为
$$
\lim_{\varepsilon\downarrow0}\liminf_{d\to\infty}\frac1d\log\Pr(|S_{r,d}/d-x|<\varepsilon)
=\lim_{\varepsilon\downarrow0}\limsup_{d\to\infty}\frac1d\log\Pr(|S_{r,d}/d-x|<\varepsilon)=-I_r(x).
\tag{153.9}
$$

**证明。** 写 $Z_d=S_{r,d}/d$，$M_d(p)=\mathbb E e^{d pZ_d}$。当 $x>\mu_r$，$p_x>0$，直接以参数 $p_x$ 的指数 Markov 不等式给 $\Pr(Z_d\ge x)\le M_d(p_x)e^{-d p_x x}$；取对数并由 (153.4) 得上界指数 $-I_r(x)$。对 $\ell_r<x<\mu_r$，$p_x<0$，相同推理用于 $Z_d\le x$ 给相应上界。对局部窗口，用 $e^{d p_xZ_d}\ge e^{d(p_xx-|p_x|\varepsilon)}$ 于 $|Z_d-x|<\varepsilon$，得到上界指数 $-I_r(x)+|p_x|\varepsilon$。

下界使用一个明确的指数倾斜概率测度：固定 $x>\ell_r$，令 $p=p_x$，定义
$$
\frac{d\mathbb P_d^{(p)}}{d\mathbb P}=\frac{e^{d p Z_d}}{M_d(p)}.
$$
对于任意 $\varepsilon>0$，取充分小的正 $h$ 使 $p\pm h>-2$。在新测度下对两尾应用 Markov，给
$$
\begin{aligned}
\limsup_d d^{-1}\log\mathbb P_d^{(p)}(Z_d\ge x+\varepsilon)&\le \Lambda_r(p+h)-\Lambda_r(p)-h(x+\varepsilon),\\
\limsup_d d^{-1}\log\mathbb P_d^{(p)}(Z_d\le x-\varepsilon)&\le \Lambda_r(p-h)-\Lambda_r(p)+h(x-\varepsilon).
\end{aligned}
$$
因为 $\Lambda_r'(p)=x$，对充分小的 $h>0$，右端都严格负（均为 $-h\varepsilon+o(h)$）。所以 $\mathbb P_d^{(p)}(|Z_d-x|<\varepsilon)\to1$。逆变回原测度，得到
$$
\Pr(|Z_d-x|<\varepsilon)=M_d(p)\mathbb E_d^{(p)}\big[e^{-dpZ_d}\mathbf1_{\{|Z_d-x|<\varepsilon\}}\big]
\ge M_d(p)e^{-d(px+|p|\varepsilon)}\mathbb P_d^{(p)}(|Z_d-x|<\varepsilon).
$$
取极限对数的下界得到 $-I_r(x)-|p|\varepsilon$，结合前述上界并令 $\varepsilon\downarrow0$ 证明 (153.9)。

要得右尾的完整下界，对任意 $y>x$ 用 (153.9) 在 $y$ 的局部窗口（充分小而包含于 $Z_d\ge x$），得 $\liminf d^{-1}\log\Pr(Z_d\ge x)\ge-I_r(y)$。再令 $y\downarrow x$，用 $I_r$ 连续性。左尾同理从 $\ell_r<y<x$ 的局部窗口得到下界，再令 $y\uparrow x$。于是 (153.7)、(153.8) 成立。证毕。

在 $r<n$ 时，极左端斜率 $x\le\ell_r$ 超出上述可达参数范围，本章不声称已经得到那部分左尾的速率。对总对数行列式 $r=n$，$\ell_n=-\infty$，上述两尾覆盖全部实数中的非均值阈值。特别地，本章的结论是固定维数的长乘积速率，不自动对同时增长的 $n,d$ 成立。

## 习题

[查看本章题解](SOLUTIONS.md#第一百五十三章)

<div data-mb-exercise="ch153-ex01">

**习题 153.1。** 对 $r=1,n=3$，从 (153.1) 计算 $\mathbb E B_{3,1}^{2}$ 和 $\mathbb E B_{3,1}^{-1}$，核对它与均匀复球面第一坐标模平方的 Beta 分布相符。

</div>

<div data-mb-exercise="ch153-ex02">

**习题 153.2。** 对 $n=4,r=2$，取 $h=1$，由 (153.1) 求 (153.2) 的一个显式指数尾上界常数。

</div>

<div data-mb-exercise="ch153-ex03">

**习题 153.3。** 当 $n=2,r=2$，求 $\Lambda_2(2)$ 的精确值以及 $d^{-1}\log\mathbb E e^{2S_{2,d}}$ 是否仅在极限中成立。说明这里 Haar 重合因子是什么。

</div>

<div data-mb-exercise="ch153-ex04">

**习题 153.4。** 对 $n=3,r=1$，求 $\ell_1$、$\mu_1$ 的确切 digamma 表达式，并指出在什么范围内本章给出严格左尾速率。

</div>

<div data-mb-exercise="ch153-ex05">

**习题 153.5。** 对任意 $n,r$，用 (153.6) 计算速率函数在均值附近的二次展开，说明该二次系数和第 152 章最大外幂体积的高斯方差之间的联系。

</div>
