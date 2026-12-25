# 第六十五章　在繁忙时刻望向未来：剩余忙期的几何和与长尾

维护员并不总能等到第一个任务才开始计时。更常见的是，巡检时系统已在忙，他想知道还要多久才全空。长忙期占据更多日历时间，因此这种观测倾向落入长段。对无限服务台，空系统概率下降的形状竟足以写出一份简单的构造：这个剩余时长等分布于几何个独立变量的和。借这个构造，可以看清为什么单次服务的少数极长记录，对剩余忙期的影响远大于对起点忙期均值的影响。

## 空概率下降部分给出随机和的单项

沿用前一章的 $p_0,c,B$，令 $\beta_B=\mathbb EB=(1-c)/(\lambda c)$。对平稳系统，给定观测时刻繁忙，剩到该忙期结束的时长记为 $R$。有
$$
\mathbb P(R>t)=\frac{\mathbb E[(B-t)_+]}{\beta_B}.
$$
其理由是一个长度 $b$ 的忙期内，距离段尾大于 $t$ 的时间总长 $(b-t)_+$。完成一次周期即更新，故用每周期长度作时间权重，再给定观测落在忙期中，只需除以平均忙期而非平均整个周期。平稳实线构造中时刻零遗留的任务数有限（均值为 $\rho$），它们在有限时间后全部完成，故可与从空系统起步的过程用同一未来到达耦合，其后周期一致。于是周期时间平均公式适用于平稳版本；对有界指示取期望，由平稳性，有限区间时间平均的期望等于单个固定时刻的概率。在平稳版本中几乎必然最终会见到空时刻，平移等价也排除了观察到一个无限延伸至过去的忙期。

**定理 65.1（剩余忙期的几何和）。** 定义非负函数 $a(t)=-p_0'(t)=\lambda\bar G(t)p_0(t)$（几乎处处），其积分为 $1-c$。取 $Z_i$ 独立同分布，密度为 $a(t)/(1-c)$，与独立的 $N$ 无关，其中 $\mathbb P(N=k)=c(1-c)^{k-1}$、$k=1,2,\ldots$。则
$$
R\overset{\mathrm{law}}{=}\sum_{i=1}^N Z_i,\qquad
\mathbb P(Z_i>t)=\frac{p_0(t)-c}{1-c}.
$$

**证明。** 由绝对连续性及 $p_0(0)=1,p_0(\infty)=c$，$a$ 的积分和 $Z_i$ 的尾公式成立。对 $R$ 的变换，一个长度 $B$ 的忙期贡献的积分为 $\int_0^B e^{-s(B-u)}du=(1-e^{-sB})/s$，所以
$$
\mathbb E e^{-sR}=\frac{1-\widehat B(s)}{\beta_B s}
 =\frac{c}{1-c}\left[\frac{1}{sP(s)}-1\right].
$$
分部积分给 $\widehat a(s)=\int e^{-st}a(t)\,dt=1-sP(s)$。写成 $\widehat a=(1-c)\widehat Z$，上式就是 $c\widehat Z(s)/[1-(1-c)\widehat Z(s)]$，这是几何个独立 $Z_i$ 的和的变换。由非负变量的 Laplace 变换唯一性得分布相同。这一构造研究的是 $R$，不是 $B$，也不是当时正在服务的某一个任务的剩余时间。关于这条构造的原始工作，可参阅 [Makowski 的研究报告](https://drum.lib.umd.edu/items/4970634d-7eae-44b1-ae43-175f19c6ce6d)。

## 第二矩由服务长尾决定

**推论 65.2（有限均值不等于有限剩余均值）。** 允许两边有无穷值，有
$$
\mathbb E B^2=\frac{2}{\lambda c^2}\int_0^\infty(p_0(t)-c)\,dt,\qquad
c^{-1}\mathbb ES^2\le\mathbb E B^2\le c^{-2}\mathbb ES^2.
$$
且 $\mathbb E R=\mathbb E B^2/(2\beta_B)$。

**证明。** 对 $R$ 的尾公式积分并使用 Tonelli，$\int_0^\infty(B-t)_+dt=B^2/2$，即得最后一式。用定理 65.1 的和式，$\mathbb E R=\mathbb E N\cdot\mathbb E Z_1$，其中均值分别为 $1/c$ 与 $\int_0^\infty(p_0-c)/(1-c)$；非负性保证公式即便无穷也有效。令 $L(t)=\int_t^\infty\bar G(u)\,du$，则
$$
p_0(t)-c=c(e^{\lambda L(t)}-1),\qquad
c\lambda L(t)\le p_0(t)-c\le\lambda L(t).
$$
上界因 $e^z-1\le ze^z$ 及 $ce^{\lambda L(t)}=p_0(t)\le1$，下界用 $e^z-1\ge z$。交换积分得 $\int_0^\infty L(t)\,dt=\mathbb ES^2/2$，代回即可。

## 什么时候看到的是「一份特别长的服务」

**定理 65.3（幂律服务的两个忙期尾）。** 若 $\bar G(t)\sim Kt^{-\alpha}$，其中 $K>0,\alpha>1$，则
$$
\mathbb P(B>t)\sim c^{-1} Kt^{-\alpha},\qquad
\mathbb P(R>t)\sim \frac{K}{c(\alpha-1)\beta_B}\,t^{1-\alpha}.
$$

**证明。** 对尾函数积分，直接用 $(K\pm\epsilon)u^{-\alpha}$ 夹住大 $u$ 部分，得 $L(t)\sim Kt^{1-\alpha}/(\alpha-1)$。再用 $e^{\lambda L}-1\sim\lambda L$，几何和单项的尾
$$
\bar H(t)=\mathbb P(Z_i>t)\sim\frac{c\lambda K}{(1-c)(\alpha-1)}t^{1-\alpha}.
$$
对固定的 $k$，$k$ 项和超过 $t$ 的概率至少是其最大项超过 $t$ 的概率，后者与 $k\bar H(t)$ 等价。取 $0<\epsilon<1$。若和超过 $t$ 但最大项不超过 $(1-\epsilon)t$，则至少两项超过 $\epsilon t/k$，否则和至多为 $t$。其概率至多 $\binom{k}{2}\bar H(\epsilon t/k)^2=o(\bar H(t))$。另一方面最大项超过 $(1-\epsilon)t$ 的概率至多 $k\bar H((1-\epsilon)t)$，先让 $t\to\infty$ 再让 $\epsilon\downarrow0$，得固定 $k$ 的尾渐近就是 $k\bar H(t)$。

为对几何项数取平均，用 $\mathbb P(\sum_{i=1}^k Z_i>t)\le k\bar H(t/k)$ 控制。写 $\gamma=\alpha-1>0$。若 $t/k$ 已进入幂律的上下常数界范围，除以 $\bar H(t)$ 后至多是常数乘 $k^{1+\gamma}$；若 $t/k$ 还不足某常数 $t_0$，则用概率上界一和 $t<kt_0$ 得同样的控制。几何项数有所有多项式矩，支配收敛给 $\mathbb P(R>t)\sim\mathbb E N\,\bar H(t)=c^{-1}\bar H(t)$，即第二式。

最后 $g(t)=\mathbb E(B-t)_+=\beta_B\mathbb P(R>t)$ 是 $\mathbb P(B>u)$ 从 $t$ 到无穷的积分。因尾函数递减，对 $0<h<1$，
$$
\frac{g(t)-g((1+h)t)}{ht}\le\mathbb P(B>t)
   \le\frac{g((1-h)t)-g(t)}{ht}.
$$
令 $t\to\infty$，代入 $g(t)\sim Kt^{1-\alpha}/[c(\alpha-1)]$ 后再令 $h\downarrow0$，两侧除以 $t^{-\alpha}$ 都趋于 $K/c$，给第一式。

从起点看，忙期尾有同一幂指数，只乘一个常数；随机巡检后继续等，指数却少了一。若 $1<\alpha\le2$，系统仍以正概率全空、忙期均值有限，但给定忙时的平均余长无穷。这个结论不依赖填入一个人为的最大跟踪时间。

## 习题

<div data-mb-exercise="ch65-ex01">

若到达率和指数服务率都为一，写出定理 65.1 中 $\mathbb P(Z_i>t)$ 的显式式子，并指出几何项数的平均值。

</div>

<div data-mb-exercise="ch65-ex02">

令 $\lambda=1$，服务固定为一。用积分公式求 $\mathbb E B^2$、$\operatorname{Var}B$ 和 $\mathbb E R$。

</div>

<div data-mb-exercise="ch65-ex03">

设 $\bar G(t)=1$ 对 $0\le t<1$ 成立，$\bar G(t)=t^{-3/2}$ 对 $t\ge1$ 成立，$\lambda=1/3$。求 $\rho$、平均忙期，写出 $B$ 与 $R$ 的精确一阶尾渐近。哪个均值为无穷？

</div>

<div data-mb-exercise="ch65-ex04">

记观测时忙期已经持续的时间为 $U$，未来余长为 $R$，仍条件于繁忙观察。证明 $\mathbb P(U>x,R>y)=\mathbb E[(B-x-y)_+]/\beta_B$。何时可把它写成两者尾概率的乘积，对所有 $x,y\ge0$ 都成立？

</div>

<div data-mb-exercise="ch65-ex05">

固定 $\lambda=1$，让 $S$ 只取 $1/2$ 与 $2L$（$L\ge1$），并调节后一长度的概率使 $\mathbb ES=1$。证明所有这些系统的平均忙期相同，但平均剩余忙期无上界。

</div>
