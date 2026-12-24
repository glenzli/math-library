# 第三十五章　指数随机删失的竞争时钟与精确推断

当一个随机等待过程尚未结束便停止观察时，我们只能知道其持续时间超过了某个数值，而不能把这个数值当成真正的结束时间。如果过程完成与停止观察分别由相互独立的指数时钟决定，观察记录包含最早时刻及其类型。这是一个能完整揭示删失似然结构的有限样本模型，本章将从两个时钟的联合密度出发，精确分离总等待量和事件类型，并据此构造参数估计、有限样本方差及似然信息。

## 35.1 观测时间和终止类型的分离

设真实完成时刻 $T$ 与删失时刻 $C$ 相互独立，$T\sim\operatorname{Exp}(\alpha)$、$C\sim\operatorname{Exp}(\beta)$，速率参数均严格正。观察量是 $U=\min(T,C)$、$\Delta=\mathbf1_{\{T\le C\}}$。两连续时钟同时到达的概率为零。写

$$
 \eta=\alpha+\beta,\qquad p=\frac{\alpha}{\eta}.
$$

**命题 35.1（指数竞争的时钟、类型独立性）。** $U$ 为速率 $\eta$ 的指数变量，$\Delta$ 为参数 $p$ 的 Bernoulli 变量，二者相互独立。

**证明。** 对 $u>0$，由独立性和指数密度，有

$$
 P(U\in du,\Delta=1)=\alpha e^{-\alpha u}e^{-\beta u}\,du,\qquad
 P(U\in du,\Delta=0)=\beta e^{-\beta u}e^{-\alpha u}\,du.
$$

把二式加总，得 $U$ 密度为 $\eta e^{-\eta u}$。分别把原联合密度除以该密度，得到类型条件概率为 $\alpha/\eta$ 与 $\beta/\eta$，与 $u$ 无关。因此二者独立，且边缘规律如述。

于是即使删失与真实完成时间独立，不能把实际可见的等待时长直接认作真实完成时间：它的速率为两种时钟的和，而不是 $\alpha$。事件类型提供了将两时钟分开的额外信息。

## 35.2 样本似然、充分量和精确联合规律

观察 $n$ 个相互独立的此类记录 $(U_i,\Delta_i)$，记

$$
 S=\sum_{i=1}^n U_i,\qquad D=\sum_{i=1}^n\Delta_i.
$$

$S$ 是总观察暴露时间，$D$ 是真实完成的次数。以下 Gamma 分布均用形状和速率参数。

**定理 35.2（充分统计量与分离的似然）。** 对参数 $(\alpha,\beta)$，统计量 $(S,D)$ 充分，且

$$
 S\sim\operatorname{Gamma}(n,\eta),\qquad
 D\sim\operatorname{Binomial}(n,p),\qquad S\perp D .
 \tag{35.1}
$$

把似然写成 $(\eta,p)$ 的函数，有

$$
 L(\eta,p)\propto
     \eta^n e^{-\eta S}p^D(1-p)^{n-D}.
 \tag{35.2}
$$

若 $0<D<n$，最大似然解为

$$
 \widehat\eta=n/S,\quad\widehat p=D/n,\quad
 \widehat\alpha=D/S,\quad\widehat\beta=(n-D)/S .
 \tag{35.3}
$$

在 $D=0$ 或 $D=n$ 时，相应的零速率估计只在闭包模型中达到似然上确界；若原参数空间严格要求两个速率都为正，则没有内部最大值。

**证明。** 由命题 35.1，样本联合密度是指数样本密度与 Bernoulli 样本概率的乘积，累积后得到（35.2）。因子分解给充分性，而独立样本的指数和与 Bernoulli 和分别具有（35.1）的分布，两个样本向量相互独立，故两个统计量独立。对数似然按两个参数分别严格凹：$\eta$ 部分为 $n\log\eta-\eta S$，最大值在 $\eta=n/S$；$p$ 部分是 $D\log p+(n-D)\log(1-p)$，当两类都出现时唯一极大在 $D/n$。代回 $\alpha=\eta p,\beta=\eta(1-p)$ 得（35.3）。若某类型从未出现，后一对数似然单调，最优只取在 $p=0$ 或一的边界，原严格正参数空间不含它。

## 35.3 无偏修正与精确方差

以下允许估计量自身取零，但真实参数仍满足 $\alpha,\beta>0$。

**命题 35.3（无偏速率估计）。** 若 $n>1$，则

$$
 \widetilde\alpha=\frac{n-1}{n}\frac D S,\qquad
 \widetilde\beta=\frac{n-1}{n}\frac{n-D}S
 \tag{35.4}
$$

分别为 $\alpha,\beta$ 的无偏估计。若 $n>2$，则

$$
 \begin{aligned}
 \operatorname{Var}(\widetilde\alpha)
 &=\frac{\eta^2[(n-1)p+p^2]}{n(n-2)},\\
 \operatorname{Var}(\widetilde\beta)
 &=\frac{\eta^2[(n-1)(1-p)+(1-p)^2]}{n(n-2)},\\
 \operatorname{Cov}(\widetilde\alpha,\widetilde\beta)
 &=\frac{\eta^2 p(1-p)}{n(n-2)} .
 \end{aligned}
 \tag{35.5}
$$

**证明。** Gamma 密度积分给 $\mathbb E S^{-1}=\eta/(n-1)$（$n>1$）和 $\mathbb ES^{-2}=\eta^2/[(n-1)(n-2)]$（$n>2$）。利用（35.1）及 $\mathbb ED=np$，迅速得到

$$
 \mathbb E\widetilde\alpha
 =\frac{n-1}{n}(np)\frac{\eta}{n-1}=\alpha,
$$

另一组相同。对于方差，$\mathbb ED^2=np(1-p)+n^2p^2$，故

$$
 \begin{aligned}
 \mathbb E\widetilde\alpha^2
 &=\eta^2\frac{n-1}{n-2}
                 \left[p^2+\frac{p(1-p)}n\right],\\
 \mathbb E\widetilde\alpha^2-\alpha^2
 &=\frac{\eta^2}{n(n-2)}\left[(n-1)p+p^2\right].
 \end{aligned}
$$

用 $1-p$ 替换 $p$ 得另一组方差。再用 $\mathbb E[D(n-D)]=n(n-1)p(1-p)$，可得

$$
 \mathbb E(\widetilde\alpha\widetilde\beta)
 =\eta^2p(1-p)\frac{(n-1)^2}{n(n-2)}.
$$

减去 $\alpha\beta=\eta^2p(1-p)$ 即得协方差。所有反幂矩条件均由 Gamma 在零附近的幂指数决定，不能缺失。

这一精确尺度为速率估计提供有限样本核对；尤其 $n=2$ 时反幂二阶矩无穷，因此不能仅因原指数时钟有有限方差就推断速率估计具有有限方差。

## 35.4 似然信息与精确枢轴量

**命题 35.4（参数分离的 Fisher 信息）。** 在 $(\eta,p)$ 参数下，每个记录的 Fisher 信息矩阵为

$$
 I_{\eta,p}=
 \begin{pmatrix}\eta^{-2}&0\\0&[p(1-p)]^{-1}\end{pmatrix}.
 \tag{35.6}
$$

等价地，在 $(\alpha,\beta)$ 参数下为

$$
 I_{\alpha,\beta}=
 \begin{pmatrix}1/(\alpha\eta)&0\\0&1/(\beta\eta)\end{pmatrix}.
 \tag{35.7}
$$

对于恰当的自然参数，精确枢轴量满足 $2\eta S\sim\chi^2_{2n}$。

**证明。** 单记录对数似然为 $\log\eta-\eta U+\Delta\log p+(1-\Delta)\log(1-p)$。取二阶导数、负号及期望，利用 $\mathbb E\Delta=p$，得到（35.6），交叉偏导恒零。也可直接使用 $(\alpha,\beta)$ 表达 $\Delta\log\alpha+(1-\Delta)\log\beta-(\alpha+\beta)U$；负期望二阶导对角元分别是 $p/\alpha^2=1/(\alpha\eta)$ 与 $(1-p)/\beta^2=1/(\beta\eta)$，非对角元为零，得到（35.7）。由 $S$ 的 Gamma 分布，乘 $2\eta$ 转化为形状 $n$、尺度二的 Gamma 分布，即 $\chi^2_{2n}$。

故可对总速率 $\eta$ 用卡方分位数作精确区间，并对类型概率 $p$ 用独立二项模型作区间。两者的统计量相互独立，但把它们相乘得到 $\alpha$ 后，不能直接声称两个区间端点乘积具有原来单个区间的相同覆盖概率；必须按联合覆盖重新计算。

## 35.5 小结：等待时间与类型计数提供互补信息

指数时钟的无记忆结构使最早等待和事件类型精确独立，总暴露量为 Gamma、事件数为 Binomial。由此得到充分量、似然分离和精确有限样本速率推断。虽然两个参数方向的 Fisher 信息正交，有限样本无偏速率估计仍有共享随机暴露量导致的非零协方差。下一个模型将对固定等待窗口和固定完成次数的观察计划进行比较，其中 Gamma 暴露量的精确规律并非无条件保留。

## 习题

[查看本章题解](SOLUTIONS.md#第三十五章)

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 两竞争时钟速率分别为 $\alpha=2,\beta=3$。求观测时间的均值、真实完成类型概率及 $P(U>1,\Delta=1)$。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 五个记录共有两次完成，总暴露量为四。求两个速率的最大似然估计及无偏修正值。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 在 $n=3,\alpha=\beta=1$ 时，由（35.1）和（35.4）直接计算 $\widetilde\alpha$ 的方差与两无偏速率估计的协方差。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 六个记录全部为删失。写出似然对 $p$ 的单调性，说明在严格正参数空间与允许速率为零的闭包中分别如何理解最大似然。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 对 $n>2$，证明无偏总速率估计 $\widetilde\eta=\widetilde\alpha+\widetilde\beta$ 的方差为 $\eta^2/(n-2)$。

</div>
