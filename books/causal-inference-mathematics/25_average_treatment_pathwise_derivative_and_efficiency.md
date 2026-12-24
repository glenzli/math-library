# 第二十五章　平均处理效应的影响函数与精度界

用结果回归加逆概率残差，可以得到一个看起来合理的平均效应估计。但一个给定算法的方差并不等同于这个问题不可避免的误差：前者取决于怎样计算，后者要回答在所有与观察相容的小扰动里，目标会被推着走多远。本章让整份观察律沿许多方向轻微改变，再读出平均效应的一阶导数。由此可知，哪几个波动项无法在规则的一阶估计里消失，以及知道处理分配概率以后究竟省不省方差。

## 25.1　把不同的观测变化写成同一种导数

令 $O=(X,A,Y)$，$A\in\{0,1\}$，$Y$ 有界。写 $e(X)=\mathbb P(A=1\mid X)$、$\mu_a(X)=\mathbb E(Y\mid A=a,X)$，假设存在 $\varepsilon>0$ 使 $\varepsilon\le e\le1-\varepsilon$ 几乎处处。按照[第五章](05_weighting_augmented_estimators.md)的一致性与给定 $X$ 的可忽略性，平均处理效应等于观察律的泛函
$$
\theta(P)=\mathbb E_P[\tau(X)],\qquad \tau(X)=\mu_1(X)-\mu_0(X).
$$
从这里起只研究这个已识别泛函的抽样精度；似然推导不会反过来验证那些因果假设。

取任一有界、$\mathbb E_Ph=0$ 的函数 $h(O)$，用 $dP_t=(1+th)dP$ 定义 $t=0$ 附近的观察律路径；$|t|\|h\|_\infty<1/2$ 保证密度正，重叠下界在变小的常数上仍成立。估计中的导数需要同时跟踪 $X$ 的分布和同一 $X$ 下的结果变化。定义
$$
\phi(O)=\tau(X)-\theta(P)
+\frac{A}{e(X)}[Y-\mu_1(X)]
-\frac{1-A}{1-e(X)}[Y-\mu_0(X)].
\tag{25.1}
$$

**引理 25.1（路径导数）。** 对所有上述方向，$\frac{d}{dt}\theta(P_t)|_{t=0}=\mathbb E_P[\phi(O)h(O)]$。在均值为零的平方可积函数中，$\phi$ 是唯一能表示全部这些导数的函数。

**证明。** 设 $u(X)=\mathbb E_P(h\mid X)$，则 $P_t$ 的 $X$ 边缘密度比为 $1+tu(X)$。给定 $(A=a,X)$ 后，$P_t$ 的均值为 $\mathbb E_P[Y(1+th)\mid A=a,X]/\mathbb E_P[1+th\mid A=a,X]$。商式求导得到 $\mathbb E_P[(Y-\mu_a(X))h\mid A=a,X]$。由于 $h,Y$ 有界、商式分母远离零，展开余项有一致的二次阶界，可移入总体积分。边缘改变产生 $\mathbb E_P[(\tau-\theta)h]$；结果均值的两项改变用条件期望改写，分别为 $\mathbb E_P[(A/e)(Y-\mu_1)h]$ 和 $-\mathbb E_P[((1-A)/(1-e))(Y-\mu_0)h]$。相加得所求。由条件中心化，$\mathbb E_P\phi=0$，重叠保证平方可积。若另一个均值为零的平方可积函数也表示全部导数，其差与所有有界中心化函数正交；截断任意平方可积函数再减去均值可逼近它，故差为零。

## 25.2　规则的一阶估计不能换掉导数

称估计量在 $P$ 下渐近线性，如果存在均值为零、平方可积的 $g$，使
$$
\widehat\theta_n-\theta(P)=\frac1n\sum_{i=1}^n g(O_i)+o_{\mathbb P}(n^{-1/2}).
\tag{25.2}
$$
这里要求的规则性是：对每条上述有界路径和每个固定 $b$，若观测来自 $P_{b/\sqrt n}$，以真正的 $\theta(P_{b/\sqrt n})$ 为中心后的 $\sqrt n$ 倍估计误差仍有和 $P$ 下相同的极限分布。只在一个固定点碰巧表现好的估计量不一定满足这条要求。

**定理 25.2（规则渐近线性估计的精度）。** 对观察律不另作限制的上述模型，任何在 $P$ 处规则且渐近线性的估计量必有 $g=\phi$，其一阶方差是
$$
V=\operatorname{Var}_P(\tau(X))
+\mathbb E_P\!\left[\frac{\sigma_1^2(X)}{e(X)}
 +\frac{\sigma_0^2(X)}{1-e(X)}\right],\qquad
\sigma_a^2(X)=\operatorname{Var}(Y\mid A=a,X).
\tag{25.3}
$$

**证明。** 在 $P^n$ 下，局部密度比的对数为
$$
\sum_{i=1}^n\log(1+b h(O_i)/\sqrt n)
=\frac b{\sqrt n}\sum_{i=1}^n h(O_i)-\frac{b^2}{2}\mathbb E_Ph^2+o_{\mathbb P}(1),
$$
由有界 Taylor 余项和大数律得到。密度比本身的二阶矩是 $(1+b^2\mathbb E_Ph^2/n)^n$，一致有界。因此零模型中趋零的概率事件，在局部路径下也趋零，(25.2) 的余项可直接带过去。$n^{-1/2}\sum_i(g(O_i),h(O_i))$ 在 $P$ 下趋于联合中心高斯；乘局部密度比后取期望，可先截断密度比再借二阶矩界去掉截断。极限联合高斯按 $h$ 的坐标指数倾斜，$g$ 的坐标均值因此移到 $b\mathbb E_P(gh)$，而方差不变。这个均值移动也可由计算联合高斯的矩母函数直接得到。引理 25.1 则给 $\sqrt n(\theta(P_{b/\sqrt n})-\theta(P))\to b\mathbb E_P(\phi h)$。以局部真值为中心后极限均值是两者之差，规则性迫使它对所有 $b,h$ 为零，故 $g=\phi$。分解 $\phi$ 的条件均值与条件方差，利用同一读数不可能同时属于 $A=1$ 和 $A=0$，即得 (25.3)。

固定已知分配概率 $e$ 时，定理关于全部方向的唯一性要换成「允许方向内的最小方差表示」。这时 (25.1) 仍能达到 (25.3)：令 $r=\phi-(\tau-\theta)$，则 $\mathbb E(r\mid A,X)=0$，有界方向 $h=\phi$ 的倾斜 $1+t(\tau-\theta+r)$ 在固定 $X$ 下对每个 $A$ 的积分相同，所以保持 $e$ 不变。对任一可表示导数的均值零函数 $g$，沿这个允许方向必有 $\mathbb E_P(g\phi)=\mathbb E_P\phi^2$，Cauchy–Schwarz 给其方差不小于 $V$（$V=0$ 时下界显然）。这只是在保持 $X$ 分布与条件结果律未知时比较使平均效应可估的分配信息；其他目标或额外已知总体信息不一定有同样的界。[下一章](26_cross_fitted_orthogonal_score_and_variance.md)给出一种让实际估计以 $\phi$ 为首项的样本构造。

## 习题

<div data-mb-exercise="ch25-ex01">

$X$ 等概率取两层，第一层 $e=1/4,\tau=1$，第二层 $e=3/4,\tau=3$。两层的 $\sigma_1^2$ 都为二、$\sigma_0^2$ 都为一。求 $\theta$ 与 $V$。

</div>

<div data-mb-exercise="ch25-ex02">

令 $h(O)=(A-e(X))f(X)$，$f$ 有界。说明该方向一阶上只改什么，并直接从 (25.1) 核对方向导数。

</div>

<div data-mb-exercise="ch25-ex03">

在没有 $X$ 的模型中，$e=0.3$，$A=1$ 时 $Y$ 是成功概率 $0.6$ 的 Bernoulli。取 $h=A(Y-0.6)$，求 $\theta(P_t)$ 在零点的导数。解释为什么答案不用再乘 $0.3$。

</div>

<div data-mb-exercise="ch25-ex04">

若 $X$ 的总体分布全部已知，允许的路径方向满足 $\mathbb E(h\mid X)=0$。写出一个比 (25.1) 少一项、但仍能表示所有允许方向导数的函数；其方差少了什么？

</div>

<div data-mb-exercise="ch25-ex05">

设没有 $X$，两组的结果方差均为一。比较 $e=0.5$ 与 $e=0.01$ 时的方差界。知道 $e$ 精确数值是否会消除小处理组的抽样误差？

</div>

## 延伸阅读

[Hahn，《On the Role of the Propensity Score in Efficient Semiparametric Estimation of Average Treatment Effects》](https://www.jstor.org/stable/2998560) 比较已知分配概率时的平均处理效应和其他目标。本章把限定范围写为有界路径下的规则渐近线性精度。
