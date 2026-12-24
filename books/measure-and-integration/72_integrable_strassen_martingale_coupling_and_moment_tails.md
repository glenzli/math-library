# 第七十二章　可积实分布的 Strassen 定理与一阶矩尾控制

上一章证明，如果凸序中的较小分布只有有限支撑，那么即使较大分布的支撑无界，也可以得到精确的鞅耦合。现在让较小分布也无界。我们将其离散化为条件均值，这样凸序自动保留；再在联合空间中抽取弱极限。与有界情形不同，鞅条件包含无界的一阶读数，需要用一致可积的矩尾消除紧截断误差。

## 72.1 有限源逼近

设 $\mu,\nu$ 是两个一阶可积实分布且 $\mu\preceq_{\rm cx}\nu$。在概率空间 $(\mathbb R,\mu)$ 上取 $X(x)=x$。对正整数 $k$，将 $[-k,k)$ 分成长度不超过 $1/k$ 的有限个区间，并加入两尾 $(-\infty,-k)$、$[k,\infty)$。记由这一分割生成的有限 $\sigma$-代数为 $\mathcal G_k$，定义

$$
X_k=\mathbb E[X\mid\mathcal G_k].
$$

每个正概率分割单元内，$X_k$ 恰为该单元均值；零概率单元任取有限常数，不影响结论。$X_k$ 仅取有限多个值，并且条件 Jensen 给出

$$
X_k\preceq_{\rm cx} X,\qquad \mathbb E X_k=\mathbb EX.
$$

在中心区间，$|X_k-X|\le 1/k$。两尾的实际并集为 $T_k'=\{X<-k\}\cup\{X\ge k\}$，这是 $\mathcal G_k$ 可测集合。条件绝对值不等式给出

$$
\mathbb E[|X_k|\mathbf1_{T_k'}]\le\mathbb E[|X|\mathbf1_{T_k'}].
$$

因而

$$
\mathbb E|X_k-X|\le\frac1k+2\mathbb E[|X|\mathbf1_{\{|X|\ge k\}}]\longrightarrow0.
$$

记 $\mu_k$ 为 $X_k$ 的分布。于是 $\mu_k\Rightarrow\mu$，且 $\mu_k\preceq_{\rm cx}\nu$。由第71章，有鞅耦合 $\gamma_k$ 具有边缘 $\mu_k,\nu$，并满足

$$
\int h(x)(y-x)\,d\gamma_k(x,y)=0
$$

对所有有界 Borel 函数 $h$ 成立。

## 72.2 从止损函数取得统一矩尾

对任何 $R>0$，$\psi_R(x)=(|x|-R/2)_+$ 为凸 Lipschitz 函数。若 $|x|>R$，有 $|x|\le2\psi_R(x)$；若 $|x|\le R$，截断尾函数为零。因此凸序立即给出

$$
\sup_k\int_{|x|>R}|x|\,d\mu_k(x)
\le 2\int (|x|-R/2)_+\,d\mu(x)\longrightarrow0.
$$

这是因为 $\mu_k\preceq_{\rm cx}\mu$；末项由 $\mu$ 一阶矩可积及支配收敛趋零。目标边缘固定，故其一阶矩尾也统一趋零。

令 $s(x,y)=|x|+|y|$。若 $s>R$，则 $\max(|x|,|y|)>R/2$ 且 $s\le2\max(|x|,|y|)$，所以

$$
s\mathbf1_{\{s>R\}}\le2|x|\mathbf1_{\{|x|>R/2\}}+2|y|\mathbf1_{\{|y|>R/2\}}.
$$

因此 $\int_{s>R}s\,d\gamma_k$ 一致趋零。特别地，取 $\mathbb E|X_k|\le\mathbb E|X|$ 和固定目标的矩界，对联合空间的紧方块使用 Markov 不等式，可见 $\{\gamma_k\}$ 一致紧。

## 72.3 把鞅约束传到弱极限

由欧氏空间概率测度的 Prokhorov 紧性定理，一致紧的概率测度序列有弱收敛子列；选择 $\gamma_{k_j}\Rightarrow\gamma$。对任意有界连续函数 $v$，分别以 $v(x),v(y)$ 为联合测试函数，则

$$
\int v(x)\,d\gamma=\int v\,d\mu,\qquad
\int v(y)\,d\gamma=\int v\,d\nu,
$$

因为 $\mu_{k_j}\Rightarrow\mu$ 且目标边缘总是 $\nu$。于是 $\gamma$ 的边缘正确，特别是 $\int s\,d\gamma<\infty$。

给定有界连续 $h:\mathbb R\to\mathbb R$，函数 $h(x)(y-x)$ 连续但一般无界。对 $R>0$，选连续函数 $\chi_R:[0,\infty)\to[0,1]$，在 $[0,R]$ 上为一，在 $[2R,\infty)$ 上为零，中间线性过渡。令

$$
F_R(x,y)=h(x)(y-x)\chi_R(s(x,y)).
$$

它是有界连续函数，故其积分沿弱收敛子列趋于在 $\gamma$ 的积分。对 $\gamma_{k_j}$，未截断积分为零，截断误差由

$$
\left|\int F_R\,d\gamma_{k_j}\right|\le
\|h\|_\infty\int_{s>R}s\,d\gamma_{k_j}
$$

控制。右端对 $j$ 一致趋零；先固定 $R$ 让 $j\to\infty$，再令 $R\to\infty$，对 $\gamma$ 使用 $\int s\,d\gamma<\infty$，得到

$$
\int h(x)(y-x)\,d\gamma=0.
$$

定义有限符号 Borel 测度 $\lambda(E)=\int_{E\times\mathbb R}(y-x)\,d\gamma$。它的总变差至多 $\int s\,d\gamma$，且对所有有界连续 $h$ 积分为零。实线上有限 Borel 符号测度由连续紧支撑函数唯一确定，因此 $\lambda=0$。在坐标概率空间中，这等价于 $\mathbb E_\gamma[Y\mid X]=X$。这样鞅条件就随联合弱极限传递下来；其核心不仅是紧性，还必须是线性增长测试的尾部控制。

## 72.4 整体定理与二阶矩严格性

综上，任意一阶可积实分布满足

$$
\boxed{\mu\preceq_{\rm cx}\nu
\quad\Longleftrightarrow\quad
\exists\gamma\text{ 有边缘 }\mu,\nu,\ \mathbb E_\gamma[Y\mid X]=X.}
$$

必要性由对凸 Lipschitz 函数的条件 Jensen 得到，与第71章的等价定义合并即可允许更广的一般凸函数测试（积分可能为 $+\infty$）。这个结果是实直线可积情形的 Strassen 鞅耦合定理。

若两个边缘还具有有限二阶矩，则 $\mathbb E_\gamma|XY|<\infty$，并可用有界截断 $X^{(R)}=\max(-R,\min(R,X))$ 代入鞅条件，随后因 $|X^{(R)}Y|\le |XY|$、$|X^{(R)}X|\le X^2$ 使用支配收敛，得到 $\mathbb E XY=\mathbb E X^2$。展开平方即有

$$
\mathbb E(Y-X)^2=\mathbb E Y^2-\mathbb E X^2.
$$

因此如果 $\mu\preceq_{\rm cx}\nu$ 且两边缘的二阶矩有限并相等，则任何鞅耦合都必有 $Y=X$ 几乎处处，两个分布相同。不能仅用两个可能同时为无穷的二阶矩作这种相减。

单独的弱紧性不足以传递一阶读数。例如 $\nu_k=(1-1/k)\delta_0+(1/k)\delta_k$ 弱收敛于 $\delta_0$，但 $\int y\,d\nu_k=1$，极限的一阶矩为零。这个例子中尾部没有统一趋零，恰好说明上两节证明中的尾条件不能被省略。

## 72.5 习题

<div data-mb-exercise="ch72-ex01">

证明本章有限分割条件均值 $X_k$ 对 $X$ 的 $L^1$ 逼近界 $\mathbb E|X_k-X|\le k^{-1}+2\mathbb E[|X|\mathbf1_{\{|X|\ge k\}}]$，并证明凸序保留。

</div>

<div data-mb-exercise="ch72-ex02">

设一阶可积概率测度族 $\{\mu_k\}$ 均满足 $\mu_k\preceq_{\rm cx}\mu$。用合适的凸止损函数证明它们的一阶矩尾一致趋零；再说明如果联合测度的两边缘都具有这种性质，则联合读数 $|x|+|y|$ 也具有这种性质。

</div>

<div data-mb-exercise="ch72-ex03">

在本章联合弱极限的设定下，严格证明对所有有界连续 $h$ 的鞅约束可传递到极限，继而推出条件期望等式对全部 Borel 事件成立。

</div>

<div data-mb-exercise="ch72-ex04">

若 $\mu\preceq_{\rm cx}\nu$ 且两者有有限二阶矩，证明任何鞅耦合的平均平方位移都等于二阶矩差，并证明差为零时两边缘相等。

</div>

<div data-mb-exercise="ch72-ex05">

验证本章的 $\nu_k$ 序列弱收敛至 $\delta_0$ 但均值不收敛，计算 $\sup_k\int_{|y|>R}|y|\,d\nu_k(y)$。解释其与 72.2 的统一尾条件之间的关系。

</div>

[本章习题解答](SOLUTIONS.md#第七十二章)
