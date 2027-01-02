# 第七十二章　可积实分布的 Strassen 鞅耦合定理

有限支撑源分布与任意一阶可积目标分布的鞅耦合定理，可通过条件期望离散化推广至一般一阶可积分布。条件期望保持近似源分布与目标分布之间的凸序；结合联合分布的紧性及一阶绝对矩尾部积分的一致估计，可证明弱极限满足原鞅约束。

## 72.1 条件期望的有限支撑逼近

设 $\mu,\nu$ 是两个一阶可积实分布且 $\mu\preceq_{\rm cx}\nu$。在概率空间 $(\mathbb R,\mu)$ 上取 $X(x)=x$。对正整数 $k$，将 $[-k,k)$ 分成长度不超过 $1/k$ 的有限个区间，并加入两个无界区间 $(-\infty,-k)$、$[k,\infty)$。记由这一分割生成的有限 $\sigma$ 代数为 $\mathcal G_k$，定义

$$
X_k=\mathbb E[X\mid\mathcal G_k].
$$

每个正概率分割单元内，$X_k$ 为相应单元上的条件期望值；零概率单元可任取有限常数，不影响结论。$X_k$ 仅取有限多个值，并且条件 Jensen 给出

$$
X_k\preceq_{\rm cx} X,\qquad \mathbb E X_k=\mathbb EX.
$$

在中心区间，$|X_k-X|\le 1/k$ 几乎处处。两个无界分割单元的并集为 $T_k'=\{X<-k\}\cup\{X\ge k\}$，这是 $\mathcal G_k$ 可测集合。条件 Jensen 不等式给出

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

## 72.2 一阶绝对矩尾部积分的一致估计

对任何 $R>0$，$\psi_R(x)=(|x|-R/2)_+$ 是凸 Lipschitz 函数。若 $|x|>R$，有 $|x|\le2\psi_R(x)$；若 $|x|\le R$，则 $|x|\mathbf1_{\{|x|>R\}}=0$；因此对所有实数均有 $|x|\mathbf1_{\{|x|>R\}}\le2\psi_R(x)$。因此凸序给出

$$
\sup_k\int_{|x|>R}|x|\,d\mu_k(x)
\le 2\int (|x|-R/2)_+\,d\mu(x)\longrightarrow0.
$$

这是因为 $\mu_k\preceq_{\rm cx}\mu$；末项由 $\mu$ 一阶绝对矩有限及支配收敛定理趋于零。由于目标边缘固定，其一阶绝对矩尾部积分亦一致趋于零。

令 $s(x,y)=|x|+|y|$。若 $s>R$，则 $\max(|x|,|y|)>R/2$ 且 $s\le2\max(|x|,|y|)$，所以

$$
s\mathbf1_{\{s>R\}}\le2|x|\mathbf1_{\{|x|>R/2\}}+2|y|\mathbf1_{\{|y|>R/2\}}.
$$

因此 $\int_{s>R}s\,d\gamma_k$ 一致趋零。此外，由 $\mathbb E|X_k|\le\mathbb E|X|$ 及固定目标分布的一阶绝对矩有限，对紧正方形的补集应用 Markov 不等式，可知 $\{\gamma_k\}$ 一致紧。

## 72.3 联合弱极限下鞅约束的保持

由欧氏空间概率测度的 Prokhorov 紧性定理，一致紧的概率测度序列有弱收敛子列；选取 $\gamma_{k_j}\Rightarrow\gamma$。对任意有界连续函数 $v$，分别以 $v(x),v(y)$ 为联合测试函数，则

$$
\int v(x)\,d\gamma=\int v\,d\mu,\qquad
\int v(y)\,d\gamma=\int v\,d\nu,
$$

因为 $\mu_{k_j}\Rightarrow\mu$ 且目标边缘总是 $\nu$。故 $\gamma$ 的两边缘分别为原源分布与目标分布，特别是 $\int s\,d\gamma<\infty$。

给定有界连续 $h:\mathbb R\to\mathbb R$，函数 $h(x)(y-x)$ 连续但一般无界。对 $R>0$，选连续函数 $\chi_R:[0,\infty)\to[0,1]$，在 $[0,R]$ 上为一，在 $[2R,\infty)$ 上为零，中间线性过渡。令

$$
F_R(x,y)=h(x)(y-x)\chi_R(s(x,y)).
$$

它是有界连续函数，故其积分沿弱收敛子列趋于关于 $\gamma$ 的相应积分。对 $\gamma_{k_j}$，原未截断积分为零，截断误差由

$$
\left|\int F_R\,d\gamma_{k_j}\right|\le
\|h\|_\infty\int_{s>R}s\,d\gamma_{k_j}
$$

控制。右端对 $j$ 一致趋零；先固定 $R$ 令 $j\to\infty$，再令 $R\to\infty$，由 $\gamma$ 满足 $\int s\,d\gamma<\infty$，得到

$$
\int h(x)(y-x)\,d\gamma=0.
$$

定义有限符号 Borel 测度 $\lambda(E)=\int_{E\times\mathbb R}(y-x)\,d\gamma$。它的总变差至多 $\int s\,d\gamma$，且对所有有界连续 $h$ 积分为零。实线上有限 Borel 符号测度由连续紧支撑函数唯一确定，因此 $\lambda=0$。在坐标概率空间中，这等价于 $\mathbb E_\gamma[Y\mid X]=X$。故联合弱极限为鞅耦合。上述论证同时使用了紧性与线性增长测试函数的尾部积分一致估计。

## 72.4 一阶可积分布的 Strassen 定理与二阶矩差

综上，任意一阶可积实分布满足

$$
\boxed{\mu\preceq_{\rm cx}\nu
\quad\Longleftrightarrow\quad
\exists\gamma\text{ 有边缘 }\mu,\nu,\ \mathbb E_\gamma[Y\mid X]=X.}
$$

反向蕴含由对凸 Lipschitz 函数的条件 Jensen 得到，与第71章的等价定义结合可将测试函数类扩展为任意实值凸函数（积分可能为 $+\infty$）。这个结果是实直线可积情形的 Strassen 鞅耦合定理。

若两个边缘均具有有限二阶矩，则 $\mathbb E_\gamma|XY|<\infty$，并可用有界截断 $X^{(R)}=\max(-R,\min(R,X))$ 作为鞅约束中的测试函数，随后因 $|X^{(R)}Y|\le |XY|$、$|X^{(R)}X|\le X^2$ 使用支配收敛，得到 $\mathbb E XY=\mathbb E X^2$。展开平方即有

$$
\mathbb E(Y-X)^2=\mathbb E Y^2-\mathbb E X^2.
$$

因此如果 $\mu\preceq_{\rm cx}\nu$ 且两边缘的二阶矩有限并相等，则任何鞅耦合均满足 $Y=X$ 几乎处处，两个分布相同。二阶矩同时为无穷时，相应的差值无定义，不能应用此等式。

单独的弱紧性不足以保证一阶矩收敛。例如 $\nu_k=(1-1/k)\delta_0+(1/k)\delta_k$ 弱收敛于 $\delta_0$，但 $\int y\,d\nu_k=1$，极限的一阶矩为零。这个例子中尾部绝对积分不一致趋于零，因此在上述弱极限论证中还需尾部积分估计。

## 72.5 习题

<div data-mb-exercise="ch72-ex01">

证明本章有限分割条件均值 $X_k$ 对 $X$ 的 $L^1$ 逼近界 $\mathbb E|X_k-X|\le k^{-1}+2\mathbb E[|X|\mathbf1_{\{|X|\ge k\}}]$，并证明凸序保留。

</div>

<div data-mb-exercise="ch72-ex02">

设 $\mu$ 及概率测度族 $\{\mu_k\}$ 均一阶可积，且 $\mu_k\preceq_{\rm cx}\mu$。选取适当的凸止损函数证明它们的一阶矩尾一致趋零；再说明如果联合测度的两边缘都具有这种性质，则联合函数 $|x|+|y|$ 也具有这种性质。

</div>

<div data-mb-exercise="ch72-ex03">

在本章联合弱极限的设定下，证明对每个有界连续 $h$ 的鞅约束在弱极限下保持，继而推出条件期望等式对全部 Borel 事件成立。

</div>

<div data-mb-exercise="ch72-ex04">

若 $\mu\preceq_{\rm cx}\nu$ 且两者有有限二阶矩，证明任何鞅耦合的平均平方位移都等于二阶矩差，并证明差为零时两边缘相等。

</div>

<div data-mb-exercise="ch72-ex05">

验证本章的 $\nu_k$ 序列弱收敛至 $\delta_0$ 但均值不收敛，计算 $\sup_k\int_{|y|>R}|y|\,d\nu_k(y)$。解释其与 72.2 的统一尾条件之间的关系。

</div>

[本章习题解答](SOLUTIONS.md#第七十二章)
