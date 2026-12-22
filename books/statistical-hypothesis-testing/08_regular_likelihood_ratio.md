# 第八章　放开参数限制后，似然能多提高多少

把仪器误差的均值固定为标定值，数据可以得到一个似然；允许均值自由变动，拟合只会变好。问题不在于能不能变好，而在于：如果标定值原本正确，增加一个参数本来就可能吸收一部分噪声，眼前的改进比这种偶然改进大多少？

[第一章](01_introduction_to_statistical_hypothesis_testing.md)固定两条简单假设，比较两条各自的似然。本章比较的是两个参数集合内的最佳拟合。最简单的高斯例子能精确算出统计量；一般的正则模型则要将最优值的差近似成一个平方量。

## 8.1 高斯模型里，改进等于被限制的投影长度

**定义 8.1（广义似然比统计量）。** 设 $x$ 是一次数据，$L(\theta;x)$ 为按同一参考测度得到的似然，且 $\Theta_0\subseteq\Theta$。记对数似然为 $\ell(\theta;x)=\log L(\theta;x)$，取 $\log0=-\infty$。当两个对数似然上确界都有限时，定义
$$
W=2\left[\sup_{\theta\in\Theta}\ell(\theta;x)-
           \sup_{\theta\in\Theta_0}\ell(\theta;x)\right].
$$
统计量非负，越大表示放宽限制带来的最大拟合改进越大。检验仍需要另从零假设下的分布确定这算不算极端。

**命题 8.2（已知协方差时的精确卡方）。** 设 $X_1,\ldots,X_n$ 独立同分布于 $\mathcal N_p(\mu,\Sigma)$，其中 $\Sigma$ 是已知正定矩阵。无约束参数集为 $\mathbb R^p$。设零假设为 $\mu\in\mu_0+V$，其中 $\mu_0$ 为固定向量，$V$ 是维数 $p-q$ 的固定线性子空间，$1\le q\le p$。令 $P_\perp$ 为到 $(\Sigma^{-1/2}V)^\perp$ 的正交投影。则
$$
W=n\|P_\perp\Sigma^{-1/2}(\bar X-\mu_0)\|^2,\qquad
W\ \big|\ H_0 \ \sim \chi_q^2 .
$$

**证明。** 正态对数似然的参数相关部分是
$-\tfrac12\sum_i(X_i-\mu)^\top\Sigma^{-1}(X_i-\mu)$。
将各差拆为 $X_i-\bar X$ 与 $\bar X-\mu$，交叉项相加为零，所以无约束极大值在 $\bar X$ 取得。零假设下最大化对数似然，等价于在白化坐标中将 $\Sigma^{-1/2}(\bar X-\mu_0)$ 投影到 $\Sigma^{-1/2}V$。两个最优代价之差就是所列投影长度平方的一半。若真均值在 $\mu_0+V$ 内，固定投影把这部分真实位移消掉，只留下 $\sqrt n\,\Sigma^{-1/2}(\bar X-\mu)$ 的 $q$ 个正交坐标。这个向量是标准正态；对任意确定正交基，分量仍独立标准正态。因此平方和恰好为 $\chi_q^2$。

在一维、方差 $\sigma^2$ 已知、检验 $H_0:\mu=\mu_0$ 时，这就是 $W=n(\bar X-\mu_0)^2/\sigma^2$。因为平方使正负两个方向都给出同样的改进，统计量是双侧比较。这里的卡方分布是精确的。若协方差来自同一批数据，不能用本命题代入样本协方差就得到同样的有限样本分布。

## 8.2 在一个正则指数族里证明渐近卡方

**定义 8.3（本节的单参数指数族）。** 固定一个参考概率分布 $Q$ 和一个在 $Q$ 下有界、不是几乎处处常量的实统计量 $T(x)$。对实参数 $\theta$，取
$$
\frac{dP_\theta}{dQ}(x)=\exp\{\theta T(x)-A(\theta)\},
\qquad
A(\theta)=\log\mathbb E_Q e^{\theta T}.
$$
因为 $T$ 有界，$A(\theta)$ 在全部实数上有限，密度对 $Q$ 几乎处处严格为正。对独立同分布的 $n$ 次观测，记 $\bar T=n^{-1}\sum_i T(X_i)$，则对数似然是
$$
\ell_n(\theta)=n(\theta\bar T-A(\theta)).
$$
允许的参数范围先取闭区间 $[l,u]$，$l<u$，以便在每个数据集上都存在极大化参数。对 $\theta$ 位于任何有界区间，有界性允许在期望内逐项求导：指数、$T$ 乘上指数、$T^2$ 乘上指数等均可由常数支配。这给出
$$
A'(\theta)=\mathbb E_\theta T,\qquad
A''(\theta)=\mathbb E_\theta T^2-(\mathbb E_\theta T)^2>0.
$$
不等式严格，因为 $P_\theta$ 与 $Q$ 互相绝对连续，$T$ 不能在 $P_\theta$ 下成为常量。同样可得三阶导数在每个紧区间上连续有界。

**定理 8.4（正则内点的似然比极限）。** 在定义 8.3 的模型中，设 $\theta_0\in(l,u)$。检验 $H_0:\theta=\theta_0$，取 $W_n=2[\ell_n(\widehat\theta)-\ell_n(\theta_0)]$，其中 $\widehat\theta$ 是允许区间上的最大化点。在真参数为 $\theta_0$ 时，令 $J=A''(\theta_0)>0$、$Z_n=\sqrt n(\bar T-A'(\theta_0))$。则
$$
W_n=\frac{Z_n^2}{J}+o_{\mathbb P}(1),\qquad W_n\xrightarrow{\mathcal D}\chi_1^2.
$$
这里 $o_{\mathbb P}(1)$ 指依概率收敛到零。

**证明。** $A'$ 严格递增。由强大数定律，$\bar T\to A'(\theta_0)$ 几乎处处。取任意足够小的 $\epsilon>0$，使 $[\theta_0-\epsilon,\theta_0+\epsilon]$ 在允许区间内。几乎处处，从某个样本量起，有
$$
A'(\theta_0-\epsilon)<\bar T<A'(\theta_0+\epsilon).
$$
$\ell_n'(\theta)=n(\bar T-A'(\theta))$ 在这两个端点分别为正、为负，其间必有唯一零点，也是严格凹函数的全局最大点。让 $\epsilon$ 沿可数列趋于零，就得 $\widehat\theta\to\theta_0$，且最终由内点方程 $A'(\widehat\theta)=\bar T$ 决定。由均值定理，
$$
\sqrt n(\widehat\theta-\theta_0)=Z_n/A''(\widetilde\theta),
$$
其中 $\widetilde\theta$ 位于两参数之间。由中心极限定理 $Z_n\Rightarrow N(0,J)$，又有 $A''(\widetilde\theta)\to J$，因此 $\sqrt n(\widehat\theta-\theta_0)=Z_n/J+o_{\mathbb P}(1)$，并且这个量依概率有界。

令 $\Delta=\widehat\theta-\theta_0$，对 $A$ 展开，
$$
W_n=2(\sqrt n\,\Delta)Z_n-J(\sqrt n\,\Delta)^2+O(n|\Delta|^3).
$$
三阶导数在允许范围有界，且 $n|\Delta|^3=n^{-1/2}|\sqrt n\,\Delta|^3\to0$（依概率）。将前述一阶近似代进前两项，得到 $W_n=Z_n^2/J+o_{\mathbb P}(1)$。最后用连续映射与 Slutsky 定理即得卡方极限。

这里证明的是有界充分统计量的单参数模型，不是对所有含若干参数的似然直接作推广。内点、正的二阶曲率，以及按正态标度波动的得分，各自在证明中起了作用。若参数只能向一边移动，内点得分方程不再总能取到；下一章会展示这一步如何改变参考分布。

## 8.3 用 Bernoulli 成功数核对两个答案

**例 8.5（同一个似然比，精确分布与渐近分布不同）。** 设 $X_i\sim\operatorname{Bernoulli}(p)$，检验 $p=1/2$。成功次数为 $K$，无约束极大化的比例是 $\widehat p=K/n$；若 $K=0$ 或 $n$，在对应的端点取到最大值。似然比可写为
$$
W_n=2n\left[\widehat p\log(2\widehat p)+(1-\widehat p)\log(2(1-\widehat p))\right],
$$
其中取 $0\log 0=0$。在零假设下，$K\sim\operatorname{Binomial}(n,1/2)$，因此可枚举精确右尾；也可以用定理 8.4 作近似。从 $p$ 换到 $\theta=\log[p/(1-p)]$ 后，$T=X_i$ 有界，参考分布为 Bernoulli$(1/2)$，且 $A(\theta)=\log[(1+e^\theta)/2]$。虽原来最大化允许端点，$\widehat p\to1/2$ 几乎处处保证从某个样本量起全区间最大化点落在任意固定的含 $1/2$ 的小闭区间里。于是渐近结论相同。

当 $n=10$、观察到 $K=3$ 时，可以从似然比关于 $\widehat p$ 的对称性与单调性得到精确尾。对 $\widehat p\in(0,1)$，方括号内函数的导数是 $\log(\widehat p/(1-\widehat p))$，所以它在 $1/2$ 两侧分别降低与增加，且对换两侧概率不改变值。精确右尾（包括相等的统计量）是
$$
\Pr(K\le3\ \text{或}\ K\ge7)=
2\frac{1+10+45+120}{2^{10}}=\frac{11}{32}.
$$
用卡方参考分布算的是近似尾概率，不是这张十次试验的精确表。这也解释了为什么同样是“似然比”，有些实验应优先利用已有的有限样本分布。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1**　$X_i$ 独立同分布于 $N(\mu,4)$，$n=25$，观测 $\bar X=2/5$。检验 $\mu=0$，算出广义似然比统计量与精确双侧右尾概率（可用标准正态分布函数 $\Phi$ 表示），并写出置信水平 $1-\alpha$ 下反推得到的均值区间。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2**　用 Bernoulli 样本检验 $p=1/2$，若 $n=8$ 与观测成功数 $K=2$，写出似然比统计量、精确右尾事件与概率。如果把边缘的 $K=2,6$ 都漏掉，所得概率会是多少？解释是否还能称为“包括相等统计量”的精确尾概率。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3**　对于 Bernoulli 模型，以 $\theta=\log[p/(1-p)]$ 参数化。求 $A'(\theta),A''(\theta),A'''(\theta)$，并用定理 8.4 写出当 $0<p_0<1$ 时似然比统计量的正则二次近似（用 $K,n,p_0$ 表示）。若 $p_0=0$，指出这些条件中的哪一步首先不能照用。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4**　$X_i$ 独立同分布于 $\mathcal N_3(\mu,I_3)$，检验 $H_0:\mu_1+\mu_2=0$ 且 $\mu_3=0$。构造两个正交的单位法向量，写出 $W$ 以及零假设下的精确分布。若 $n=4$ 且 $\bar X=(1,-1,1/2)^\top$，计算统计量。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5**　设 $X_i$ 独立同分布于 $N(\mu,\sigma^2)$，$\sigma>0$ 已知，检验 $\mu=\mu_0$。取局部备择 $\mu=\mu_0+\sigma h/\sqrt n$，$h\in\mathbb R$，证明似然比统计量与 $(Z+h)^2$ 同分布，其中 $Z\sim N(0,1)$。给定双侧阈值 $c=z_{1-\alpha/2}>0$，写出功效，并证明它对 $|h|$ 严格增加（$|h|>0$）。

</div>
