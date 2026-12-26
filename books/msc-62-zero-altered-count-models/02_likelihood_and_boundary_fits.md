# 第二章　样本里的零怎样决定拟合

两组三轮计数分别为 $(0,0,1)$ 和 $(0,0,2)$。它们的零频率都是 $2/3$，但非零轮次的计数不同。若允许用普通 Poisson 加一个必为零的状态来拟合，两组样本会不会都给这个状态正混合权重？先求自由门槛的最佳拟合，再把 ZIP 对零概率的限制代进去，可以用一个精确不等式回答这个问题。

## 2.1　按零格和正计数分解似然

沿用[第一章](01_zero_truncation_and_identification.md)的 $H_{z,\lambda}$ 和 $Z_{\pi,\lambda}$。假设 $y_1,\ldots,y_n$ 是同一组常参数下独立同分布的计数，$n\ge1$，观测保留每条完整计数。令

$$
r=\#\{i:y_i>0\},\qquad S=\sum_{i=1}^n y_i,\qquad
\widehat z=\frac{n-r}{n},\qquad \bar y=\frac Sn .
$$

门槛模型的似然按独立性分解为

$$
L_H(z,\lambda)=z^{n-r}(1-z)^r\prod_{i:y_i>0}q_\lambda(y_i).
$$

没有记录的格子在似然乘积中贡献一。$z$ 进入的只有前两个因子，$\lambda$ 只决定正计数的条件分布。这种分解来自同一个 $z,\lambda$ 用在所有轮次。若每轮的参数由不同协变量决定，就要保留各轮自己的因子。

**定理 2.1（门槛模型的极大似然）。** 估计的零概率总是 $\widehat z$。若 $r=0$，所有 $\lambda\ge0$ 都极大化似然。若 $r>0$，令 $\bar y_+=S/r$。当 $\bar y_+=1$ 时，唯一的极大值点在 $\widehat\lambda_H=0$。当 $\bar y_+>1$ 时，$\widehat\lambda_H$ 是

$$
g(\lambda)=\bar y_+,\qquad
g(\lambda)=\frac{\lambda}{1-e^{-\lambda}},\quad \lambda>0
$$

的唯一解。

**证明。** 当 $0<r<n$，因子 $z^{n-r}(1-z)^r$ 在 $0<z<1$ 的对数导数是 $(n-r)/z-r/(1-z)$，只在 $\widehat z$ 为零，且由正变负。当 $r=0$，因子 $z^n$ 在 $z=1$ 最大，正计数乘积为空。当 $r=n$，因子 $(1-z)^n$ 在 $z=0$ 最大。

当 $r>0$ 且 $\lambda>0$，取正计数乘积的对数，得到

$$
\ell_+(\lambda)
=S\log\lambda-r\log(e^\lambda-1)-\sum_{i:y_i>0}\log(y_i!),
\qquad
\ell_+'(\lambda)=\frac{S-rg(\lambda)}{\lambda}.
$$

这里 $g(\lambda)$ 也是正计数的条件均值，由 $q_\lambda$ 的级数直接求得。函数 $g$ 的导数为

$$
g'(\lambda)=\frac{1-(1+\lambda)e^{-\lambda}}{(1-e^{-\lambda})^2}>0.
$$

严格不等式来自 $e^\lambda>1+\lambda$。从两端得 $g(0+)=1$ 和 $g(\lambda)\to\infty$。当 $\bar y_+=1$，每个正计数都等于一，$\ell_+$ 在 $\lambda>0$ 严格下降。边界的 $q_0(1)=1$ 给出最大值，若参数域取 $\lambda>0$，只在趋零时逼近上确界。当 $\bar y_+>1$，至少一个正计数大于一，$\lambda=0$ 使似然为零。正参数域内导数在唯一根前为正、根后为负，故根给出全局极大值。

因此，记录中只有一个不同的正计数取值，仍可能有唯一的拟合参数。这个值若为一，门槛模型拟合在 $\lambda=0$。这个值若至少是二，门槛模型拟合在正参数域。识别描述的是整个分布把参数决定到什么程度，有限样本中的不同取值数与似然的最大化是另一个问题。

## 2.2　ZIP 的约束怎样改写最大化

有正计数时，ZIP 只能取 $\lambda>0$。把参数暂写成可观测零概率 $z$ 与速率 $\lambda$。由定理 1.3，固定 $\lambda>0$，允许 $e^{-\lambda}\le z\le1$。因此从同一个似然分解得到，固定 $\lambda$ 时的最优零概率为

$$
z_\lambda=\max\{\widehat z,e^{-\lambda}\}.
$$

若 $e^{-\lambda}$ 不超过 $\widehat z$，单独的二项因子可在样本零频率处达到最大。否则这部分似然在允许区间上递减，最大值在 $e^{-\lambda}$，对应 $\pi=0$。

**定理 2.2（常参数 ZIP 的精确拟合）。** 若 $r=0$，极大似然的全体参数为 $\pi=1$ 或 $\lambda=0$。若 $r>0$，拟合唯一，并分以下情形。

- 当 $\widehat z=0$，取 $\widehat\pi=0$ 和 $\widehat\lambda_Z=\bar y$。
- 当 $0<\widehat z<1$，令 $a=-\log\widehat z$。若 $\bar y\le a$，取 $\widehat\pi=0$ 和 $\widehat\lambda_Z=\bar y$。
- 当 $0<\widehat z<1$ 且 $\bar y>a$，取 $\widehat\lambda_Z=\widehat\lambda_H$ 和 $\widehat\pi=(\widehat z-e^{-\widehat\lambda_H})/(1-e^{-\widehat\lambda_H})>0$。

**证明。** 当 $r=0$，似然为 $P(Y=0)^n$，最大值一只能在恒零分布取得。第一章已列出所有产生该分布的参数。以下只需考虑 $r>0$。此时 $\lambda=0$ 或 $\pi=1$ 都使至少一条记录的概率为零，而正速率普通 Poisson 给出正似然。

对 $\widehat z=0$，每个正 $\lambda$ 都对应最优 $z_\lambda=e^{-\lambda}$。代入后得到普通 Poisson 的对数似然

$$
\ell_P(\lambda)
=-n\lambda+S\log\lambda-\sum_{i=1}^n\log(y_i!).
$$

它的导数 $-n+S/\lambda$ 在 $\lambda=\bar y$ 处由正变负。对 $0<\widehat z<1$，同一公式适用于 $0<\lambda\le a$。对 $\lambda\ge a$，最优 $z_\lambda=\widehat z$，于是对数似然是固定常数加上 $\ell_+(\lambda)$。两段在 $\lambda=a$ 相等。

用 $1-e^{-a}=1-\widehat z=r/n$，得到

$$
g(a)=\frac{a}{r/n},\qquad
\bar y_+=\frac{\bar y}{r/n}.
$$

所以 $\bar y\le a$ 等价于 $\bar y_+\le g(a)$。在这个情形，左段在 $\bar y$ 达到最大，且右段在 $\lambda>a$ 严格递减，故全局最大点是 $\bar y$。等号时两段在同一个最大点 $a$ 相接，仍有 $\pi=0$。若 $\bar y>a$，左段严格递增，右段先增后减，其唯一最大点是满足 $g(\widehat\lambda_H)=\bar y_+$ 的 $\widehat\lambda_H>a$。于是 $e^{-\widehat\lambda_H}<\widehat z$，给出所述正混合权重。

回到章首。这里 $a=\log(3/2)$，对 $\int_1^{3/2} dt/t$ 用区间内的上下界可得 $1/3<a<1/2$。第一组三轮的 $\bar y=1/3$，ZIP 拟合为普通 Poisson。第二组的 $\bar y=2/3$，ZIP 取正混合权重，速率由 $g(\lambda)=2$ 给出。相同的零频率在两个样本中产生不同的拟合，原因是正计数使速率估计不同。

## 2.3　只保留零指示时损失了什么

如果只保留每轮 $y_i=0$ 的指示，样本的似然约去整个正计数乘积，得到 $z^{n-r}(1-z)^r$。在 $0<r<n$ 下，最优的 $z$ 仍是 $\widehat z$。门槛族中所有 $(\widehat z,\lambda)$（$\lambda\ge0$）都达到这个最大值。ZIP 中能达到它的恰是使零概率等于 $\widehat z$ 的参数组合，即

$$
\lambda\ge-\log\widehat z,\qquad
\pi=\frac{\widehat z-e^{-\lambda}}{1-e^{-\lambda}} .
$$

若只见零，即 $r=0$，两族的极大化参数与完整全零样本相同。若每轮都见正，即 $r=n$，门槛似然 $(1-z)^n$ 在 $z=0$ 达到一，且任意 $\lambda\ge0$ 均可取。ZIP 的每个有限速率都给 $z\ge e^{-\lambda}>0$，所以似然小于一。固定 $\pi=0$ 并令 $\lambda\to\infty$，可逼近其上确界一。一般而言，因 $z\ge\pi$ 且 $z\ge e^{-\lambda}$，要使似然趋于一，必须有 $\pi\to0$ 和 $\lambda\to\infty$，这两个条件也足以使 $z\to0$。

如果研究能说明某次正计数具体是几，正计数分布会收紧可推断的范围。只有零指示时，例如想预测下一轮恰好记录一次，就要把各个相容速率对这项预测的影响算进去。

## 习题

<div data-mb-exercise="zc-02-01">

**2.1　全零样本。** 对任意 $n\ge1$，设样本全为零。写出两个模型的似然，求两族的最大值和全体极大化参数。若另限制 ZIP 取 $\lambda>0$、$0\le\pi<1$，求其似然上确界并判断能否达到。

</div>

<div data-mb-exercise="zc-02-02">

**2.2　正计数全为一。** 取样本 $(0,0,1,1)$。求两个模型的极大似然参数和最大似然值，并比较后者。

</div>

<div data-mb-exercise="zc-02-03">

**2.3　跨过 ZIP 的零概率约束。** 取样本 $(0,0,0,0,3)$。用一个对数不等式判断 ZIP 是否会估出正混合权重。用区间 $(2,3)$ 约束最优速率，并精确写出估计的零概率和两个模型的参数对应关系。

</div>

<div data-mb-exercise="zc-02-04">

**2.4　一次零也没有见到。** 取样本 $(2,2,2)$。求两个模型的极大似然参数，其中门槛速率可用方程和区间表达。再用一个显式门槛候选点证明，该门槛模型的最大似然严格大于 ZIP 的最大似然。

</div>

<div data-mb-exercise="zc-02-05">

**2.5　只剩零指示后的预测范围。** 用二值记录获知总体零概率 $z=1/2$。对两个模型族，求与这个记录分布相容的所有 $P(Y=1)$，给出端点能否取到的证明。

</div>
