# 习题解答

## 第一章　模型、识别与边界

<div data-mb-solution="zc-01-01-answer" data-mb-for="zc-01-01">

**解 1.1。** 样本分布有正计数，因此在模型族内可以用相邻格比识别速率。取 $u=\log2$，则

$$
\lambda=\frac{2(u^2/8)}{u/4}=u,\qquad
\pi=\frac{3/4-1/2}{1-1/2}=\frac12 .
$$

门槛参数为 $(z,\lambda)=(3/4,u)$。第三个正计数格用 ZIP 直接算得 $(1-1/2)e^{-u}u^3/3!=u^3/24$。门槛的同一格为 $(1/4)u^3/[3!(e^u-1)]$，与之相等。

</div>

<div data-mb-solution="zc-01-02-answer" data-mb-for="zc-01-02">

**解 1.2。** 写 $u=\log 2$。在 $q_u$ 中，将 $k/k!$ 换成 $1/(k-1)!$，对 $k\ge1$ 求和。相应地将 $k(k-1)/k!$ 换为 $1/(k-2)!$，对 $k\ge2$ 求和。于是正计数部分的一阶矩和二阶阶乘矩分别等于 $u e^u/(e^u-1)$ 和 $u^2e^u/(e^u-1)$。乘以跨过门槛的概率 $3/4$，得到

$$
E(Y)=\frac32 u,\qquad
E[Y(Y-1)]=\frac32u^2,\qquad
\operatorname{Var}(Y)=\frac32u-\frac34u^2 .
$$

方差式使用 $Y^2=Y(Y-1)+Y$。相邻格比要求任何同分布的 ZIP 都用 $\lambda=u$，但这个参数下 ZIP 的零概率至少为 $e^{-u}=1/2$。所求门槛分布的零概率仅 $1/4$，故无 ZIP 表示。

</div>

<div data-mb-solution="zc-01-03-answer" data-mb-for="zc-01-03">

**解 1.3。** 零格始终是 $1/3$。由 $q_\lambda(1)\to1$，第一正格趋于 $2/3$，其余各格的总质量 $(2/3)(1-q_\lambda(1))$ 趋于零。极限在 $\{0,1\}$ 上，两格概率严格为正。ZIP 若 $\lambda>0$ 且 $\pi<1$，二的概率为 $(1-\pi)e^{-\lambda}\lambda^2/2>0$。否则它的全部质量在零，仍无法给这个极限分布。

产生恒零分布的门槛参数恰为 $z=1$、任意 $\lambda\ge0$。在 ZIP 中将正计数总概率 $(1-\pi)(1-e^{-\lambda})$ 置零，得 $\pi=1$ 或 $\lambda=0$。

</div>

<div data-mb-solution="zc-01-04-answer" data-mb-for="zc-01-04">

**解 1.4。** 二值记录只给零概率 $z=1/2$。在门槛族中，取 $(z,\lambda)=(1/2,\lambda)$，任意 $\lambda\ge0$ 即可。ZIP 若相容，必须 $\lambda>0$，且 $e^{-\lambda}\le1/2$，即 $\lambda\ge\log2$。对这些速率都可取

$$
\pi=\frac{1/2-e^{-\lambda}}{1-e^{-\lambda}}.
$$

当 $\lambda=\log2$，得到 $\pi=0$。当 $\lambda=\log4$，得到 $\pi=1/3$。两个参数对产生同样的二值记录，完整计数的相邻正格比却分别由 $\log2,\log4$ 决定。

</div>

<div data-mb-solution="zc-01-05-answer" data-mb-for="zc-01-05">

**解 1.5。** 写 $u=\log2$。ZIP 的零概率为 $1/3+(2/3)(1/2)=2/3$，且给定正计数时服从 $q_u$。所以

$$
P(Y=2\mid Y>0)=\frac{u^2}{2!(e^u-1)}=\frac{u^2}{2},\qquad
P(\text{必为零状态}\mid Y=0)=\frac{1/3}{2/3}=\frac12.
$$

门槛表示为 $H_{2/3,u}$。完整计数分布确定零格质量和正计数的条件分布，因此也可在给定的 ZIP 族内确定 $\lambda,\pi$。使用第二个条件概率来判断零记录的内部来源，还依赖 ZIP 所设的两类状态。同分布的门槛构造只指定跨门槛及不跨门槛的概率。

</div>

## 第二章　似然与有限样本

<div data-mb-solution="zc-02-01-answer" data-mb-for="zc-02-01">

**解 2.1。** 门槛似然为 $z^n$，最大值一在且仅在 $z=1$ 取得，所有 $\lambda\ge0$ 都可取。ZIP 似然为 $[\pi+(1-\pi)e^{-\lambda}]^n$。要等于一，必须 $(1-\pi)(1-e^{-\lambda})=0$，恰是 $\pi=1$ 或 $\lambda=0$。

在所给的 ZIP 限制下，$(1-\pi)(1-e^{-\lambda})>0$，所以似然恒小于一。固定 $\pi=0$ 并令 $\lambda\downarrow0$，似然 $e^{-n\lambda}$ 趋于一。上确界为一，域内无最大值。

</div>

<div data-mb-solution="zc-02-02-answer" data-mb-for="zc-02-02">

**解 2.2。** 此处 $n=4,r=2,S=2$。门槛拟合为 $\widehat z=1/2,\widehat\lambda_H=0$，因为正计数都是一。这个拟合在零与一各给 $1/2$ 的概率，似然为 $1/16$。

对 ZIP，$\bar y=1/2<\log2=-\log\widehat z$，严格不等式可用 $\int_1^2 dt/t>1/2$ 得到。故极大似然为普通 Poisson 参数 $\widehat\pi=0,\widehat\lambda_Z=1/2$。两格零各贡献 $e^{-1/2}$，两格一各贡献 $(1/2)e^{-1/2}$，最大似然是 $e^{-2}/4$。由于 $e>2$，这个值严格小于 $1/16$。

</div>

<div data-mb-solution="zc-02-03-answer" data-mb-for="zc-02-03">

**解 2.3。** $\widehat z=4/5,\bar y=3/5,\bar y_+=3$。由 $\log(1+x)<x$（$x>0$），得 $a=\log(5/4)<1/4<3/5$，所以 ZIP 估计的混合权重严格为正。共享速率 $\lambda_*$ 满足 $g(\lambda_*)=3$。$e^2>3$ 给出 $g(2)=2/(1-e^{-2})<3$，而 $g(3)>3$。由严格单调性，$2<\lambda_*<3$。

门槛估计是 $(4/5,\lambda_*)$。ZIP 估计是

$$
\left(\frac{4/5-e^{-\lambda_*}}{1-e^{-\lambda_*}},\lambda_*\right).
$$

两组拟合的零概率均为 $4/5$，正计数的条件分布均为 $q_{\lambda_*}$，从而拟合全分布相同。

</div>

<div data-mb-solution="zc-02-04-answer" data-mb-for="zc-02-04">

**解 2.4。** $r=n=3$，所以 $\widehat z=0$，门槛速率满足 $g(\widehat\lambda_H)=2$。由于 $e>2$，有 $g(1)=1/(1-e^{-1})<2$。又因 $g(2)>2$，故 $\widehat\lambda_H\in(1,2)$。ZIP 则拟合在 $\widehat\pi=0,\widehat\lambda_Z=2$，似然等于 $(2e^{-2})^3$。

现在在门槛族内试取 $z=0,\lambda=2$。这个参数在二处的概率为 $2e^{-2}/(1-e^{-2})$，严格高于 $2e^{-2}$，故三条记录的全似然严格提高。门槛族的最大似然至少达到这个候选点的值，因而严格大于 ZIP 最大值。

</div>

<div data-mb-solution="zc-02-05-answer" data-mb-for="zc-02-05">

**解 2.5。** 给定 $z=1/2$ 时，第一正格为 $h(\lambda)/2$，其中 $h(\lambda)=\lambda/(e^\lambda-1)$，$h(0)=1$ 取连续延拓。对 $\lambda>0$，

$$
h'(\lambda)=\frac{e^\lambda(1-\lambda-e^{-\lambda})}{(e^\lambda-1)^2}<0
$$

因为 $e^{-\lambda}>1-\lambda$。故 $h$ 连续严格下降，正速率时始终大于零，并在 $\lambda\to\infty$ 时趋于零。

门槛模型允许 $\lambda\in[0,\infty)$，所以 $P(Y=1)$ 的范围为 $(0,1/2]$，上端由 $\lambda=0$ 取到。ZIP 只允许 $\lambda\in[\log2,\infty)$，因此范围为 $(0,(\log2)/2]$，上端在 $\lambda=\log2,\pi=0$ 取到。两个零下端都只能由速率趋于无穷逼近。

</div>
