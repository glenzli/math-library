# 第五十四章　高斯重心的带子很整齐，为什么可能漏掉未来观测

以高斯分布表示许多可能的条件预测时，每一张图都有位置和宽度。平均位置与平均宽度会生成一张容易解释的代表图，但这张图是否能替代预测分布？上一章指出，平方传输损失的最优图是在分位层上平均，而给下一条观测用的预测图是在门槛概率上平均。本章把两种操作落到高斯位置—尺度例子里，明确算出彼此的方差差，进而比较区间的实际后验预测覆盖。这个比较不靠画图的印象，可以算到每个名义概率。

## 54.1　候选都是高斯，重心仍为高斯；混合未必如此

设给定后验参数时的条件分布为 $\mathcal N(\mu_\theta,\sigma_\theta^2)$，其中 $\sigma_\theta>0$，并且 $\mathbb E_\Pi(\mu_\theta^2+\sigma_\theta^2)<\infty$。因为各自的分位数是 $\mu_\theta+\sigma_\theta\Phi^{-1}(u)$，由上一章有

$$
F_\star=\mathcal N\left(\mathbb E_\Pi\mu_\theta,\ (\mathbb E_\Pi\sigma_\theta)^2\right).
$$

另一方面，预测混合可由 $Y=\mu_\theta+\sigma_\theta Z$ 生成，其中 $Z$ 为独立标准正态。故

$$
\mathbb EY=\mathbb E_\Pi\mu_\theta,\qquad
\operatorname{Var}(Y)=\mathbb E_\Pi\sigma_\theta^2+\operatorname{Var}_\Pi(\mu_\theta).
$$

两种报告的方差差为 $\operatorname{Var}_\Pi(\mu_\theta)+\operatorname{Var}_\Pi(\sigma_\theta)$。即使后验位置与尺度相关，也不出现交叉项，因为给定 $\theta$ 后随机项的条件均值为零。混合只在特殊设定中仍为正态；把预测混合简单写成“平均参数下的高斯”是不准确的。

## 54.2　后验位置不确定性改变预测覆盖

在常见的线性高斯例子里，设 $\mu_\theta\sim\mathcal N(m,\tau^2)$，观测噪声的标准差固定为 $\sigma>0$，与后验位置独立。则 $F_\star=\mathcal N(m,\sigma^2)$，而 $\bar F=\mathcal N(m,\sigma^2+\tau^2)$（这里用的是两个独立正态的和）。若把重心的名义中心 $1-\alpha$ 区间当成未来预测区间，取 $z=\Phi^{-1}(1-\alpha/2)$、$0<\alpha<1$，实际后验预测覆盖为

$$
\mathbb P(|Y-m|\le z\sigma\mid\text{已有数据})
=2\Phi\!\left(z\frac{\sigma}{\sqrt{\sigma^2+\tau^2}}\right)-1.
$$

只要 $\tau>0$，这就严格小于 $1-\alpha$。使用预测混合的相应中心分位数则正确达到该后验概率。这里比较的是在已知数据与给定模型下的下一条观测概率，不是关于真实固定参数的频率学重复抽样保证。这也不是 Wasserstein 重心不对；它作为“典型条件分布”的摘要仍然正确，错的是把那条摘要当成了包括参数不确定性的预测带。

## 54.3　误用重心作为预测，评分差可以精确计算

若两个分布 $F,G$ 的一阶矩有限，令 $X,X'$ 独立同分布于 $F$，$Y,Y'$ 独立同分布于 $G$，四者独立。利用实数的距离等于“在多少门槛上落在不同侧”，有

$$
\int(F(t)-G(t))^2\,dt
=\mathbb E|X-Y|-\tfrac12\mathbb E|X-X'|-\tfrac12\mathbb E|Y-Y'|.
$$

证法是在每个门槛 $t$ 把互异的概率写成 $F(1-G)+G(1-F)$，同分布的一对则分别为 $2F(1-F)$、$2G(1-G)$；相减得到 $(F-G)^2$。有限一阶矩保证各期望可积。若真实的后验预测分布为 $\mathcal N(m,s_F^2)$，而报告的是 $\mathcal N(m,s_G^2)$，由差值仍为中心正态，且标准正态绝对值均值是 $\sqrt{2/\pi}$，得到期望 CRPS 的额外损失：

$$
\sqrt{\frac2\pi}
\left[\sqrt{s_F^2+s_G^2}-\frac{s_F+s_G}{\sqrt2}\right]\ge0.
$$

不等式和等号条件也可直接由均方根与算术平均的比较得出，等号恰在 $s_F=s_G$。所以观测预测任务中，较窄的中心图不仅在区间覆盖上吃亏，也在对整张分布的严格适当评分上付出可算代价。

## 习题

<div data-mb-exercise="ch54-ex01">

条件分布的均值恒为 0，标准差以相同概率取 1 或 3。求高斯重心和预测混合的方差。能否仅凭这两个方差相差很小，就宣布混合为高斯？

</div>

<div data-mb-exercise="ch54-ex02">

后验位置方差 $\tau^2$ 等于观测噪声方差 $\sigma^2$。写出重心的名义 $95\%$ 区间对下一条观测的实际后验预测覆盖，并用 $z_{0.975}\approx1.96$ 给出近似值。

</div>

<div data-mb-exercise="ch54-ex03">

后验位置以等概率取 $-a,a$（$a>0$），观测标准差固定为 $\sigma$。求重心和预测混合的均值与方差；用特征函数说明预测混合不可能是单一非退化高斯分布。

</div>

<div data-mb-exercise="ch54-ex04">

固定真实后验预测标准差 $s_F>0$。不作微分，用均方根不等式证明第 54.3 节的额外 CRPS 损失在且仅在 $s_G=s_F$ 时为零。

</div>

<div data-mb-exercise="ch54-ex05">

有人在后验位置不确定、噪声方差已知时逐分位数取平均，随后用该图给未来观测作区间。若其目标确实是概括典型条件分布与为下一次观察给概率，两件任务应分别报告什么？为什么不能靠改称“可信”将前者当作后者？

</div>
