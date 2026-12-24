# 第二十一章　只有带噪的系数，能不能估计一个阈值的真实风险

同一份小波记录，用小阈值会留下更多噪声，用大阈值又会磨掉真实细节。第六章给过固定阈值的理论界，但若要在一份数据上比较几种阈值，并没有无噪的系数可供相减。高斯分布提供了一个入口：把未知量与观测误差的交叉项换成估计规则的导数。这样得到的是固定规则的无偏风险读数，而不是每一次实际误差的替代品。

## 21.1 在高斯密度上把未知的交叉项移走

沿用[第六章](06_orthogonal_wavelet_thresholding_and_risk.md)的有限正交模型：系数向量 $Y=\theta+\sigma Z$，其中 $Z$ 的 $m$ 个坐标为独立标准正态，$\sigma>0$ 已知。估计规则为 $\delta(Y)$，平方风险为 $R(\theta,\delta)=\mathbb E_\theta\|\delta(Y)-\theta\|_2^2$。正交逆变换保住这个误差；它就是重建信号的同一平方风险。

**定理 21.1（Stein 无偏风险估计）。** 令 $g(y)=\delta(y)-y$。假设 $g$ 至多多项式增长，每个 $g_i$ 沿第 $i$ 坐标的几乎每条直线局部绝对连续，且 $\mathbb E_\theta|\partial_i g_i(Y)|<\infty$。则
$$
 \operatorname{SURE}(\delta;Y)=
 \|\delta(Y)-Y\|_2^2+2\sigma^2\operatorname{div}\delta(Y)-m\sigma^2
 \tag{21.1}
$$
的期望恰等于 $R(\theta,\delta)$，这里 $\operatorname{div}\delta=\sum_i\partial_i\delta_i$。

**证明。** 展开 $\|\delta(Y)-\theta\|_2^2=\|g(Y)+(Y-\theta)\|_2^2$。纯噪声项的期望为 $m\sigma^2$。对第 $i$ 个交叉项，固定其余坐标，用 $Y_i$ 的边际密度 $q_i$。有 $(t-\theta_i)q_i(t)=-\sigma^2q_i'(t)$；在整条线上分部积分，端点项由高斯尾与多项式上界消失。所取切片绝对连续、导数可积，所以
$$
 \mathbb E_\theta[(Y_i-\theta_i)g_i(Y)]
       =\sigma^2\mathbb E_\theta[\partial_i g_i(Y)] .
$$
将等式相加，并用 $\operatorname{div}g=\operatorname{div}\delta-m$，即得 (21.1)。$\square$

这份等式由高斯模型和估计规则的正则性保证；即使 $\operatorname{SURE}$ 某一次为负，也不代表平方损失为负。经典推导可参阅 [Stein 的正态均值估计原文](https://doi.org/10.1214/aos/1176345632)。

## 21.2 把软阈值的风险读数写成可逐项检查的量

对固定阈值 $\lambda\ge0$，逐坐标取 $S_\lambda(y)=\operatorname{sgn}(y)(|y|-\lambda)_+$。这是连续的分段线性函数，除转折点外，导数在 $|y|>\lambda$ 时为一，另一段为零。绝对残差 $|S_\lambda(y)-y|$ 为 $\min(|y|,\lambda)$。因此固定阈值的 (21.1) 是
$$
 Q_Y(\lambda)=\sum_i\min(Y_i^2,\lambda^2)+
       2\sigma^2\#\{i:|Y_i|>\lambda\}-m\sigma^2 .
 \tag{21.2}
$$
高斯下固定阈值碰到某个 $|Y_i|$ 的概率为零，所以固定规则的期望不受端点指示约定影响。把同一份已观测数据代入后，若要在 (21.2) 中取最小，只需比较零与各个不同的 $|Y_i|$：在相邻采样绝对值之间，未截住的大项各贡献 $\lambda^2$，计数项固定，所以曲线向上或持平；到了端点会按严格不等式把对应计数删掉。最大绝对值以后的值恒定。

然而，最小的那个读数通常不再无偏估计**挑选之后**的风险。比如一个噪声坐标、$\theta=0$，只有两种备选：保留 $Y$，风险读数为 $\sigma^2$；或恒取零，风险读数为 $Y^2-\sigma^2$。最小化读数会在 $|Y|>\sqrt2\sigma$ 时选择保留。真实风险于是严格为正，但显示的最小风险读数其期望严格小于零：$Y^2-\sigma^2$ 本来期望为零，而取最小只会压低它，并在正概率事件上严格压低。用同一份样本选出最顺眼的读数，不能再把固定规则的无偏性搬过去。

## 21.3 为什么硬阈值不能只在两侧求一下导数

在单坐标中取硬阈值 $H_\lambda(y)=y\mathbf1_{\{|y|>\lambda\}}$，$\lambda>0$。在 $-\lambda$ 和 $\lambda$ 处都有大小为 $\lambda$ 的向上跳。记 $q_\theta$ 为 $N(\theta,\sigma^2)$ 密度；若分三段分部积分，内部端点没有互相抵消，而是给出两项：
$$
 \mathbb E_\theta[(Y-\theta)H_\lambda(Y)]
 =\sigma^2\mathbb E_\theta[H_\lambda'(Y)]
  +\sigma^2\lambda\bigl(q_\theta(-\lambda)+q_\theta(\lambda)\bigr).
 \tag{21.3}
$$
为看清符号，在每段把 $-\int H_\lambda q_\theta'$ 移成 $\int H_\lambda' q_\theta$ 加上端点项。合并相邻两段，在断点 $a$ 留下的是右极限减左极限，再乘 $q_\theta(a)$。这里的分段导数不包含这个跳跃。

所以直接把它的分段导数放进 (21.1)，得到的期望会少掉 $2\sigma^2\lambda(q_\theta(-\lambda)+q_\theta(\lambda))$。这笔缺账不是观测恰好等于断点才发生；恰恰是对全线的积分跨过了跳跃。软阈值连续是能够直接用 (21.2) 的关键之一。[下一章](22_block_james_stein_and_positive_part_shrinkage.md)改为看一组系数的联合长度，同样用风险等式计算补偿，只是导数要跟着整组一起算。

## 习题

<div data-mb-exercise="ch21-ex01">

**21.1　看起来没动输出，导数账仍要算。** 分别计算恒等规则 $\delta(y)=y$ 和恒零规则 $\delta(y)=0$ 的 SURE，并验证其期望等于对应风险。

</div>

<div data-mb-exercise="ch21-ex02">

**21.2　为这一份记录找候选阈值。** 若 $\sigma=1$、$Y=(-3,-1/2,2,1/4)$，逐一计算 (21.2) 在候选阈值的读数，找出使这个**样本读数**最小的阈值。

</div>

<div data-mb-exercise="ch21-ex03">

**21.3　已知各坐标的噪声尺度不同。** 假设 $Y_i$ 独立、$Y_i\sim N(\theta_i,\sigma_i^2)$，所有 $\sigma_i>0$ 已知，仍采用普通欧氏平方损失。写出定理 21.1 对应的无偏估计，并给逐坐标软阈值 $\lambda_i$ 的公式。

</div>

<div data-mb-exercise="ch21-ex04">

**21.4　同一份数据选优后，两个偏差究竟是多少。** 在第 21.2 节单坐标、$\theta=0$ 的例子中，记 $a=\sqrt2$，标准正态密度为 $\phi$、右尾概率为 $\overline\Phi$。求最终挑选规则的真实风险以及所显示的最小读数的期望。

</div>

<div data-mb-exercise="ch21-ex05">

**21.5　硬阈值漏项的大小。** 单坐标、$\theta=0$，令 $a=\lambda/\sigma$。用 (21.3) 求真实风险减去朴素风险读数期望的差，并说明它为何为正。

</div>
