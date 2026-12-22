# 第十一章　用拟合过的模型复演数据，尾概率怎样读

一个模型能把观测平均值拟合得很好，却可能在模拟时几乎产生不了那么多极端观测。此时有用的不是再列一遍参数后验，而是让模型复演一次数据，比较事先选好的特征。这里要分清：后验预测尾概率是一个诊断值，但拿同一数据拟合和比较后，它一般不是均匀校准的经典检验量。

## 11.1 选择特征，再定义一份可比较的复演

给定正规先验 $\Theta\sim\Pi$ 和观测模型 $Y\mid\Theta=\theta\sim P_\theta$。让 $Y^{\mathrm{rep}}\mid\Theta$ 与 $Y$ 独立同分布；观察 $Y=y$ 后，这就相当于先从后验抽参数，再按相同实验设置模拟。定义实值特征 $D(y,\theta)$，例如一段观测的最大残差。特征可以依赖参数，但比较同一对数据时须使用同一个参数抽样值。为简化并列处理，此处假设给定 $\theta$ 后 $D(Y,\theta)$ 的分布函数连续，对先验几乎处处成立。

写
$$
U(y,\theta)=\Pr_\theta\{D(Y^{\mathrm{rep}},\theta)\ge D(y,\theta)\},\qquad
p(y)=\mathbb E[U(Y,\Theta)\mid Y=y].
$$
后验模拟时，对每次抽出的 $\theta$ 可复演一次并记录是否超过，或如果误差分布简单，直接算 $U(y,\theta)$ 再平均。$p(y)$ 小意味着观测特征在这种复演中偏大；大意味着偏小。它检的是选定的特征，而不是「整个模型正确的概率」。

## 11.2 条件平均保留中心，却压缩尾部信息

**定理 11.1（后验预测尾概率的凸序界）。** 在先验及数据模型共同产生的联合概率下，$U(Y,\Theta)$ 服从 $[0,1]$ 均匀分布，且
$$
\mathbb E[p(Y)]=\tfrac12,\qquad
\mathbb E[\varphi(p(Y))]\le\int_0^1\varphi(u)\,du
$$
对任意有限凸函数 $\varphi$（在 $[0,1]$ 上）成立。特别地，当 $0<\alpha\le1/2$ 时，
$\Pr(p(Y)\le\alpha)\le 2\alpha$、$\Pr(p(Y)\ge1-\alpha)\le2\alpha$。

**证明。** 给定参数，令 $F_\theta$ 是连续特征分布函数，则 $U=1-F_\theta(D(Y,\theta))$，由概率积分变换为均匀分布；因此混合各 $\theta$ 后依然均匀。$\mathbb Ep=\mathbb EU$，条件 Jensen 给所述凸序不等式。设 $\varphi(x)=(t-x)_+$，取 $t=2\alpha$。在 $p\le\alpha$ 上，$(t-p)_+\ge t-\alpha=\alpha$，故
$$
\alpha\Pr(p\le\alpha)\le\mathbb E[(t-p)_+]\le\int_0^1(t-u)_+du
=t^2/2 .
$$
代入得 $2\alpha$；换成 $1-p=\mathbb E[1-U\mid Y]$ 即得另一端。 $\square$

不等式比较的是**先验生成整个实验**时的分布，不保证每个固定真实参数下都成立。凸序使方差不增，但也不意味着任一单端阈值都不超过该阈值本身：这里只得上界 $2\alpha$。关于这类尾概率的原始讨论见 [孟晓犁](https://doi.org/10.1214/aos/1176325622)。

## 11.3 一个正常高斯模型也会产生不均匀的尾概率

**例 11.2。** $\Theta\sim N(0,\tau^2)$，$Y\mid\Theta\sim N(\Theta,\sigma^2)$，其中 $\sigma,\tau>0$，取特征 $D(y,\theta)=y$。设 $a=\tau^2/(\tau^2+\sigma^2)$。将似然和先验的指数配方得到
$\Theta\mid Y=y\sim N(ay,a\sigma^2)$，所以
$$
Y^{\mathrm{rep}}\mid Y=y\sim N(ay,(1+a)\sigma^2),\qquad
p(y)=1-\Phi\!\left(\frac{(1-a)y}{\sigma\sqrt{1+a}}\right).
$$
这里 $\Phi$ 是标准正态分布函数。在先验生成的实验下 $Y\sim N(0,\sigma^2/(1-a))$，因而 $p(Y)$ 同分布于
$\Phi(-dZ)$，$Z\sim N(0,1)$，$d=\sqrt{(1-a)/(1+a)}<1$。例如 $\alpha<1/2$ 时，
$\Pr(p(Y)\le\alpha)=1-\Phi(\Phi^{-1}(1-\alpha)/d)<\alpha$。模型完全正确也会较少出小尾概率：复演数据的中心 $ay$ 已经被观测 $y$ 拉过去了一部分。

本章的尾概率只看特征与复演的差别，不能用一个数字代替对整个数据的检查。例如最大残差正常时，各组残差仍可能一起偏正。是否要用留出的数据检验预测，是另一个问题；下一章把「用过的观测」与「真正留出的观测」分开。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 用全方差公式证明 $\operatorname{Var}(p(Y))\le1/12$，并给出取等条件。这是在联合模型下还是对每个固定参数分别成立？

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 在例 11.2 令 $\tau=\sigma$，求 $d$ 并写出小尾概率阈值 $0.05$ 的真实越界概率。令 $\tau/\sigma$ 趋零或趋于无穷，分别描述 $p(Y)$ 的极限分布。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 若参数已知，$Y,Y^{\mathrm{rep}}$ 均为公平 Bernoulli，取特征 $Y$。先求直接使用「不小于」得到的尾概率分布，再引入独立均匀 $W$，将尾概率写成 $\Pr(Y^{\mathrm{rep}}>Y\mid Y)+W\Pr(Y^{\mathrm{rep}}=Y\mid Y)$，核对它是否均匀。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 用定理 11.1 分别界定两端，给出 $\Pr(|p(Y)-1/2|\ge 1/2-\alpha)$ 的上界。若希望这个联合模型下的两端概率至多 $0.05$，本定理能保证的一个 $\alpha$ 是多少？

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 设 $\Theta$ 与 $Y$ 独立且均匀于 $[0,1)$，定义 $D(y,\theta)=(y+\theta)\bmod1$。求每个 $y$ 的后验预测尾概率，并说明这与定理 11.1 关于 $U$ 的均匀结论为何不矛盾。

</div>
