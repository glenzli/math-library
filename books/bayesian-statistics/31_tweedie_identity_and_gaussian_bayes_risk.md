# 第三十一章　边际曲线的斜率，怎样给出单次观测的后验均值

一批传感器的真实零点不一样，每支只做一次带噪校准。某支的读数高，并不意味着它的真实零点有那么高；但把所有读数都往同一个平均值缩，又可能抹掉原本的两类仪器。这里可以先问一条不需要画出全部先验的关系：若知道众多读数汇成的边际密度，那么某支仪器读到 $y$ 之后，它的后验均值、方差能否从那条边际曲线上读出？对于已知方差的高斯噪声，答案只用曲线在 $y$ 处的一阶和二阶导数。

## 31.1　先验藏在卷积里，导数把它拉出来

取 $\Theta\sim G$，其中 $G$ 是实线上的概率分布，假设 $\mathbb E\Theta^2<\infty$。观测 $Y=\Theta+\varepsilon$，噪声 $\varepsilon$ 与 $\Theta$ 独立，服从 $N(0,\sigma^2)$，$\sigma>0$ 已知。记 $\phi_\sigma$ 为这个正态密度，$m$ 为 $Y$ 的边际密度：
$$
m(y)=\int\phi_\sigma(y-\theta)\,G(d\theta),\qquad s(y)=(\log m)'(y).
\tag{31.1}
$$
在这个模型里 $m(y)>0$，所有 $y$ 都可定义分数 $s(y)$。后验 $G_y$ 由高斯核乘 $G$ 再除以 $m(y)$ 得到，$G$ 不必有密度，也可以带原子。

**定理 31.1（Tweedie 恒等式）。** 给定观测 $y$，后验均值 $\delta_G(y)$ 和方差 $v_G(y)$ 满足
$$
\delta_G(y)=y+\sigma^2 s(y),\qquad
v_G(y)=\sigma^2+\sigma^4 s'(y)=\sigma^2\delta_G'(y).
\tag{31.2}
$$
所以 $\delta_G$ 非减。它未必是一个斜率不超过一的收缩函数；这个上界还需要边际密度的对数凹性等条件。

**证明。** 高斯核的一阶、二阶导数在整条实线上有界，因此能在积分号下对 $m$ 求导。对每个 $y$，
$$
\frac{m'(y)}{m(y)}
=\mathbb E\left[\frac{\Theta-y}{\sigma^2}\,\middle|\,Y=y\right],\qquad
\frac{m''(y)}{m(y)}
=\mathbb E\left[\frac{(y-\Theta)^2}{\sigma^4}-\frac1{\sigma^2}\,\middle|\,Y=y\right].
$$
第一式得均值。第二式减 $(m'/m)^2$ 就是 $(\log m)''$，右侧剩后验方差除 $\sigma^4$ 再减 $1/\sigma^2$；故得方差式。把均值式求导给出最后一个等号，非负方差推出单调。只有当 $s'(y)\le0$ 时方能由此推出 $\delta_G'(y)\le1$；边际对数若在某处向上弯，斜率便会大于一。

例如 $G$ 在 $-a,a$ 各有一半质量，则后验权比为 $\exp(2ay/\sigma^2)$，因此
$$
\delta_G(y)=a\tanh(ay/\sigma^2),\qquad
v_G(y)=a^2\bigl[1-\tanh^2(ay/\sigma^2)\bigr].
\tag{31.3}
$$
当两类中心间距很大，即 $a>\sigma$，中间的 $\delta_G'(0)=a^2/\sigma^2>1$。一个很小的正读数就可能使后验明显偏向正中心。这并不是计算反常；它表明「往均值缩」只是某些先验的形状，不能代替对边际曲线的检查。

## 31.2　后验均值究竟省了多少平方误差

对可测估计 $\delta$，定义先验平均平方风险 $R_G(\delta)=\mathbb E[(\delta(Y)-\Theta)^2]$，期望同时平均未知中心和观测噪声。它与把 $\Theta$ 固定后对每个参数逐点比较的风险不同。若 $G$ 已知，后验均值是对应的最优估计。

**定理 31.2（风险与边际分数能量）。** 定义 $I(m)=\int s(y)^2m(y)\,dy$，则
$$
R_G(\delta_G)=\sigma^2-\sigma^4 I(m),\qquad
R_G(\delta)-R_G(\delta_G)=\mathbb E[(\delta(Y)-\delta_G(Y))^2]
\tag{31.4}
$$
只要所比较的平方风险有限。且 $0<I(m)\le1/\sigma^2$，上界取等恰当 $G$ 是单点分布。若将某个固定函数 $\widehat s$ 代入估计 $\widehat\delta(y)=y+\sigma^2\widehat s(y)$，则额外风险恰为
$$
\sigma^4\int(\widehat s(y)-s(y))^2m(y)\,dy.
\tag{31.5}
$$

**证明。** 给定 $Y$，$\Theta-\delta_G(Y)$ 的条件均值为零。把 $\delta(Y)-\Theta$ 分成 $\delta(Y)-\delta_G(Y)$ 与 $\delta_G(Y)-\Theta$，交叉项的期望为零；这得到风险差。取 $\delta(Y)=Y$，其风险为 $\sigma^2$；(31.2) 又给 $\mathbb E(Y-\delta_G(Y))^2=\sigma^4 I(m)$，得到第一式和 $I(m)$ 的上界。若 $I(m)=0$，连续函数 $s$ 在正密度的整条实线上都须为零，这将使可积概率密度 $m$ 成为常数，矛盾。若 $I(m)=1/\sigma^2$，最优风险为零，即后验方差在几乎每个 $y$ 都为零。在任一这样的 $y$，同一倍数高斯核严格为正，后验和 $G$ 有相同的零测集；既然后验集中于一点，$G$ 也须集中于该点。反向显然成立。最后把 $\widehat\delta-\delta_G=\sigma^2(\widehat s-s)$ 代入风险差，就得到 (31.5)。

若 $\widehat s$ 从独立训练样本学到，用 (31.5) 时应先条件于训练样本，并对新的 $(\Theta,Y)$ 算风险；再对训练样本取平均。这个等式不会替你证明从一小批训练观测就能准确估导数。边际尾部读数少，而 $s=m'/m$ 又涉及相除；直接拟合稀疏尾点的导数可能很不稳。[下一章](32_gaussian_mixing_npmle_and_support_certificates.md)从边际模型本身入手，说明怎样在高斯卷积族内找一个可检查的混合拟合。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 若 $\Theta\sim N(2,3)$、$\sigma^2=1$ 且读数为 $6$，由边际正态的分数及其导数求后验均值和方差。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 两点先验在 $\pm2$ 各给一半，噪声方差为一。求 $\delta_G(0)$、$\delta_G'(0)$、$v_G(0)$。判断对足够小的正 $y$，后验均值在 $y$ 的哪一侧。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 若 $G=N(0,\tau^2)$，使用 (31.4) 求最优先验平均风险，并与共轭后验方差核对。$\tau^2$ 很大时会趋向什么值？

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 若有人把边际分数固定放大一倍，用 $\widehat s=2s$，计算对应估计的风险。与直接用 $Y$ 相比怎样？

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 设先验在 $0,3$ 分别给概率 $3/4,1/4$，噪声方差为一。在读数 $y=3/2$ 时求先验到后验的权重变化、后验均值及边际分数。这里的校正朝哪个方向？

</div>

## 继续阅读

Bradley Efron，[Tweedie’s Formula and Selection Bias](https://doi.org/10.1198/jasa.2011.tm11181)，2011，讨论了由许多弱信号估计边际分数的用法、局限及与选择偏差的关系。
