# 第十四章　知道干净分布是高斯，为什么中位数能更准

只有方差上界时，干净分布可以把少量质量放到很远处。这解释了上一章为什么出现污染比例的平方根。如果干净分布已知是一条固定宽度的高斯曲线，改变中心必然把所有分位数一起平移，不能只制造一颗很远的尾部原子。此时同样的污染比例允许的中心移动小得多。这个差别可由两条高斯曲线的重叠面积精确算出，样本中位数也能在不识别污染来源的情况下利用它。

## 14.1 两条等宽高斯曲线的交点在哪儿

设干净模型 $P_\mu=\mathcal N(\mu,\sigma^2)$，其中 $\mu\in\mathbb R,\ \sigma>0$ 固定。用 $\Phi,\phi$ 表示标准正态分布函数和密度，观察律 $H=(1-\epsilon)P_\mu+\epsilon Q$ 仍允许任意污染律 $Q$。

**命题 14.1（等宽正态律的全变差）。** 有
$$
\operatorname{TV}(P_{\mu_0},P_{\mu_1})
=2\Phi\!\left(\frac{|\mu_1-\mu_0|}{2\sigma}\right)-1. \tag{14.1}
$$

**证明。** 若均值相同即为零。设 $\mu_1>\mu_0$，两条密度相等当且仅当到两中心的距离相同，即在 $a=(\mu_0+\mu_1)/2$ 相交。左半线密度 $p_0$ 更大，右半线相反。全变差是密度差正部的积分，故是 $\mathbb P_{\mu_0}(X\le a)-\mathbb P_{\mu_1}(X\le a)$。标准化后两端 $\Phi$ 的实参数分别是 $z=(\mu_1-\mu_0)/(2\sigma)$ 及 $-z$，用 $\Phi(-z)=1-\Phi(z)$ 得（14.1）。

## 14.2 总体中位数达到精确污染半径

**定理 14.2（高斯位置的总体最坏半径）。** 对 $0<\epsilon<1/2$，令
$$
z_\epsilon=\Phi^{-1}\!\left(\frac{1}{2(1-\epsilon)}\right).
$$
已知整份混合律 $H$ 时，绝对误差的最小最坏半径为 $\sigma z_\epsilon$，且取 $H$ 的任一中位数即可达到这个水平。固定 $\sigma$ 并让 $\epsilon\downarrow0$，有 $z_\epsilon=\sqrt{\pi/2}\,\epsilon+O(\epsilon^2)$。

**证明。** 将（14.1）代入（13.1），可重叠的最大均值差为 $2\sigma z_\epsilon$，因为
$(1+\epsilon/(1-\epsilon))/2=1/[2(1-\epsilon)]$。以这两个均值为端点可构造同一个 $H$，因此任一估计在最坏情形的绝对误差至少是半距。对中位数 $m$，以 $H(m^-)$ 和 $H(m)$ 分别表示 $m$ 左侧与含 $m$ 的累计质量，有 $H(m^-)\le1/2\le H(m)$。由于干净高斯分布函数连续，
$$
(1-\epsilon)\Phi((m-\mu)/\sigma)\le H(m^-)\le1/2,\qquad
1/2\le H(m)\le(1-\epsilon)\Phi((m-\mu)/\sigma)+\epsilon .
$$
故该 $\Phi$ 值在 $[(1/2-\epsilon)/(1-\epsilon),\,1/(2(1-\epsilon))]$ 内，两端互补。取反函数并用对称性得 $|m-\mu|\le\sigma z_\epsilon$。最后在 $1/2$ 展开 $\Phi^{-1}$，导数为 $1/\phi(0)=\sqrt{2\pi}$，而右端分位点超过 $1/2$ 的量为 $\epsilon/2+O(\epsilon^2)$，即得展开。本章较好的线性污染阶依赖已知的高斯形状，不与只有方差约束时的平方根界矛盾。

## 14.3 有限样本只需核对左右两个计数

**命题 14.3（样本中位数的有限概率界）。** 设 $Y_1,\ldots,Y_n$ 独立来自上述 $H$，$0<\delta<1$，令
$$
b_n=\sqrt{\frac{\log(2/\delta)}{2n}},\qquad
z_{\epsilon,n}=\Phi^{-1}\!\left(\frac{1/2+b_n}{1-\epsilon}\right).
$$
若 $b_n+\epsilon<1/2$，则以至少 $1-\delta$ 的概率，所有样本中位数 $\widehat m$ 同时满足
$$
|\widehat m-\mu|\le \sigma z_{\epsilon,n}. \tag{14.2}
$$

**证明。** 写 $x_+=\mu+\sigma z_{\epsilon,n}$、$x_-=\mu-\sigma z_{\epsilon,n}$。由混合模型 $H(x_+)\ge(1-\epsilon)\Phi(z_{\epsilon,n})=1/2+b_n$，而 $H(x_-^-)\le(1-\epsilon)\Phi(-z_{\epsilon,n})+\epsilon=1/2-b_n$。若某个样本中位数大于 $x_+$，则样本中至多半数不大于 $x_+$，否则那点以上不可能是中位数；若某个样本中位数小于 $x_-$，则至少半数严格小于 $x_-$。两个计数均为独立样本的 Bernoulli 和。分别对 $\mathbf1_{\{Y_i\le x_+\}}$ 用下尾 Hoeffding 界，对 $\mathbf1_{\{Y_i<x_-\}}$ 用上尾 Hoeffding 界，每个坏事件概率都不超过 $e^{-2n b_n^2}=\delta/2$。用并集上界即得。低端用了严格不等式计数，以免污染在阈值处有点质量时误换累计概率。

当 $\epsilon+b_n$ 很小时，（14.2）的半径是 $\sigma[\epsilon+b_n]$ 的常数倍；没有必要把 $\sigma$ 或 $\epsilon$ 提供给中位数算法本身，但计算这个误差证书需要相应的模型条件。若 $b_n+\epsilon\ge1/2$，所用分位点可能达到一，本证明便不给有限的界。

### 延伸阅读

[Huber 的污染位置模型后续研究](https://sites.ualberta.ca/~dwiens/home%20page/pubs/epsiloncontamination.pdf#page=1) 讨论的是更一般的稳健位置和 M 估计问题。这里辨识的参数是干净高斯的中心，损失是绝对误差；不从总体半径推断中位数在所有有限样本损失下都是唯一最优。

## 习题

<div data-mb-exercise="ch14-ex01">

**14.1** 取 $P_0=\mathcal N(0,1),\ P_1=\mathcal N(2,1)$。求全变差距离和使它们共享观察律所需的最小 $\epsilon$，并说明利用的是哪一个分割点。

</div>

<div data-mb-exercise="ch14-ex02">

**14.2** 将污染律取为点质量 $\delta_M$，其中 $M>\mu+\sigma z_\epsilon$。证明观察律的中位数恰为 $\mu+\sigma z_\epsilon$，说明中位数上界如何被达到。

</div>

<div data-mb-exercise="ch14-ex03">

**14.3** 取 $\epsilon=1/10$。写出高斯已知宽度模型与只知方差上界模型的两个精确总体半径。再比较 $\epsilon\downarrow0$ 时二者的阶，说明多出的模型信息限制了哪一种变化。

</div>

<div data-mb-exercise="ch14-ex04">

**14.4** 用（14.2）给 $n=400,\ \epsilon=0.10,\ \delta=0.05$ 时的误差半径（按 $\sigma$ 作单位），先验证分位点参数小于一。

</div>

<div data-mb-exercise="ch14-ex05">

**14.5** 希望按（14.2）的保证将误差控制在 $z\sigma$ 内，失败概率不超过 $\delta$，其中 $z>0$。给一个充分样本量条件，并说明 $z\le z_\epsilon$ 为什么不能靠这个界保证任意有限样本达标。

</div>
