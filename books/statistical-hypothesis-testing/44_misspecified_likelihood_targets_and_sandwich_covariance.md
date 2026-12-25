# 第四十四章　模型只用来拟合，标准误还能照模型算吗

考察一组测量时，常先拿一套便于计算的分布来拟合，再把估计量用于比较。例如用固定方差的正态模型求共同位置，即使观测从来没有服从这个分布，样本均值仍然估计总体均值。此时模型对点估计有用，却未必对标准误有用。关键是把两件事分开：拟合准则对参数偏移有多敏感，和真实数据让准则的斜率有多大波动。本章分别识别这两个矩阵，证明它们如何合成为估计量的方差，并指出把其中一个强行等同于另一个会漏掉什么。

## 44.1　似然的最大点是相对于真实分布的最优拟合

设 $X_1,\ldots,X_n$ 独立同分布于真实分布 $P$。用一族工作密度 $f_\theta$ 定义每条记录的准则 $\ell_\theta(x)=\log f_\theta(x)$，并令

$$
L(\theta)=\mathbb E_P\ell_\theta(X),\qquad
L_n(\theta)=\frac1n\sum_{i=1}^n\ell_\theta(X_i).
$$

定义目标 $\theta^\star$ 为 $L$ 的唯一内部最大点，并设估计量 $\widehat\theta$ 是相合的内部样本最大点。若 $P$ 有密度 $p$，相对熵分解有意义，则最大化 $L(\theta)$ 等价于最小化 $D(P\|f_\theta)$。即使 $P$ 没有相应的密度，只要 $L$ 存在，其最大点仍可定义。如果真实分布在模型族外，$\theta^\star$ 只是最贴近这个拟合准则的参数；它不一定等于某个仅凭数据定义的第三方科学量，识别这一步不能用标准误替代。

记 $g_\theta(x)=\nabla_\theta\ell_\theta(x)$、$H_\theta(x)=\nabla_\theta^2\ell_\theta(x)$。假设在 $\theta^\star$ 的一个邻域，准则二阶连续可微，期望可对 $\theta$ 作两次微分，样本 Hessian 局部一致趋于其连续总体期望。再设

$$
A=-\mathbb E_P H_{\theta^\star}(X)\succ0,\qquad
B=\operatorname{Var}_P(g_{\theta^\star}(X))
$$

且 $B$ 有限。$A$ 描述平均曲率，$B$ 描述在真实抽样机制下的得分波动；内部最大点保证 $\mathbb E_P g_{\theta^\star}(X)=0$。相合性与一致大数律是以下局部论证的前提，不是仅凭光滑就可以得出的结论。

## 44.2　一阶展开给出的三明治协方差

**命题 44.1（工作似然估计量的极限）。** 在上述条件下，

$$
\sqrt n(\widehat\theta-\theta^\star)
=A^{-1}\frac1{\sqrt n}\sum_{i=1}^n g_{\theta^\star}(X_i)+o_P(1)
\Longrightarrow\mathcal N(0,A^{-1}BA^{-1}).
$$

**证明。** 以 $\overline H_n$ 表示 $L_n$ 的 Hessian 在从 $\theta^\star$ 到 $\widehat\theta$ 的线段上的积分平均。样本一阶条件给

$$
0=\nabla L_n(\theta^\star)+\overline H_n(\widehat\theta-\theta^\star).
$$

相合性及局部一致收敛令 $\overline H_n\to_P -A$，所以高概率可逆，其逆趋于 $-A^{-1}$。另一方面，得分和的平方根尺度极限为中心 Gaussian，协方差 $B$，由独立同分布中心极限定理得到。将两式合并即得结论。∎

相应地，若 $H_\theta$ 和 $g_\theta g_\theta^\top$ 的经验均值也满足所需的局部一致大数律，就能用 $\widehat A=-n^{-1}\sum_iH_{\widehat\theta}(X_i)$、$\widehat B=n^{-1}\sum_ig_{\widehat\theta}(X_i)g_{\widehat\theta}(X_i)^\top$ 替代。大样本协方差估计为 $\widehat A^{-1}\widehat B\widehat A^{-1}/n$，不是 $\widehat A^{-1}$。这里的 $1/n$ 区分的是估计量本身与 $\sqrt n$ 误差的协方差。

若真实分布恰是 $f_{\theta^\star}$，并且可以在密度归一化积分号下微分两次，信息恒等式给出 $A=B$。具体而言，$\nabla_\theta^2 f_\theta=f_\theta(H_\theta+g_\theta g_\theta^\top)$，故对 $f_\theta$ 的二阶积分等于零时两项互相抵消。若真实 $P$ 不是被微分的密度，便不能改在 $P$ 下做同样的抵消。

## 44.3　正态拟合的方差可以错，但位置未必错

设真实数据均值为 $\mu$、方差为 $\tau^2>0$，使用工作模型 $\mathcal N(\theta,d^2)$ 且 $d^2$ 固定。由平方损失得到 $\theta^\star=\mu$，$\widehat\theta=\overline X$。工作得分是 $(X-\theta)/d^2$，工作对数准则的 Hessian 是 $-1/d^2$，所以

$$
A=1/d^2,\qquad B=\tau^2/d^4,\qquad A^{-1}BA^{-1}=\tau^2.
$$

严谨的结论不是模型能帮我们估计 $d^2$，而是点估计仍对准 $\mu$，其抽样波动却由真实的 $\tau^2$ 决定。这里可以用样本平方残差估计它。用固定的工作方差来报区间会把“我选了一个方便的拟合权重”误写成“我知道真实噪声的大小”。

## 习题

<div data-mb-exercise="ch44-ex01">

真实方差为 $9$，而用于拟合均值的工作正态方差为 $4$。求 $A,B$、三明治渐近方差和只用曲率时得到的渐近方差。两个标准误的比应是多少？

</div>

<div data-mb-exercise="ch44-ex02">

真实数据等概率取 $-1$ 和 $3$，用工作正态 $\mathcal N(\theta,1)$ 拟合。求总体目标与估计量的方差。真实分布没有相对于 Lebesgue 测度的密度是否妨碍这里定义目标？

</div>

<div data-mb-exercise="ch44-ex03">

对一个正确设定、允许积分内微分的模型，从 $\int f_\theta(x)\,dx=1$ 推导 $\mathbb E_\theta g_\theta(X)=0$ 和 $A=B$。指出推导哪一步不能移到任意真实 $P$ 下。

</div>

<div data-mb-exercise="ch44-ex04">

若已知 $\sqrt n(\widehat\theta-\theta^\star)$ 的极限协方差为 $V$，而报告的是线性量 $u^\top\theta$，给出估计误差的渐近标准误，并说明 $u^\top V u=0$ 时普通正态学生化会遇到什么困难。

</div>

<div data-mb-exercise="ch44-ex05">

作可逆重参数化 $\theta=C\beta$。写出 $\beta$ 参数下的 $A_\beta,B_\beta$，用矩阵代数说明三明治协方差是否按正常坐标变换规则变化。

</div>
