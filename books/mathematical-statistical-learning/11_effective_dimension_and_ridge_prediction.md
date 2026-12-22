# 第十一章　岭回归压掉了哪些方向，偏差又留在哪里

如果某个特征方向在试验里几乎没有波动，普通回归要用一个很小的方差数来除，估出的参数可能很大。岭回归把这个除数往上抬，压住噪声，也会抹掉一点真实信号。本章在一个固定设计上直接算清两笔账，并把这里的方差谱与[上一章](10_covariance_spectrum_and_local_complexity.md)的局部谱联系起来。

## 11.1 固定特征设计，随机的是响应噪声

设固定设计矩阵 $X$ 有 $n$ 行、$d$ 列，观测 $Y=Xw_*+\varepsilon$，其中噪声均值为零，协方差为 $\sigma^2I_n$。令 $A=X^{\mathsf T}X/n$，特征值为 $s_j\ge0$，把 $w_*$ 的对应坐标记为 $\theta_j$。对 $\lambda>0$，最小化 $n^{-1}\|Y-Xw\|^2+\lambda\|w\|^2$ 所得为
$\widehat w_\lambda=(A+\lambda I)^{-1}X^{\mathsf T}Y/n$。这里预测误差只在**相同的设计点**计量，即 $n^{-1}\|X(\widehat w_\lambda-w_*)\|^2$。

**定理 11.1（设计条件下的精确岭风险）。** 在上述模型下，
$$
\mathbb E\frac1n\|X(\widehat w_\lambda-w_*)\|^2
=\sum_j s_j\left(\frac{\lambda}{s_j+\lambda}\right)^2\theta_j^2
+\frac{\sigma^2}{n}\sum_j\left(\frac{s_j}{s_j+\lambda}\right)^2.
$$

**证明。** 令 $\eta=X^{\mathsf T}\varepsilon/n$，则 $\mathbb E\eta=0$、$\operatorname{Cov}(\eta)=\sigma^2 A/n$。岭估计误差为
$$
\widehat w_\lambda-w_*=-\lambda(A+\lambda I)^{-1}w_*+(A+\lambda I)^{-1}\eta .
$$
在 $A$ 的特征基下，第 $j$ 个误差坐标的偏差为 $-\lambda\theta_j/(s_j+\lambda)$，方差为 $\sigma^2 s_j/[n(s_j+\lambda)^2]$；训练设计的预测平方以 $s_j$ 为权重相加。即使误差向量不高斯，均值、协方差的计算也足以给这个平方损失公式。 $\square$

几个很小的 $s_j$ 不一定使预测风险很大：即使参数那一维估得不稳，训练设计只给其很小的预测权重。但如果新输入恰好沿这样的方向出现，就不该沿用原设计的尺度。这就是「条件于设计的方差」与「新样本上的泛化误差」的界线。

## 11.2 有效维数不是硬数过线的方向

对半正定矩阵 $A$，记
$$
d_{\rm eff}(\lambda)
=\operatorname{tr}[A(A+\lambda I)^{-1}]
=\sum_j\frac{s_j}{s_j+\lambda}.
$$
它把强方向计入接近一份，把弱方向按小比例计入。岭预测方差中的每项是这个份额的平方，故
$$
\sum_j\left(\frac{s_j}{s_j+\lambda}\right)^2
\le d_{\rm eff}(\lambda),\qquad
\tfrac12\min(1,s_j/\lambda)\le\frac{s_j}{s_j+\lambda}\le\min(1,s_j/\lambda).
$$
后一行直接对 $s_j\le\lambda$ 和 $s_j\ge\lambda$ 分情形成立。若用某个固定协方差 $\Sigma$ 的谱来代入（例如上一章的总体谱），设 $\lambda=r/R^2$，则
$r\,d_{\rm eff}(\lambda)\le S(r)\le2r\,d_{\rm eff}(\lambda)$。这说明两处都数到了同一套按谱折算的方向，不能由它推出总体与样本的 $d_{\rm eff}$ 相同。核岭的有效维数与风险研究可参看 [Caponnetto 与 De Vito](https://devitoernesto.github.io/pub_files/optimal_rates.pdf)。

另一方面，$s\lambda^2/(s+\lambda)^2\le\lambda/4$，因为 $(s+\lambda)^2\ge4s\lambda$。因此偏差平方至多 $\lambda\|w_*\|^2/4$；加大 $\lambda$ 能压低估计方差，却不能说总体风险一定跟着减小。偏差界最紧的方向是 $s=\lambda$，不是特征值最大的方向。

**例 11.2。** 若 $A$ 的特征值是 $4,1$，$w_*$ 的两个坐标都是 $1$，取 $\lambda=1$、$\sigma^2/n=1/10$，偏差平方为 $4/25+1/4=0.41$，方差为 $(16/25+1/4)/10=0.089$。尽管此刻有 $d_{\rm eff}=0.8+0.5=1.3$，方差实际只计入 $0.89$ 个方向的噪声权重。因此有效维数适合给保守尺度，不必强行当成精确风险。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 对例 11.2 求岭估计的总设计风险，再与同一设计上不加岭（$\lambda=0$）的最小二乘预测风险比较。这个例子中收缩为何反而更差？

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 若 $A$ 的特征值为 $9,1,0$，求 $\lambda=1$ 时的有效维数和方差谱和，并求有效维数在 $\lambda\downarrow0$ 与 $\lambda\to\infty$ 时的极限。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 不用求导证明偏差平方的系数 $s\lambda^2/(s+\lambda)^2$ 最大为 $\lambda/4$。什么条件下整个偏差平方等于 $\lambda\|w_*\|^2/4$？

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 只有一个训练特征行 $(1,0)$，真实参数为 $(0,1)^{\mathsf T}$，且无噪声。求岭估计、原设计预测误差和在新特征行 $(0,1)$ 的预测误差，解释定理 11.1 为什么不会矛盾。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 只有一个非零谱方向，特征值为 $s>0$，真实参数坐标为 $\theta\ne0$，$\sigma^2>0$。求使定理 11.1 的风险最小的正岭参数。若 $\theta=0$，正岭参数是否仍有有限最小点？

</div>
