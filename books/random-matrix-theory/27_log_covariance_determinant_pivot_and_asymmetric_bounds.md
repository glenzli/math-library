# 第二十七章　不用等矩阵变大，能否给总体对数行列式一条误差区间

若想估计总体协方差的整体体积，样本对数行列式可以直接算，但它带着一个可计算的偏差。高斯模型提供了一个便利：扣除总体自己的对数行列式以后，剩余量的分布不再含未知协方差。因此既能用有限维分位数给精确区间，也能用更容易算的指数尾界给保守区间。两侧不会完全对称，因为极小的高斯残差比极大的残差更容易制造长对数尾。

## 27.1 扣除有限维偏差得到一个枢轴

令数据矩阵 $X=Z\Sigma^{1/2}$，其中 $Z$ 按[上一章](26_wishart_log_determinant_cumulants_and_gaussian_limits.md)为 $m\times n$ 标准实或复高斯矩阵，$\Sigma$ 为未知正定协方差，假设总体均值已知为零。样本协方差为 $\widehat\Sigma=X^*X/m$，总体目标为 $\theta=\log\det\Sigma$。行列式相乘给
$$
 \log\det\widehat\Sigma=\theta+L_{m,n}
$$
（右侧的 $L_{m,n}$ 只由 $Z$ 产生）。用（26.2）的精确均值构造
$$
 \widehat\theta=\log\det\widehat\Sigma-\mu_{m,n},\qquad
 D=\widehat\theta-\theta=L_{m,n}-\mu_{m,n}.
 \tag{27.1}
$$
这给无偏估计，且 $D$ 的分布不含未知参数。求这个独立对数 Gamma 和的分位数 $q_{\delta/2},q_{1-\delta/2}$，就得到覆盖为 $1-\delta$ 的区间
$$
 [\,\widehat\theta-q_{1-\delta/2},\ \widehat\theta-q_{\delta/2}\,].
 \tag{27.2}
$$
这里 $0<\delta<1$，各 Gamma 形状严格正，$D$ 有连续且处处正的实数密度，所以用相应分位数没有并列点的误差。无需把它预先近似成正态。

## 27.2 为什么右尾和左尾的界不同

记 $a_0=\min_j a_j=\kappa(m-n+1)$、$v=v_{m,n}$。对中心化的单份 $U_j$（见上章）记对数矩母函数为 $K_j(t)$，则 $K_j(0)=K_j'(0)=0$、$K_j''(t)=\psi_1(a_j+t)$（$t>-a_j$）。

**定理 27.1（有限维两侧尾界）。** 对任意 $x>0$，
$$
 \begin{aligned}
 \mathbb P(D\ge\sqrt{2vx})&\le e^{-x},\\
 \mathbb P(D\le-\sqrt{2vx}-x/a_0)&\le e^{-x}.
 \end{aligned}
 \tag{27.3}
$$

**证明。** 当 $t\ge0$ 时，（26.4）显示 $\psi_1(a_j+t)\le\psi_1(a_j)$。从零积分两次、再求和，得 $\log\mathbb Ee^{tD}\le vt^2/2$，指数 Markov 不等式给右尾。

对 $0\le s<a_0$，每一项分母满足
$a_j+\ell-s\ge(a_j+\ell)(1-s/a_0)$，故
$$
 \psi_1(a_j-s)\le \psi_1(a_j)(1-s/a_0)^{-2}.
$$
从零积分两次得到，对于 $0<t<a_0$，
$$
 \begin{aligned}
 \log\mathbb Ee^{-tD}
 &\le v\int_0^t(t-s)(1-s/a_0)^{-2}\,ds\\
 &=v a_0^2[-t/a_0-\log(1-t/a_0)]
 \le\frac{v t^2}{2(1-t/a_0)} .
 \end{aligned}
$$
最后一界由 $-u-\log(1-u)=\sum_{k\ge2}u^k/k\le u^2/[2(1-u)]$（$0\le u<1$）。在指数 Markov 界取 $t=w/(1+w/a_0)$，$w=\sqrt{2x/v}$；将阈值 $\sqrt{2vx}+x/a_0$ 代入后指数恰不超过 $-x$，给左尾。

左尾多出的线性项与最小 Gamma 形状有关。分布在靠近零处即使只有很少质量，$\log G_j$ 也可能在那里取很大的负值；当 $t\ge a_0$ 时，至少一份 $\mathbb EG_j^{-t}$ 已经发散。因此这不是简单地把右尾界左右各乘一个同样常数的问题。

取 $x=\log(2/\delta)$，由（27.3）与并集界，下面的保守区间至少有 $1-\delta$ 的覆盖：
$$
 [\,\widehat\theta-\sqrt{2vx},\
       \widehat\theta+\sqrt{2vx}+x/a_0\,].
 \tag{27.4}
$$
左尾的较大修正跑到了区间的右端，因为真实参数是从估计值中减去误差 $D$。

## 27.3 均值也从这批样本估时，少掉一个行自由度

若总体均值未知，先从每行减去样本均值。行空间的中心化矩阵 $I_m-\mathbf 1\mathbf 1^*/m$ 是秩 $m-1$ 的正交投影。对标准高斯行作一个正交（复情形用酉）变换，它可成为前 $m-1$ 行保留、后一行归零的投影；变换后的高斯行仍独立标准。因此只要 $m-1\ge n$，用 $m-1$ 归一化的中心化样本协方差，可将上面的样本行数整体换成 $m-1$。若仍用 $m$ 作除数，则对数行列式另加已知项 $n\log((m-1)/m)$，偏差更正时也必须把这一项计入。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 在 $n=1$ 的实情形，写出（27.1）的偏差校正。它如何与单变量高斯平方和的形状 $m/2$ 对应？

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 取实高斯 $m=20,n=10$、$\delta=0.05$。求 $a_0$，并用 $v$ 表示（27.4）两端各移动多少。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 对 $G\sim\operatorname{Gamma}(a,1)$，从零附近的密度直接证明 $\mathbb E G^{-t}$ 在 $t\ge a$ 时发散。这个事实怎样排除 $-D$ 对所有正 $t$ 具有有限的二次指数上界？

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 若 $m=10,n=4$，未知均值且中心化后仍按 $m$ 除，说明应以哪一个行数算（26.2），再加哪一个已知均值修正项。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 将总体协方差 $\Sigma$ 乘常数 $b>0$。用数据变换说明 $\widehat\theta,\theta$ 各怎么变，精确区间和保守区间的宽度是否需要重算。

</div>
