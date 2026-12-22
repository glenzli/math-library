# 第十章　每个方向的方差都估得好，整张协方差才算估得好

估一张协方差矩阵不只是估每个坐标的方差。一个后续算法可能根据样本挑出误差最大的线性组合。[第九章](09_sample_cca_and_ridge_regularization.md)在固定维数下用了样本协方差的一致性；现在把维数也放进误差界，分清矩阵为何可能不可逆、又何时能放心使用它的逆。先修为高斯向量、谱分解及 Markov 不等式。

## 10.1 从一个方向的平方和出发

设 $X_1,\ldots,X_n$ 独立服从 $N_p(0,\Sigma)$，总体均值已知为零，$\Sigma$ 可为半正定。定义 $\widehat\Sigma=n^{-1}\sum_iX_iX_i^{\mathsf T}$。对单位向量 $u$，若 $\sigma_u^2=u^{\mathsf T}\Sigma u>0$，则
$n u^{\mathsf T}\widehat\Sigma u/\sigma_u^2\sim\chi_n^2$；若 $\sigma_u^2=0$，该方向数据恒为零，无须做比值。

**引理 10.1（平方和的双侧界）。** 若 $Q\sim\chi_n^2$、$t>0$，则
$$
\Pr(Q-n\ge 2\sqrt{nt}+2t)\le e^{-t},\qquad
\Pr(n-Q\ge 2\sqrt{nt})\le e^{-t}.
$$

**证明。** 高斯积分给 $\mathbb E e^{\lambda Q}=(1-2\lambda)^{-n/2}$（$\lambda<1/2$）。对 $0\le\lambda<1/2$，不等式 $-\log(1-x)-x\le x^2/[2(1-x)]$（积分 $s/(1-s)$）给
$\log\mathbb E e^{\lambda(Q-n)}\le n\lambda^2/(1-2\lambda)$。置 $a=\sqrt{t/n}$ 和 $\lambda=a/(1+2a)$，指数 Markov 指数至多
$n\lambda^2/(1-2\lambda)-n\lambda(2a+2a^2)=-t$。下尾用 $x-\log(1+x)\le x^2/2$（积分 $s/(1+s)$），得 $\log\mathbb E e^{-\lambda(Q-n)}\le n\lambda^2$，取 $\lambda=a$ 即得。 $\square$

这类平方和界的历史来源参见 [Laurent 与 Massart](https://doi.org/10.1214/aos/1015957395)。这里的证明只用等权高斯平方和。

## 10.2 单位球面不用逐方向检查

对称矩阵 $A$ 的算子范数满足 $\|A\|_{\rm op}=\sup_{\|u\|_2=1}|u^{\mathsf T}Au|$。取一组球面上的点，使每个单位向量到其中至少一点的欧氏距离不超过 $\delta$，称为一张 $\delta$-网。可取点数至多 $(1+2/\delta)^p$：挑一个互相距离 $>\delta$ 的极大点集，半径 $\delta/2$ 的开球互不相交，并且全落在半径 $1+\delta/2$ 的球里。体积比给出点数上界；若还有未覆盖点就可加入，故极大集是网。

若 $u,v$ 是单位向量且 $\|u-v\|_2\le\delta$，比较两项得
$$
|u^{\mathsf T}Au-v^{\mathsf T}Av|
\le |(u-v)^{\mathsf T}Au|+|v^{\mathsf T}A(u-v)|
\le 2\delta\|A\|_{\rm op}.
$$
当 $\delta=1/4$，所以 $\|A\|_{\rm op}\le2\max_{v\in\mathcal N}|v^{\mathsf T}Av|$，网的点数至多 $9^p$。等会儿直接为网里的有限多个方向分配总失败概率。

**定理 10.2（高斯协方差的算子误差）。** 对 $s>0$，以至少 $1-2e^{-s}$ 的概率，
$$
\|\widehat\Sigma-\Sigma\|_{\rm op}
\le 4\|\Sigma\|_{\rm op}\left(\sqrt{\frac{p\log9+s}{n}}+\frac{p\log9+s}{n}\right).
$$

**证明。** 在网中任一方向，取 $t=p\log9+s$，引理 10.1 把超出 $2\sigma_v^2(\sqrt{t/n}+t/n)$ 的绝对偏差概率控制在 $2e^{-t}$。若方向方差为零，误差恒为零，结论也成立。以 $\|\Sigma\|_{\rm op}$ 上界 $\sigma_v^2$，再对不超过 $9^p$ 个方向取并集。除总概率 $2e^{-s}$ 的坏事件外，所有网点的偏差同时受控。最后使用从网到算子范数的因子 $2$。 $\square$

较粗的球面网已经能看出维数与样本量之比如何进入控制。在 $\|\Sigma\|_{\rm op}$ 一致有界且 $p/n\to0$ 时，可选同时满足 $s\to\infty,\ s/n\to0$ 的参数，得到算子误差依概率趋零。相反，若 $\Sigma=I_p$ 且 $p>n$，$\widehat\Sigma$ 至少有一个零特征值：取对应单位向量，立即有 $\|\widehat\Sigma-I_p\|_{\rm op}\ge1$。这个反例是秩限制，不是某一项方差估得不准。

## 10.3 用岭参数隔开不可逆的边界

对半正定矩阵 $A,B$ 和 $\lambda>0$，预解算子恒等式给
$$
(A+\lambda I)^{-1}-(B+\lambda I)^{-1}
=(A+\lambda I)^{-1}(B-A)(B+\lambda I)^{-1}.
$$
两侧逆各自的范数至多 $1/\lambda$，故逆矩阵之差至多 $\|A-B\|_{\rm op}/\lambda^2$。岭参数保证样本一侧存在逆，但这个界比较的是**两个都加岭的逆**。若目标是没有加岭的 $\Sigma^{-1}$，还要假设总体正定并计算岭偏差；不能把保证可逆误写成无偏估计总体的逆。下一章改用协方差自身的平方损失，考察另一种正则化取舍。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 把网的半径换成任意 $0<\delta<1/2$，写出由网点二次型控制算子范数的一般因子，以及球面网的点数上界。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 给定 $0<\epsilon\le1$、$0<\eta<1$，证明 $n\ge 64[p\log9+\log(2/\eta)]/\epsilon^2$ 足以保证算子误差不超过 $\epsilon\|\Sigma\|_{\rm op}$，概率至少 $1-\eta$。这是否给出了必要样本数？

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 若总体是 $I_p$，求用已知零均值和用样本均值居中时，样本协方差各自的秩上界。什么时候这个上界就能推出算子误差至少为 $1$？

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 若 $\Sigma\succeq mI$、$m>0$，证明岭偏差 $\|(\Sigma+\lambda I)^{-1}-\Sigma^{-1}\|_{\rm op}$ 至多 $\lambda/[m(m+\lambda)]$，再与第 10.3 节合并给出一个总误差界。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 设高斯均值未知、$n\ge2$。用一个将常数向量对齐第一坐标的正交变换，证明分母用 $n-1$ 的中心化协方差的分布等同于 $n-1$ 个独立零均值高斯向量的二阶矩平均。

</div>
