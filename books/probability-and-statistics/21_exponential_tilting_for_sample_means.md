# 第二十一章　样本均值的指数倾斜、大偏差与中偏差

中心极限定理描述样本均值在中心波动尺度上的极限，而均值超过固定偏差阈值的事件通常需要不同的尾概率估计。指数倾斜通过改变概率分布，使原分布下罕见的均值成为新分布下的典型取值；再由似然比换回原分布，得到尾概率的上、下界及其衰减率。

## 21.1 矩母函数与指数倾斜

设 $X_1,X_2,\ldots$ 独立同分布且非退化，均值 $\mu$、方差 $\sigma^2>0$。假定矩母函数在含零的开区间内有限，写
$$
\psi(\theta)=\log\mathbb E e^{\theta X_1},\qquad
I(a)=\sup_{\theta:\,\psi(\theta)<\infty}\{\theta a-\psi(\theta)\}.
$$
本章采用自然对数。对矩母函数有限域内部的 $\theta$，以
$dP_\theta(x)=e^{\theta x-\psi(\theta)}dP(x)$
定义指数倾斜后单个观测的概率分布。对样本和 $S_n=\sum_iX_i$，独立倾斜使全样本的密度比为
$$
\frac{dP_\theta^{\,n}}{dP^n}=e^{\theta S_n-n\psi(\theta)}.
$$
矩母函数有限域的内部允许在积分号下求导：在 $\theta$ 两侧选择仍位于有限域内部的参数，利用相应指数函数控制任意固定阶的 $|x|$ 幂与原指数函数的乘积。于是 $\psi'(\theta)=\mathbb E_\theta X$、$\psi''(\theta)=\operatorname{Var}_\theta(X)>0$。因此，可选择 $\theta$ 使倾斜分布的均值 $\psi'(\theta)$ 等于所考察的稀有事件的目标均值。

## 21.2 样本均值的右尾大偏差

**定理 21.1（可倾斜均值的右尾指数）。** 若存在有限域内的 $\theta>0$ 使 $a=\psi'(\theta)$，则
$$
\lim_n\frac1n\log\Pr(\bar X_n\ge a)=-I(a),\qquad I(a)=\theta a-\psi(\theta).
$$
左尾可对 $-X$ 作同样处理。该定理不直接给出单个格点、缩短区间或超出倾斜均值范围的事件的对数概率极限。

**证明。** 由指数 Markov 不等式得 $\Pr(\bar X_n\ge a)\le e^{-n(\theta a-\psi(\theta))}$。由 $\psi$ 的凸性及其在 $\theta$ 处的导数为 $a$，切线不等式在整个有限域上成立，故该参数达到 $I(a)$ 中的上确界。为证明下界，选取稍大的有限域内部参数 $\theta'>\theta$，使 $a'=\psi'(\theta')>a$。令 $\delta=(a'-a)/2>0$。由倾斜分布下的弱大数定律，事件 $\bar X_n\in[a'-\delta,a'+\delta]$ 的概率趋于一；该事件包含于所考察的右尾事件。由逆似然比变换，原分布下的概率至少为该倾斜概率与 $e^{-n(\theta'(a'+\delta)-\psi(\theta'))}$ 的乘积。取 $n^{-1}\log$ 的下极限，再令 $\theta'\downarrow\theta$，得到 $-I(a)$。将倾斜均值向右移动的目的是使整个高概率区间包含于目标事件。 $\square$

**例 21.2（出错比例从三成多升到三分之二）。** 对成功率 $p$ 的 Bernoulli 分布，$\psi(\theta)=\log(1-p+pe^\theta)$。若目标 $q>p$ 且 $q<1$，最优倾斜把新成功率恰调到 $q$，并给
$$
I(q)=q\log(q/p)+(1-q)\log((1-q)/(1-p)).
$$
这是以自然对数计的二元相对熵。当 $p=1/3,q=2/3$，$I(q)=\log 2/3$。这个指数不是用 Bernoulli 正态近似在远尾外推出来的。若 $X$ 有有限上确界 $b$，事件 $\bar X_n\ge b$ 则要求每一项等于 $b$，概率恰为 $\Pr(X=b)^n$（若无端点原子就是零）；这种端点需要单说。历史上的相关结果见 [Cramér 的原文英译](https://appliedmaths.sun.ac.za/~htouchette/archive/docs/cramer1.pdf)。

## 21.3 中偏差的渐近概率

**定理 21.3（右侧中偏差）。** 若 $t_n>0$、$t_n\to0$ 且 $\sqrt n\,t_n\to\infty$，则
$$
\lim_n\frac{\log\Pr(\bar X_n-\mu\ge t_n)}{n t_n^2}
=-\frac1{2\sigma^2}.
$$

**证明。** 把变量减去 $\mu$，于是 $\psi(0)=\psi'(0)=0$，近零有 $\psi(\theta)=\sigma^2\theta^2/2+O(\theta^3)$，以及 $\psi'(\theta)=\sigma^2\theta+O(\theta^2)$。上界取 $\theta=t_n/\sigma^2$，由 Markov 界得到所述上极限。下界固定 $\eta>0$，取唯一的小正参数 $\theta_n$ 使 $\psi'(\theta_n)=(1+\eta)t_n$；导数的展开给 $\theta_n=(1+\eta)t_n/\sigma^2+O(t_n^2)$。在倾斜律下，样本均值方差为 $\psi''(\theta_n)/n=O(1/n)$；Chebyshev 使其落在 $[t_n,(1+2\eta)t_n]$ 的概率趋于一，因为 $n t_n^2\to\infty$。由逆似然比变换，利用区间上端估计原分布下概率的指数下界，下极限至少为 $-(1+\eta)(1+3\eta)/(2\sigma^2)$。最后让 $\eta\downarrow0$，即得结论。 $\square$

因而，中心极限定理尺度的尾概率、中偏差尺度的对数概率，以及固定偏差幅度下的大偏差速率是不同的渐近结论。中偏差的正速率常数为方差倒数的一半，即 $1/(2\sigma^2)$，但固定幅度时通常用整条 $\psi$，不能只用其二阶展开。

## 习题

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 对 $X\sim\mathcal N(\mu,\sigma^2)$，求 $\psi$、使倾斜均值等于右尾阈值 $a>\mu$ 的参数 $\theta$，以及 $I(a)$。判断倾斜是否改变方差。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 对 $p=1/3$、$q=2/3$ 的 Bernoulli 例子，求 $\theta$ 与 $I(q)$。若 $n$ 不是 $3$ 的倍数，比较精确比例事件与右尾事件的概率及其指数衰减。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 比较均匀 $[0,1]$ 与 $\mathrm{Bernoulli}(p)$（$0<p<1$）在事件 $\bar X_n\ge1$ 上的概率，并分别计算 $\sup_{\theta\ge0}[\theta-\psi(\theta)]$。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 对公平 Bernoulli 变量，取 $t_n=c\,n^{-1/4}$（$c>0$）。按定理 21.3 求右尾对数概率的首项渐近式。若改成 $t_n=c\,n^{-1/2}$，用中心极限定理判断尾概率的极限。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 对有界非退化的 $X$，令 $b$ 为本质上确界。证明 $\psi'(\theta)\to b$ 当 $\theta\to\infty$。提示：利用靠近 $b$ 的正概率事件估计倾斜分布的归一化常数下界，并估计远离 $b$ 的事件的倾斜概率。

</div>
