# 第二十一章　均值偏得很远，正态误差条还够用吗

一台仪器的长期平均读数通常很稳定。如果只问高出一条小误差线的概率，中心极限定理往往够用；若问平均值会不会高出一个固定的明显幅度，事件可能稀少到普通正态近似并不负责这一尺度。为了算出这种尾部的主要代价，可以暂时换一个分布，让原本罕见的均值变成新分布的日常读数。最后把概率换回原来那套账，既得到上界，也能检查它是否真有正确的衰减速度。

## 21.1 先给稀少的观测重新加权

设 $X_1,X_2,\ldots$ 独立同分布且非退化，均值 $\mu$、方差 $\sigma^2>0$。假定矩母函数在含零的开区间内有限，写
$$
\psi(\theta)=\log\mathbb E e^{\theta X_1},\qquad
I(a)=\sup_{\theta:\,\psi(\theta)<\infty}\{\theta a-\psi(\theta)\}.
$$
本章用自然对数。取在矩母函数有限域内部的 $\theta$，以
$dP_\theta(x)=e^{\theta x-\psi(\theta)}dP(x)$
定义倾斜后的单次分布。对和 $S_n=\sum_iX_i$，独立倾斜使全样本的密度比为
$$
\frac{dP_\theta^{\,n}}{dP^n}=e^{\theta S_n-n\psi(\theta)}.
$$
在有限域内部可以对指数积分求导：在 $\theta$ 两侧再留出一个正间隔，任意固定次的 $|x|$ 幂都可以被这两侧的指数吸收。于是 $\psi'(\theta)=\mathbb E_\theta X$、$\psi''(\theta)=\operatorname{Var}_\theta(X)>0$。这给选择 $\theta$ 的办法：让 $\psi'(\theta)$ 对准要观察的稀有均值，而不是盲目把右尾都放大同样比例。

## 21.2 同一个参数把上界和下界对齐

**定理 21.1（可倾斜均值的右尾指数）。** 若存在有限域内的 $\theta>0$ 使 $a=\psi'(\theta)$，则
$$
\lim_n\frac1n\log\Pr(\bar X_n\ge a)=-I(a),\qquad I(a)=\theta a-\psi(\theta).
$$
左尾可对 $-X$ 作同样处理。定理不把任意格点概率、小段区间概率或超出倾斜均值范围的事件都自动换成这个公式。

**证明。** 指数 Markov 界给 $\Pr(\bar X_n\ge a)\le e^{-n(\theta a-\psi(\theta))}$。由于 $\psi$ 凸且在 $\theta$ 的导数为 $a$，切线不等式在整个有限域成立，因此这里正达到 $I(a)$。为得相反方向，取稍大的有限域内参数 $\theta'>\theta$，它使 $a'=\psi'(\theta')>a$。令 $\delta=(a'-a)/2>0$。在新分布下，弱大数定律使事件 $\bar X_n\in[a'-\delta,a'+\delta]$ 的概率趋于一，这事件在原目标右尾内。将密度换回去后，原概率至少为该新概率乘 $e^{-n(\theta'(a'+\delta)-\psi(\theta'))}$。取 $n^{-1}\log$ 的下极限，再让 $\theta'\downarrow\theta$，便得到 $-I(a)$。这里略向右移新均值，是为了让整个高概率区间都包含在目标事件里。 $\square$

**例 21.2（出错比例从三成多升到三分之二）。** 对成功率 $p$ 的 Bernoulli 分布，$\psi(\theta)=\log(1-p+pe^\theta)$。若目标 $q>p$ 且 $q<1$，最优倾斜把新成功率恰调到 $q$，并给
$$
I(q)=q\log(q/p)+(1-q)\log((1-q)/(1-p)).
$$
这是以自然对数计的二元相对熵。当 $p=1/3,q=2/3$，$I(q)=\log 2/3$。这个指数不是用 Bernoulli 正态近似在远尾外推出来的。若 $X$ 有有限上确界 $b$，事件 $\bar X_n\ge b$ 则要求每一项等于 $b$，概率恰为 $\Pr(X=b)^n$（若无端点原子就是零）；这种端点需要单说。历史上的相关结果见 [Cramér 的原文英译](https://appliedmaths.sun.ac.za/~htouchette/archive/docs/cramer1.pdf)。

## 21.3 比中心波动大，却不再是固定幅度

**定理 21.3（右侧中偏差）。** 若 $t_n>0$、$t_n\to0$ 且 $\sqrt n\,t_n\to\infty$，则
$$
\lim_n\frac{\log\Pr(\bar X_n-\mu\ge t_n)}{n t_n^2}
=-\frac1{2\sigma^2}.
$$

**证明。** 把变量减去 $\mu$，于是 $\psi(0)=\psi'(0)=0$，近零有 $\psi(\theta)=\sigma^2\theta^2/2+O(\theta^3)$，以及 $\psi'(\theta)=\sigma^2\theta+O(\theta^2)$。上界取 $\theta=t_n/\sigma^2$，由 Markov 界得到所述上极限。下界固定 $\eta>0$，取唯一的小正参数 $\theta_n$ 使 $\psi'(\theta_n)=(1+\eta)t_n$；导数的展开给 $\theta_n=(1+\eta)t_n/\sigma^2+O(t_n^2)$。在倾斜律下，样本均值方差为 $\psi''(\theta_n)/n=O(1/n)$；Chebyshev 使其落在 $[t_n,(1+2\eta)t_n]$ 的概率趋于一，因为 $n t_n^2\to\infty$。换回密度，用该区间的上端控制原概率的指数损失，下极限至少为 $-(1+\eta)(1+3\eta)/(2\sigma^2)$。最后让 $\eta\downarrow0$，即得结论。 $\square$

因此根号尺度内的正态尾概率、偏离尺度逐渐收小但仍越来越稀少的中偏差，以及固定幅度的指数衰减不能混作一个断言。中偏差常数仍是方差的倒数，但固定幅度时通常用整条 $\psi$，不能只用其二阶展开。

## 习题

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 对 $X\sim\mathcal N(\mu,\sigma^2)$，求 $\psi$、使右尾 $a>\mu$ 成为典型值的 $\theta$，以及 $I(a)$。倾斜是否改变方差？

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 对 $p=1/3$、$q=2/3$ 的 Bernoulli 例子，求 $\theta$ 与 $I(q)$。若 $n$ 不是 $3$ 的倍数，精确等号和右尾这两个事件在结论上有什么不同？

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 比较均匀 $[0,1]$ 与 $\mathrm{Bernoulli}(p)$（$0<p<1$）在事件 $\bar X_n\ge1$ 上的概率，并分别计算 $\sup_{\theta\ge0}[\theta-\psi(\theta)]$。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 对公平 Bernoulli 变量，取 $t_n=c\,n^{-1/4}$（$c>0$）。按定理 21.3 写出尾对数的一阶量级。若改成 $t_n=c\,n^{-1/2}$，用中心极限定理判断尾概率的极限。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 对有界非退化的 $X$，令 $b$ 为本质上确界。证明 $\psi'(\theta)\to b$ 当 $\theta\to\infty$。提示：在倾斜律的分母保留一段靠近 $b$ 的正概率事件，再估距 $b$ 稍远的部分。

</div>
