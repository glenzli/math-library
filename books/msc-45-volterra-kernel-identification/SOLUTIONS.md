# 习题解答

## 第一章　怎样从一条响应中确定卷积核

<div data-mb-solution="volterra-kernel-01-01-answer" data-mb-for="volterra-kernel-01-01">

**1.1** 因 $f'=0$，式 (1.2) 给 $y'=2k$。对 $y=t^2$ 有 $k(t)=t$，代回得 $2\int_0^t s\,ds=t^2$。若 $y=1+t^2$，则 $y(0)=1$，而每个响应在零点的积分区间长度为零，故该读数没有连续核。

</div>

<div data-mb-solution="volterra-kernel-01-02-answer" data-mb-for="volterra-kernel-01-02">

**1.2** 由于 $f(0)=1$、$f'=-2f$，式 (1.2) 给 $y'=k-2y$。所以

$$
k(t)=y'(t)+2y(t)=2e^{-2t}+2(1-e^{-2t})=2.
$$

代回得 $\int_0^t 2e^{-2(t-s)}\,ds=1-e^{-2t}$，就是原来的读数。

</div>

<div data-mb-solution="volterra-kernel-01-03-answer" data-mb-for="volterra-kernel-01-03">

**1.3** 对 $f(t)=1+t$，式 (1.2) 变成 $k(t)+\int_0^t k(s)\,ds=1$。因为 $k$ 连续，等式表明 $k=1-\int_0^{\,\cdot}k$ 是可微函数。因此 $k'=-k$，且取 $t=0$ 得 $k(0)=1$。解为 $k(t)=e^{-t}$。它满足 $e^{-t}+\int_0^t e^{-s}\,ds=1$，所以对应响应的导数为一，且在零点为零，响应即 $t$。定理 1.1 保证这是唯一的连续核。

</div>

<div data-mb-solution="volterra-kernel-01-04-answer" data-mb-for="volterra-kernel-01-04">

**1.4** 对 $f(t)=t$，有 $y'(t)=\int_0^t k(s)\,ds$，故 $y''=k$，并且 $y'(0)=0$。对 $y=t^3/6$，核为 $k(t)=t$，代回得 $\int_0^t (t-s)s\,ds=t^3/6$。加入 $t$ 后虽然二阶导数仍为 $t$，但一阶导数在零点变成 $1$，与每条可行响应的初值条件矛盾。

</div>

<div data-mb-solution="volterra-kernel-01-05-answer" data-mb-for="volterra-kernel-01-05">

**1.5** 取 $k_1(t)=1$、$k_2(t)=1+\max\{t-(T-d),0\}$。这两个连续核非负，在 $[0,T-d]$ 上相同，但在其后不同。由命题 1.2，两者响应相同。直接对 $k_1$ 积分，得到共同响应

$$
y(t)=\int_0^t \max\{t-s-d,0\}\,ds
=\tfrac12\max\{t-d,0\}^2,
$$

在 $t>d$ 时为正。正响应确实记录了早期的核值，但最后长度为 $d$ 的时段无法通过任何 $t\le T$ 的积分与非零输入重叠，故这一段核值仍不能确定。

</div>

## 第二章　有误差的响应能恢复到什么精度

<div data-mb-solution="volterra-kernel-02-01-answer" data-mb-for="volterra-kernel-02-01">

**2.1** 若记 $a=a_h(t)$，则

$$
D_hy(t)=\frac{(a+h)^2-a^2}{2h}=a+\frac h2.
$$

因 $y'(t)=t$，在 $t=0$ 时 $a=0$，偏差为 $h/2$。在 $t=T$ 时 $a=T-h$，偏差为 $-h/2$。在 $h/2\le t\le T-h/2$ 时 $a=t-h/2$，偏差为零。这也给出了定理 2.1 中 $Lh/2$ 在端点处达到的例子，因这里 $L=1$。

</div>

<div data-mb-solution="volterra-kernel-02-02-answer" data-mb-for="volterra-kernel-02-02">

**2.2** 取估计 $\widehat b=z(T)/T$，则 $|\widehat b-b|=|z(T)-y(T)|/T\le\delta/T$。为得下界，令 $b_+=\delta/T$、$b_-=-\delta/T$。两者的真读数分别为 $\pm\delta t/T$，在一致范数下都与零观测相距 $\delta$。任何规则在这一观测只给出一个估计，离 $b_+,b_-$ 至少有一个相距不小于二者距离的一半 $\delta/T$，所以误差界最优。

</div>

<div data-mb-solution="volterra-kernel-02-03-answer" data-mb-for="volterra-kernel-02-03">

**2.3** 因 $f'=-bf$ 且 $f(0)=1$，式 (1.2) 给 $y'=k-by$，所以 $k=y'+by$。估计与真值的差为 $(D_hz-y')+b(z-y)$。第一项由定理 2.1 证明中的差分计算控制。因此

$$
\|D_hz+bz-k\|_\infty\le Lh/2+2\delta/h+b\delta.
$$

额外的 $b\delta$ 来自直接使用读数本身，只有第一项中的读数误差被差分间隔放大。

</div>

<div data-mb-solution="volterra-kernel-02-04-answer" data-mb-for="volterra-kernel-02-04">

**2.4** 真读数满足 $y'=k$，所以 $D_hy(t)$ 是 $k$ 在 $[a_h(t),a_h(t)+h]$ 上的平均值。该区间包含 $t$，故每个积分点 $s$ 有 $|s-t|\le h$，从而 $|D_hy(t)-k(t)|\le Mh^\alpha$。差分的读数误差仍至多 $2\delta/h$，相加即得所求上界。取 $h=(\delta/M)^{1/(1+\alpha)}$，有 $Mh^\alpha=\delta/h$，于是误差不超过

$$
3M^{1/(1+\alpha)}\delta^{\alpha/(1+\alpha)} .
$$

这个选择在题设的范围内满足 $0<h\le T$。

</div>

<div data-mb-solution="volterra-kernel-02-05-answer" data-mb-for="volterra-kernel-02-05">

**2.5** 对任意 $s,t$，三角核的值差一方面至多为振幅 $a$，另一方面至多为 $a|s-t|/\ell$。对 $r\ge0$，有 $\min\{1,r\}\le r^\alpha$，因而该核的 Hölder 常数至多为 $a/\ell^\alpha$，负核亦然。

取 $\ell=(2\delta/M)^{1/(1+\alpha)}$、$a=M\ell^\alpha$。当 $0<\delta\le MT^{1+\alpha}/2$ 时，$\ell\le T$，且两个核的原函数范数都是 $a\ell/2=\delta$，所以均与零观测相容。任一估计至少有一个情形的误差达到两核距离的一半，亦即

$$
a=2^{\alpha/(1+\alpha)}
   M^{1/(1+\alpha)}\delta^{\alpha/(1+\alpha)} .
$$

这与习题 2.4 的上界有同样的误差阶。

</div>
