# 第二十八章　平均等待有限，更新次数的平均还会多出一笔长尾偏差

有限平均寿命保证长期更新率等于平均寿命的倒数，却不保证用「总时间除以平均寿命」估计的期望误差始终有界。很长的一段等待只要穿过记录的截止时刻，就会显著抬高严格剩余寿命的期望。要算这一笔偏差，需要将等待的尾概率积分一次，再和整个更新时刻的测度卷积。下面在有限均值、无穷二阶矩的幂律区域求出准确系数；这条主项不依赖更新时刻是否锁在整数格上。

## 28.1 长尾积分怎样改变指数

沿用[第六章](06_renewal_measure_wald_overshoot.md)：独立同分布间隔 $X>0$，$\mu=\mathbb EX\in(0,\infty)$，$N(t)$ 为截至 $t$ 的更新次数（不计零时刻），$\mathcal U$ 为包括零时刻的更新测度。设等待尾满足
$$
 \overline F(t)=\Pr(X>t)\sim c t^{-\alpha}L(t),
 \qquad 1<\alpha<2,\quad c>0 ,
$$
其中 $L$ 为正的慢变函数，即对每个固定 $v>0$，$L(tv)/L(t)\to1$。令 $\gamma=2-\alpha\in(0,1)$，并置 $g(t)=\mathbb E(X-t)_+=\int_t^\infty\overline F(u)\,du$。

**引理 28.1（两次积分的长尾主项）。** 在上述条件下，
$$
 g(t)\sim\frac{c}{\alpha-1}t^{1-\alpha}L(t),\qquad
 \int_0^t g(u)\,du\sim\frac{t g(t)}{\gamma}.
 \tag{28.1}
$$
其中 $t g(t)\to\infty$。

**证明。** 第一个积分换元为 $u=t v$。除以 $t\overline F(t)$ 后，被积函数逐点趋向 $v^{-\alpha}$（$v\ge1$）。取 $1<\alpha'<\alpha$，因 $\overline F(2u)/\overline F(u)\to2^{-\alpha}$，对足够大的 $u$ 该比值不超过 $2^{-\alpha'}$。当 $2^k\le v<2^{k+1}$ 时，由尾函数不增和逐次比较，$\overline F(tv)/\overline F(t)\le2^{-k\alpha'}\le2^{\alpha'}v^{-\alpha'}$。这个函数可积，故第一个极限由支配收敛得到，系数为 $1/(\alpha-1)$。

由此 $g$ 单调不增且正则变化指数为 $\gamma-1$。固定 $0<a<b$ 时，$g(tv)/g(t)\to v^{\gamma-1}$ 在 $v\in[a,b]$ 一致成立；可在区间取有限分格，用单调性在每一格夹住函数，再让分格变细，因为极限连续。为控制趋零端，取 $1-\gamma<\beta'<1$。由 $g(u/2)/g(u)\to 2^{1-\gamma}$，在大 $u$ 上该比值至多 $2^{\beta'}$。同样逐次比较二进格，得到对 $t v\ge t_0$、$v\in(0,1]$ 的统一上界 $g(tv)/g(t)\le C v^{-\beta'}$，其中选一个充分大的固定 $t_0$ 即可。又 $2t g(2t)/(t g(t))\to2^\gamma>1$，先在倍增序列上得到 $t g(t)\to\infty$，再由 $g$ 单调夹住相邻倍增点之间的值。于是 $0\le tv<t_0$ 的积分贡献除以 $t g(t)$ 后趋零，余下部分在 $v$ 尺度上有可积控制。第二个极限为 $\int_0^1v^{\gamma-1}dv=1/\gamma$。这两次积分分别需要 $\alpha>1$ 和 $\gamma>0$。

## 28.2 将整个更新时刻的测度缩到单位区间

**定理 28.2（有限均值长尾更新的二阶平均）。** 写 $B(t)$ 为严格剩余时间，即直到下一次严格晚于 $t$ 的更新的等待。则
$$
 \mathbb EB(t)\sim\frac{c}{\mu(\alpha-1)(2-\alpha)}
                      t^{2-\alpha}L(t),
$$
并且
$$
 \mathbb EN(t)-\frac t\mu
  \sim\frac{c}{\mu^2(\alpha-1)(2-\alpha)}t^{2-\alpha}L(t).
 \tag{28.2}
$$
式中不要求非格点条件。

**证明。** 第六章给 $\mathbb EB(t)=\int_{[0,t]}g(t-s)\mathcal U(ds)$，以及 $\mathcal U([0,t])/t\to1/\mu$。把测度在空间上缩小 $t$ 倍、质量除以 $t$，在 $[0,1]$ 上有弱收敛到 Lebesgue 长度乘 $1/\mu$：对每个正刻度 $x$，左侧区间质量 $\mathcal U([0,tx])/t\to x/\mu$；零刻度质量也趋零，极限无原子。固定 $0<\delta<1$，先只看 $s\le t(1-\delta)$。由引理 28.1 中的紧区间一致比例极限和测度弱收敛，
$$
 \frac1{t g(t)}\int_{[0,t(1-\delta)]}g(t-s)\mathcal U(ds)
 \longrightarrow \frac1\mu\int_0^{1-\delta}(1-x)^{\gamma-1}\,dx
 =\frac{1-\delta^\gamma}{\mu\gamma}.
$$
唯一缺少的是离右端点很近的时刻，那里 $g(t-s)$ 比 $g(t)$ 大得多，不能仅用测度的弱收敛。按引理 6.3 将这些时刻按 $t-s$ 的单位格分组，每格的更新测度均不超过 $C=\mathcal U([0,1])$，被积函数不超过对应格的左端值。故遗漏积分至多为
$$
 C\sum_{0\le k\le \lceil\delta t\rceil}g(k)
 \le C\!\left[g(0)+\int_0^{\lceil\delta t\rceil}g(u)\,du\right].
$$
除以 $t g(t)$，引理 28.1 给上极限不超过 $C\delta^\gamma/\gamma$。令 $\delta\downarrow0$，端层消失，留下 $\mathbb EB(t)\sim t g(t)/(\mu\gamma)$。再用第六章的精确 Wald 偏差式 $\mathbb EN(t)=t/\mu+\mathbb EB(t)/\mu-1$；因主项趋于无穷，常数负一可忽略。代入（28.1）即得（28.2）。

这里是在随时间一起增长的窗口里求主项，所以格点造成的固定相位效应不需要单独求出；证明没有宣称任意固定小窗口内的更新次数已有非格点极限。

**例题 28.3（标准 Pareto 的具体偏差）。** 对 $x\ge1$ 有 $\Pr(X>x)=x^{-3/2}$，则 $\mu=3,c=1,L(t)=1,\gamma=1/2$。由（28.2），严格剩余时间的期望首项为 $(4/3)\sqrt t$，而更新次数的均值在 $t/3$ 之外还有 $(4/9)\sqrt t$ 的正修正。它相对线性主量趋零，却在绝对值上一直变大。

## 28.3 小结：存在一阶更新率与存在常数修正不同

有限均值使更新测度按线性尺趋于均匀。无穷二阶矩的重尾区间里，严格剩余寿命的期望仍被很长的穿线间隔控制，最终形成一个低于线性但不断增长的均值偏差。下一章利用这项精确偏差计算更新次数的方差，它会显出比典型稳定波动更大的另一把尺度。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 标准 Pareto 的尾指数为 $3/2$，从尾积分直接求 $\mu$ 与 $g(t)$（$t\ge1$），再核对例题 28.3 的两条常数。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 在定理 28.2 中把每段寿命统一乘 $a>0$。新均值偏差首项的系数相对原系数乘什么？用更新次数满足的时间缩放恒等式再核对一次。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 取正整数随机寿命，规定 $\Pr(X>k)=(k+1)^{-\alpha}$，$k=0,1,\ldots$，$1<\alpha<2$。求平均寿命（可用级数表示），并给出整数时钟及实数时钟下的均值偏差首项。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 标准 Pareto 若取 $\alpha=2$，直接算 $g(t)$ 及其从 $1$ 到 $t$ 的积分。为什么不能把 $\alpha=2$ 直接代入（28.2）？说明上述控制端层的证明在哪一点不再有效。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 若 $t$ 大时等待尾满足 $\overline F(t)\sim 2t^{-7/4}(\log t)^{-1}$，平均等待为 $\mu$，求计数均值偏差的准确首项。它是否还趋于无穷？

</div>
