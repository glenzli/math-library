# 第二十九章　反求 Gamma 分位数：中间移动常数，尾端移动对数

如果知道尾概率并想反求截点，不能只知道概率近似到几位小数，还要知道概率曲线有多陡。靠中间时，正态分位数给出了平方根量级的位移，偏度带来常数修正；在指数小的尾端，先确定一个固定比例，随后才看见对数大小的第二次移动。对同一个积分，这两种逆问题的误差单位不同：中心用概率残差，远尾要用对数概率残差。

## 29.1 固定概率的中心分位数

对 $0<p<1$，令 $x_p(a)$ 为 $P(a,x)=p$ 的解，记 $\Phi=1-\overline\Phi$、$z_p=\Phi^{-1}(p)$。密度正且积分从零增长到一，保证分位数存在且唯一。

**定理 29.1（中心分位数的常数位移）。** 对任意 $0<\delta<1/2$，当 $p\in[\delta,1-\delta]$ 时一致有
$$
 x_p(a)=a+z_p\sqrt a+\frac{z_p^2-1}{3}+O_\delta(a^{-1/2}).
 \tag{29.1}
$$

**证明。** 由 [上一章](28_incomplete_gamma_uniform_gaussian_tail.md) 的中心展开，在 $s$ 的每个有界区间上，
$$
 P(a,a+s\sqrt a)
     =\Phi(s)+\frac{1-s^2}{3\sqrt a}\phi(s)+O(a^{-1}).
 \tag{29.2}
$$
先选 $M$ 使 $\Phi(-M)<\delta$ 且 $\Phi(M)>1-\delta$；由 (29.2) 与单调性，所有 $s_a=(x_p(a)-a)/\sqrt a$ 都落在 $[-M,M]$。因为 $\phi$ 在这里有正下界，$|\Phi(s_a)-\Phi(z_p)|=O_\delta(a^{-1/2})$ 蕴含 $s_a-z_p=O_\delta(a^{-1/2})$。在 (29.2) 中以 $z_p$ 为中心继续展开，得到
$$
 0=\phi(z_p)(s_a-z_p)
       +\frac{1-z_p^2}{3\sqrt a}\phi(z_p)+O_\delta(a^{-1}).
$$
除以 $\phi(z_p)$ 并把尺度换回 $x$，即得结论。$\square$

例如中位数为 $a-1/3+O(a^{-1/2})$，比平均值略低；中心定理并不保证这一误差在 $p$ 随 $a$ 指数趋零时还有效。

## 29.2 指数小的尾概率先确定比例

给定 $\tau>0$、$c>0$ 与固定 $\beta\in\mathbb R$，目标概率设为
$$
                      \varepsilon_a=c\,a^{-\beta}e^{-a\tau}.
$$
对充分大的 $a$，把上尾方程 $Q(a,x)=\varepsilon_a$ 和下尾方程 $P(a,x)=\varepsilon_a$ 各自解一次。仍以 $I(\lambda)=\lambda-1-\log\lambda$ 记相位；它在一的左侧严格递减、右侧严格递增，且向两端都趋无穷。

**定理 29.2（稀有分位数的对数位移）。** 令 $\lambda_*$ 是 $I(\lambda_*)=\tau$ 的相应一侧的解，对上尾取 $\lambda_*>1$，对下尾取 $0<\lambda_*<1$。则所求截点满足
$$
 x=a\lambda_*+
 \frac{(\beta-\tfrac12)\log a-\log\!\left(c\sqrt{2\pi}|\lambda_*-1|\right)}
      {I'(\lambda_*)}
         +O\!\left(\frac{(\log a)^2}{a}\right).
 \tag{29.3}
$$

**证明。** 在 $\lambda_*$ 左右各取一个固定比例，仍保持同侧。上一章的固定比例尾部公式显示，两端的概率一端渐近远大于 $\varepsilon_a$，另一端渐近远小于它；其中决定比较的是 $I(\lambda)-\tau$ 的符号。因此解的比例 $\lambda_a=x/a$ 落在该固定小区间。令 $T_a$ 表示本次选择的上尾或下尾。该区间上一致有
$$
 \log T_a(a\lambda)
  =-aI(\lambda)-\tfrac12\log a
      -\log\!\left(\sqrt{2\pi}|\lambda-1|\right)+O(a^{-1}).
 \tag{29.4}
$$
令 $\lambda=\lambda_a$ 并与 $\log\varepsilon_a$ 比较，先得 $a[I(\lambda_a)-\tau]=O(\log a)$。区间上 $I'$ 远离零，于是 $\lambda_a-\lambda_*=O((\log a)/a)$。再将 (29.4) 两处光滑函数在 $\lambda_*$ 展开：相位的二次余项乘 $a$ 后为 $O((\log a)^2/a)$，对数振幅的变化为 $O((\log a)/a)$。移项即得 (29.3)。$\square$

若目标仅是 $e^{-a\tau}$，则首个修正含 $-\tfrac12\log a/I'(\lambda_*)$。它使上尾截点左移、下尾截点右移：两边都向中心靠近，以补偿固定比例处原来多出来的 $a^{-1/2}$ 因子。关于用统一展开做更高阶反演，参看 [Temme 的分位数反演论文](https://ir.cwi.nl/pub/2331/2331D.pdf)。

## 29.3 残差要在对的刻度上比较

**命题 29.3（中心与远尾的反演条件）。** 记 Gamma 密度为 $h_a(x)=x^{a-1}e^{-x}/\Gamma(a)$。在 $x=a+s\sqrt a$、$s$ 位于固定紧区间时，$h_a(x)$ 与 $a^{-1/2}$ 同阶。在 $x=a\lambda$、$\lambda$ 位于 $0<\lambda<1$ 或 $\lambda>1$ 中的固定紧区间时，选相应下尾或上尾，有
$$
                   \frac{d}{dx}\log T_a(x)=-I'(\lambda)+O(a^{-1}).
 \tag{29.5}
$$
于是若近似解和精确解在上述同一个区间内，中心的截点误差至多是概率残差乘 $C\sqrt a$，同侧远尾的截点误差至多是对数概率残差乘一个固定常数。

**证明。** 直接写出
$$
 h_a(a\lambda)=\frac{e^{-aI(\lambda)}}{\sqrt{2\pi a}\,\lambda G_a}.
$$
当 $s$ 有界时 $aI(1+s/\sqrt a)=s^2/2+O(a^{-1/2})$，并且 $\lambda G_a$ 有正的上下界，故密度与所给量同阶。固定比例时，对应的导数为 $+h_a/T_a$ 或 $-h_a/T_a$；用上一章的尾部首项，得左侧 $(1-\lambda)/\lambda$、右侧 $-(\lambda-1)/\lambda$，两者均为 $-I'(\lambda)$。用中值定理读出两个误差界。$\square$

这说明远尾求根最好直接算小尾的对数，而不是扣除一个接近一的浮点数；后者可能已经舍入到一，产生的真实相对误差无从恢复。

## 习题

<div data-mb-exercise="ch29-ex01">

**29.1** 用 (29.1) 写出中位数，以及 $p=\Phi(1)$ 和 $p=\Phi(-1)$ 时的分位数到常数阶。为什么后两者在这一阶没有位移？

</div>

<div data-mb-exercise="ch29-ex02">

**29.2** 取右尾 $\varepsilon_a=e^{-a(1-\log2)}$，计算由 (29.3) 给出的到常数量级的截点。

</div>

<div data-mb-exercise="ch29-ex03">

**29.3** 令左尾概率为 $a^{-1/2}e^{-a(\log2-1/2)}$。解出相应 $\lambda_*$，并写出为什么这时没有 $\log a$ 位移，常数位移是什么。

</div>

<div data-mb-exercise="ch29-ex04">

**29.4** 若两次计算的右尾概率相差一倍，且对应的截点都满足 $x/a$ 位于一的右侧的同一个紧区间，证明两截点之差至多是与 $a$ 无关的常数。若两个比例都趋于 $\lambda_*>1$，求差的极限（取较小概率的截点减较大概率的截点）。

</div>

<div data-mb-exercise="ch29-ex05">

**29.5** 当 $a=n$ 为正整数时，用分部积分证明 $Q(n,x)=e^{-x}\sum_{k=0}^{n-1}x^k/k!$。说明它是均值为 $x$ 的 Poisson 变量的哪一边概率，并用固定比例公式估计均值为 $2n$ 的 Poisson 变量取值至多 $n-1$ 的概率。

</div>

[本章习题解答](SOLUTIONS.md#第二十九章)
