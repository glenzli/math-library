# 第二十四章　等待很久以后，离最高分还会差多少

当等待时间很长，最优因果规则和「看完整份记录再挑最高项」都能逼近最高可能分数。只比分数的极限看不出差别；更有信息的是看它们各自还差多少。本章让最高分附近的尾概率决定这个缺口的首项，并说明最高分若本身有正概率，为什么速度立即换了一种形式。先单独算出完整记录的最大值分布，再和当时只能看见已有记录的规则比较。

## 24.1 完整记录的最高值是一个最大值

使用上一章的到达和成绩模型，设 $R$ 是 $X$ 的有限本质上端点，$c<R$。令 $M_t$ 为截止时可见的候选项和后备分数 $c$ 的最大值；它允许事后召回曾经放过的候选，因此是在线规则无法超过的对照。记 $\bar F(x)=P(X>x)$。超过给定阈值 $x$ 的候选数是参数 $\lambda t\bar F(x)$ 的 Poisson 变量，因为给定总数后，各次标记独立以 $\bar F(x)$ 的概率超过阈值。故对 $x\ge c$，

$$
 P(M_t\le x)=e^{-\lambda t\bar F(x)}.
\tag{24.1}
$$

试图比较缺口时，可以分别积两个尾概率：

$$
 R-\mathbb EM_t = \int_0^{R-c}e^{-\lambda t\bar F(R-y)}\,dy,
 \qquad
 \mathbb E[(X-v)_+] = \int_v^R\bar F(x)\,dx .
\tag{24.2}
$$

两式都来自非负变量的尾积分；第一式在换变量时可用 $P(M_t\le R-y)$ 而不是严格小于，因为分布跳点是至多可数的，不改变积分。

## 24.2 上端点的幂律尾决定两个首项

**定理 24.1（长时间的在线与事后缺口）。** 假设存在 $a>0,\alpha>0$，使

$$
 \bar F(R-y)\sim a y^\alpha,\qquad y\downarrow0 .
\tag{24.3}
$$

则 $t\to\infty$ 时，

$$
 \begin{aligned}
 R-v(t)&\sim\left(\frac{\alpha+1}{\alpha\lambda a t}\right)^{1/\alpha},\\
 R-\mathbb EM_t&\sim
      \Gamma(1+1/\alpha)(\lambda a t)^{-1/\alpha}.
 \end{aligned}
\tag{24.4}
$$

$\Gamma(z)=\int_0^\infty u^{z-1}e^{-u}\,du$。两者是同一幂阶，前面乘的常数通常不同。

**证明（在线规则）。** 令 $z(t)=R-v(t)$。由（23.2）及（24.2），
$$
 z'(t)=-\lambda\int_0^{z(t)}\bar F(R-y)\,dy .
$$
积分至多是 $z(t)$，故 $z(t)\ge(R-c)e^{-\lambda t}>0$，不会在有限时刻先变成零。$z(t)$ 递减；若有正极限 $\ell$，则右边压在 $-\lambda\int_0^\ell\bar F(R-y)\,dy<0$，与 $z(t)$ 有界矛盾。因此 $z(t)\to0$。由（24.3），积分渐近等于 $a z(t)^{\alpha+1}/(\alpha+1)$，于是
$$
 (z(t)^{-\alpha})'
 =\alpha\lambda\, z(t)^{-\alpha-1}
              \int_0^{z(t)}\bar F(R-y)\,dy
 \longrightarrow \frac{\alpha\lambda a}{\alpha+1}.
$$
积分增量除以 $t$ 得相同极限，整理即是第一式。

**证明（事后挑最高项）。** 固定一个足够小的 $\eta>0$，使 $0<y\le\eta$ 时 $\bar F(R-y)\ge a y^\alpha/2$。式（24.2）中 $y\ge\eta$ 的积分至多为 $(R-c)e^{-\lambda t\bar F(R-\eta)}$，比任何固定的负幂阶都小。对 $0<y<\eta$ 换变量 $w=(\lambda a t)^{1/\alpha}y$，并把上限外的被积函数补零。每个固定 $w>0$ 处它趋于 $e^{-w^\alpha}$，且由 $e^{-w^\alpha/2}$ 支配。由支配收敛，乘上尺度 $(\lambda a t)^{1/\alpha}$ 后积分趋于
$$
 \int_0^\infty e^{-w^\alpha}\,dw
    =\frac1\alpha\Gamma(1/\alpha)
    =\Gamma(1+1/\alpha).
$$
第二个等号用 Gamma 函数的分部积分关系。这样得到第二式。在线缺口是由超过门槛的**积分尾**决定，事后缺口则由「整个时间段都没见着超出项」的概率积分决定。

**例 24.2（均匀分数的常数差）。** 若 $X$ 在 $[0,1]$ 均匀、$c=0$，则 $\alpha=a=1$。上一章的在线缺口等于 $(1+\lambda t/2)^{-1}$，而事后缺口可从（24.2）直接算为 $(1-e^{-\lambda t})/(\lambda t)$。两种分数都趋于一，但相对上端点而言，在线剩余缺口的首项是事后缺口的两倍。

## 24.3 最高分有原子，不能把指数硬套进去

若 $m=P(X=R)>0$，当 $y\downarrow0$ 时 $\bar F(R-y)\to m$，不再满足正幂律（24.3）。这时对足够长的等待时间，在线缺口 $z(t)>0$ 仍趋于零，并且
$$
 -\frac{z'(t)}{z(t)}
 =\lambda\,\frac1{z(t)}\int_0^{z(t)}\bar F(R-y)\,dy
 \longrightarrow\lambda m .
$$
所以 $t^{-1}\log z(t)\to-\lambda m$。事后缺口同样有这个对数速度：全段尾都不小于 $m$，所以缺口至多 $(R-c)e^{-\lambda mt}$；对任意 $\zeta>0$，在一段固定的近端区间 $0<y<y_0$ 上尾不超过 $m+\zeta$，给下界 $y_0e^{-\lambda(m+\zeta)t}$。让 $\zeta$ 降到零，便可夹出同一指数。这里只得出指数率；若分布还在最高分下面聚集得很密，不能从指数率推出精确前因子。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1（最高分附近更稀薄）。** 设 $R=1,c=0$ 且 $\bar F(1-y)=y^2$ 对 $0\le y\le1$ 成立。解出在线缺口 $z(t)$，并用（24.4）求事后缺口首项及两缺口首项之比。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2（较高的后备分数）。** 对 $[0,1]$ 上均匀候选与 $0<c<1$，求事后缺口的精确值和在线缺口。分别核对 $t$ 接近零与 $t$ 很大时结果。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3（最高项一出现就结束）。** 若 $X=R>0$ 的概率为 $q\in(0,1)$，否则 $X=0$，后备分数 $c=0$。求两个缺口的精确值，并说明在这个例子里为什么事后观察没有额外收益。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4（尾前因子）。** 保持 $\alpha,\lambda$ 不变，把（24.3）的 $a$ 加倍。两个缺口渐近常数分别乘上什么？它们的首项之比是否改变？

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5（用选择问题比较两个常数）。** 利用任意因果规则的得分不超过该次完整记录的最大值，结合定理 24.1 推出 $\Gamma(1+1/\alpha)\le ((\alpha+1)/\alpha)^{1/\alpha}$（$\alpha>0$）。说明为什么这一比较对每个正 $\alpha$ 都适用。

</div>
