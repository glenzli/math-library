# 第四十九章　共享到达的许多支路，最大工作量到底按什么尺度增长

当独立服务的并行支路越来越多时，最大的等待工作量取决于各支路分布的长尾。如果忽略共同到达历史，可能会用一条普通平稳队列的无条件尾部指数来推断最大值的增长尺度。但在每个给定历史下，许多支路实际重复的是同一个条件工作量分布。这个条件尾部可以比无条件尾部衰减得更快，因为无条件的极端等待还包含少见的密集到达历史。本章在指数服务的简单模型中证明这一区别，并求出共同到达下大量支路最大工作量的对数增长率。

## 49.1 先研究具有固定间隔的随机游走上确界

设 $B_i$ 为独立、服从速率 $\mu>0$ 指数律的服务时间，取常数 $c>1/\mu$，令

$$
 V_c=\sup_{m\ge0}\sum_{i=1}^m(B_i-c).
$$

因为增量均值 $1/\mu-c<0$，上确界几乎处处有限。对 $0\le\theta<\mu$，定义对数矩母函数

$$
 \psi_c(\theta)=\log\mathbb E e^{\theta(B_1-c)}
 =-c\theta-\log(1-\theta/\mu).
 \tag{49.1}
$$

**命题 49.1（正的调整指数）。** 存在唯一 $\theta_c\in(0,\mu)$ 使 $\psi_c(\theta_c)=0$。它关于 $c\in(1/\mu,\infty)$ 连续且严格递增。

**证明。** $\psi_c(0)=0$，$\psi_c'(0)=1/\mu-c<0$，并有 $\psi_c''(\theta)=1/(\mu-\theta)^2>0$；当 $\theta\uparrow\mu$ 时函数趋正无穷。因此它先下降，后严格上升且唯一穿过零。若 $c'>c$，则 $\psi_{c'}(\theta_c)=-(c'-c)\theta_c<0$，根据同样的唯一零点性质，$\theta_{c'}>\theta_c$。对连续性，可用隐函数定理：在正根处导数 $\psi_c'(\theta_c)>0$，参数与自变量在所述开区间内均光滑，故正根局部连续，且唯一性使各局部定义一致。

**定理 49.2（固定间隔时工作量的对数尾指数）。** 在上述条件下，

$$
 \lim_{x\to\infty} \frac1x\log\mathbb P(V_c>x)=-\theta_c .
 \tag{49.2}
$$

**证明。** 写 $S_m=\sum_{i=1}^m(B_i-c)$。在 $\theta=\theta_c$ 时，$e^{\theta S_m}$ 是非负均值一鞅。对任意有限长度 $M$，首次越过 $x$ 时该鞅至少为 $e^{\theta x}$，故非负鞅最大不等式给 $\mathbb P(\max_{m\le M}S_m>x)\le e^{-\theta x}$。令 $M\to\infty$ 得上界。

下界使用指数倾斜。令新独立增量律相对原律的单步密度比为 $e^{\theta(B_i-c)}$；它由（49.1）的正根归一化。新律下增量均值为 $m_\theta=\psi_c'(\theta)>0$，且具有有限一阶矩（具体而言服务时间的速率变为 $\mu-\theta$）。对任意固定 $\varepsilon>0$，令 $n_x$ 是最接近 $(1+\varepsilon)x/m_\theta$ 的正整数。倾斜律下大数定律给 $S_{n_x}/x\to 1+\varepsilon$（依概率）。因此

$$
 \mathbb P(V_c>x)\ge\mathbb P(x<S_{n_x}<(1+2\varepsilon)x)
 \ge e^{-\theta(1+2\varepsilon)x}
     \mathbb P_\theta(x<S_{n_x}<(1+2\varepsilon)x).
$$

最后一个概率趋一，故对原概率取对数、除以 $x$ 再取下极限，得到不小于 $-\theta(1+2\varepsilon)$；令 $\varepsilon\downarrow0$，与上界结合即得（49.2）。

这里给出的是对数尺度的指数，并未声称尾概率与 $e^{-\theta_c x}$ 的比值收敛到某一常数。

## 49.2 固定典型到达历史后，尾指数由平均间隔决定

回到上一章的共享到达队列，假设 $A_i$ 为独立同分布的正间隔，均值 $a>1/\mu$（有限），服务时间为速率 $\mu$ 的指数律。记给定过去到达历史的条件尾函数

$$
 Q_\mathcal A(x)=\mathbb P(W_j>x\mid\mathcal A).
$$

**定理 49.3（几乎每个历史的相同条件尾指数）。** 对几乎每个过去到达历史，

$$
 \lim_{x\to\infty}\frac1x\log Q_\mathcal A(x)=-\theta_a .
 \tag{49.3}
$$

这里的 $\theta_a$ 是（49.1）中取固定间隔 $c=a$ 时的正根。

**证明。** 由间隔的强大数定律，对几乎每个历史，$\sum_{i=1}^m A_{-i}/m\to a$。固定一条满足这个性质的历史。对任意 $0<\varepsilon<a-1/\mu$，存在取决于该历史的有限非负常数 $C_\varepsilon$，使对所有 $m\ge0$，

$$
 (a-\varepsilon)m-C_\varepsilon
 \le \sum_{i=1}^m A_{-i}
 \le(a+\varepsilon)m+C_\varepsilon .
$$

这是因为大 $m$ 时由平均值偏差不超过 $\varepsilon$ 得到，而有限前段可用一个共同常数吸收。用同一条服务序列构造 $V_{a+\varepsilon},V_{a-\varepsilon}$。逐项相减再取上确界，就有路径上的夹逼

$$
 V_{a+\varepsilon}-C_\varepsilon\le W_j
             \le V_{a-\varepsilon}+C_\varepsilon .
$$

所以条件尾函数被两边固定间隔尾函数夹住：

$$
 \mathbb P(V_{a+\varepsilon}>x+C_\varepsilon)
 \le Q_\mathcal A(x)
 \le \mathbb P(V_{a-\varepsilon}>x-C_\varepsilon).
 \tag{49.4}
$$

给定历史后 $C_\varepsilon$ 是固定数，由定理 49.2，固定阈值平移不影响对数尾指数。因此

$$
 -\theta_{a+\varepsilon}\le
 \liminf_{x\to\infty}x^{-1}\log Q_\mathcal A(x)
 \le\limsup_{x\to\infty}x^{-1}\log Q_\mathcal A(x)
 \le-\theta_{a-\varepsilon}.
$$

令 $\varepsilon\downarrow0$，用命题 49.1 的连续性，即得（49.3）。

虽然共同历史的局部变化仍能改变某个固定阈值的尾概率，但对几乎每条历史，长尾指数只取决于平均间隔。关键是把给定历史后的大范围偏离与固定间隔随机游走作路径夹逼，而不是用无条件平均间隔替代原队列的边缘分布。

## 49.3 大量独立服务支路的条件最大值

令 $W^{(d)}=\max_{1\le j\le d}W_j$。对共享的过去到达历史，$W_j$ 条件独立同分布。它们的条件尾函数 $Q_\mathcal A$ 严格为正（因为第一条指数服务时间自身就可任意大）。

**定理 49.4（共享到达下的对数最大尺度）。** 在定理 49.3 的模型下，

$$
 \frac{W^{(d)}}{\log d}\xrightarrow{\mathbb P}\frac1{\theta_a},
 \qquad d\to\infty .
 \tag{49.5}
$$

且对几乎每个过去到达历史，条件概率意义下有同样极限。

**证明。** 固定满足（49.3）的历史，记 $\theta=\theta_a$。对于任意小的 $\delta\in(0,\theta)$，当 $x$ 足够大时有 $e^{-(\theta+\delta)x}\le Q_\mathcal A(x)\le e^{-(\theta-\delta)x}$。给定任意 $0<\epsilon<1/\theta$，选足够小的 $\delta$ 使 $(\theta-\delta)(1/\theta+\epsilon)>1$，以及 $(\theta+\delta)(1/\theta-\epsilon)<1$。

对于上方阈值 $x_+=(1/\theta+\epsilon)\log d$，并集界给

$$
 \mathbb P(W^{(d)}>x_+\mid\mathcal A)
 \le d Q_\mathcal A(x_+)
 \le d^{1-(\theta-\delta)(1/\theta+\epsilon)}\to0.
$$

对下方阈值 $x_-=(1/\theta-\epsilon)\log d$，由条件独立性以及 $1-q\le e^{-q}$，

$$
 \mathbb P(W^{(d)}\le x_-\mid\mathcal A)
 =(1-Q_\mathcal A(x_-))^d
 \le \exp\{-d^{1-(\theta+\delta)(1/\theta-\epsilon)}\}\to0.
$$

得条件概率收敛。对这些条件失败概率取期望，控制收敛定理给无条件概率收敛。若取 $\epsilon\ge1/\theta$，下界阈值非正，可由较小的正 $\epsilon$ 的结论包含，并不需要新论证。

这是增长率结论，而不是最大值作适当中心化后的 Gumbel 极限，也不是期望的极限。对后者需要额外一致性或更精细的尾部控制。

## 49.4 与独立到达的多个 M/M/1 队列比较

设共享间隔另服从速率 $\lambda<\mu$ 的指数律，因此 $a=1/\lambda$。单条支路的边缘队列是标准稳定 M/M/1，其到达前工作量有零点质量 $1-\lambda/\mu$，正尾概率为 $(\lambda/\mu)e^{-(\mu-\lambda)x}$（$x\ge0$）。这一式可由第七章的 M/G/1 工作量 Laplace 变换代入指数服务，或者由几何队长及无记忆服务分布得到。因此无条件的边缘尾指数为 $\mu-\lambda$。

另一方面，取 $\theta_0=\mu-\lambda>0$，计算固定间隔对数矩母函数（49.1）得

$$
 \psi_a(\theta_0)=
 -\frac{\mu-\lambda}{\lambda}+\log(\mu/\lambda)<0 .
$$

严格不等式由 $\log r<r-1$（$r=\mu/\lambda>1$）成立。命题 49.1 因而给 $\theta_a>\mu-\lambda$。若改为各支路的到达历史也相互独立，工作量独立且具有上述边缘尾指数；按定理 49.4 证明中相同的并集界与独立乘积公式，其最大工作量除以 $\log d$ 依概率趋于 $1/(\mu-\lambda)$。原共享到达模型却趋于 $1/\theta_a$，较小。

**例题 49.5（相同单队列，两个不同的多支路尺度）。** 设 $\mu=1,\lambda=1/2$。独立到达的尺度为二。共享历史的正根满足 $-\log(1-\theta)=2\theta$；由于 $\psi_a(0.75)<0$、$\psi_a(0.85)>0$，正根在 $0.75$ 与 $0.85$ 之间，尺度在 $1/0.85$ 与 $1/0.75$ 之间。即使每条单队列的边缘分布完全相同，共享到达的多支路最大值增长率也更低。

这一差异来自罕见的密集到达历史：在边缘分布的尾部中，不仅存在服务时间自身异常，也存在到达时间偶然过于密集的情形；但一组同时到达的很多支路并不是各自重新抽取很多独立的到达历史。典型共同历史上的尾指数才是本章最大值尺度的关键。

## 49.5 小结：给定共同历史后再取支路极值

固定间隔的指数服务队列具有可由指数倾斜证明的对数尾指数。几乎每条独立间隔构成的到达历史都能用平均间隔上下夹逼，从而在条件意义下保留同一个指数。大量独立服务支路的最大值由该条件尾指数决定，而不必等于用单支路无条件尾指数给出的预测。因此连相同的 M/M/1 边缘模型也可以因为跨支路到达结构不同而具有不同的极值增长尺度。

## 习题

[查看本章题解](SOLUTIONS.md#第四十九章)

<div data-mb-exercise="ch49-ex01">

**练习 49.1。** 假设服务速率 $\mu=2$、固定间隔 $c=1$，写出调整指数方程，并证明唯一正根在一与二之间。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2。** 对固定间隔且 $\theta_c$ 为正根，求倾斜后单个服务时间的分布并证明其增量均值为正。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3。** 设某确定到达历史交替取间隔一与三，服务速率为一。证明可取 $C_\varepsilon=1$ 对任意 $\varepsilon>0$ 同时满足（49.4）证明中关于到达和的夹逼；求其条件尾指数的方程。

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4。** 假设给定共同历史时各支路独立，条件尾函数恰为 $Q(x)=e^{-2x}$（$x\ge0$）。求 $W^{(d)}$ 的条件分布，以及 $\mathbb P(W^{(d)}\le(\log d+y)/2)$ 当 $d\to\infty$ 的极限。

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5。** 比较服务速率为三、指数到达速率为一的两种系统：共享到达与独立到达。证明共享到达的调整指数严格大于二，故相应最大工作量的对数尺度严格小于 $1/2$。

</div>
