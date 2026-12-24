# 第二十二章　平衡分布本身在移动时，系统与它的距离如何控制

上一章的平衡分布固定，即使跃迁连接和速率随时间变化，相对熵一项仍只能减少。但是温度、外部参数或抽象环境的变化可能使瞬时详细平衡分布本身移动。即便某一刻系统恰处于平衡，下一刻参考分布的变化也会让二者分开。本章区分真实跃迁造成的耗散与参考测度变化造成的熵收支，导出对移动平衡的定量跟踪上界。一个周期驱动的二状态例子将精确显示，移动速度与松弛速度共同决定了滞后量，而不仅仅是平衡分布的变化幅度。

## 22.1 相对熵的时间导数增加了参考变化项

设有限状态集 $E$，概率行向量 $\mu_t$ 由局部有界分段连续生成元 $L_t$ 演化。对每个时刻，假定严格正的概率分布 $\pi_t$ 关于 $t$ 连续可微，并满足瞬时详细平衡
$$
 \pi_t(x)q_t(x,y)=\pi_t(y)q_t(y,x).
$$
初态先取严格正，故物理分布 $\mu_t$ 在每个有限时间上仍严格正，理由与上一章相同。这里不再有 $\mu_t=\pi_t$ 的不变性：瞬时平衡只保证 $\pi_t L_t=0$，并不自动保证 $\dot\pi_t=\pi_t L_t$。

定义密度、相对熵和参考变化的对数导数为
$$
 f_t(x)=\frac{\mu_t(x)}{\pi_t(x)},\qquad
 H_t=\sum_x\mu_t(x)\log f_t(x),\qquad
 b_t(x)=\frac{d}{dt}\log\pi_t(x).
$$
约定 $\mathcal E_t$ 使用当前的平衡电导 $\pi_t(x)q_t(x,y)$。

**定理 22.1（移动参考的熵收支）。** 对严格正初态，几乎处处有
$$
 \dot H_t=-\mathcal E_t(f_t,\log f_t)
           -\sum_x(\mu_t(x)-\pi_t(x))b_t(x).
 \tag{22.1}
$$

**证明。** 直接对有限和微分，利用总质量不变：
$$
 \dot H_t=\sum_x\dot\mu_t(x)\log f_t(x)
                    -\sum_x\mu_t(x)b_t(x).
$$
在给定时刻，详细平衡将前向方程的每个流入项改写成
$$
 \dot\mu_t(x)=\pi_t(x)L_tf_t(x).
$$
因此第一项是当前内积下的 $\langle L_tf_t,\log f_t\rangle_{\pi_t}=-\mathcal E_t(f_t,\log f_t)$。另一方面 $\sum_x\pi_t(x)b_t(x)=\sum_x\dot\pi_t(x)=0$；从第二项中减去这个零值即得 (22.1)。

第一项总非正，因为对正数 $a,b$ 恒有 $(a-b)(\log a-\log b)\ge0$。第二项正负均有可能，代表更换参考概率所带来的熵变化。因此没有任何矛盾的情况下，系统自身的耗散始终非负，而系统与瞬时平衡的相对熵却可能上升。

## 22.2 怎样用熵量本身估计参考变化

移动参考的贡献与概率差成正比。为给出与熵收支相容的估计，定义 $\|\mu-\nu\|_1=\sum_x|\mu(x)-\nu(x)|$。

**引理 22.2（有限状态 Pinsker 不等式）。** 对概率分布 $\mu$ 和严格正概率分布 $\nu$，
$$
 \|\mu-\nu\|_1\le\sqrt{2H(\mu\mid\nu)}.
 \tag{22.2}
$$

**证明。** 若 $\mu=\nu$，显然成立。否则令 $A=\{x:\mu(x)>\nu(x)\}$，$p=\mu(A)$、$q=\nu(A)$。由于两份分布总质量相等，$A$ 及其补集均非空、$0<q<1$，且 $p-q=\|\mu-\nu\|_1/2$。在 $A$ 上、补集上分别应用对数和不等式，得到
$$
 H(\mu\mid\nu)\ge h_q(p)
 =p\log\frac pq+(1-p)\log\frac{1-p}{1-q}.
$$
对 $0<p<1$，有 $h_q(q)=h'_q(q)=0$ 以及
$$
 h''_q(p)=\frac1p+\frac1{1-p}=\frac1{p(1-p)}\ge4 .
$$
在 $q$ 与 $p$ 之间积分二次导数，得 $h_q(p)\ge2(p-q)^2$；端点 $p=0,1$ 由连续性成立。故 $H(\mu\mid\nu)\ge\|\mu-\nu\|_1^2/2$，即 (22.2)。

现在记 $B(t)=\max_x|b_t(x)|$。由 (22.2) 和有限和的三角不等式，
$$
 \left|\sum_x(\mu_t(x)-\pi_t(x))b_t(x)\right|
 \le B(t)\sqrt{2H_t}.
 \tag{22.3}
$$
这里使用 $\mu_t-\pi_t$ 而不是直接用 $\mu_t$ 很关键：当系统接近移动平衡时，这项界会随偏差减小，而不是不随状态变化的常数。

## 22.3 平方根熵的强迫型衰减不等式

假定存在非负局部可积函数 $a(t)$，使几乎每个时刻的生成元及平衡分布满足修正对数 Sobolev 不等式
$$
 \mathcal E_t(f,\log f)\ge a(t)\sum_x\pi_t(x)f(x)\log f(x)
$$
对当前参考下的所有严格正归一密度 $f$ 成立。

**定理 22.3（移动平衡跟踪）。** 令 $A(s,t)=\int_s^t a(r)dr$，则任意概率初态满足
$$
 \sqrt{H_t}\le e^{-A(s,t)/2}\sqrt{H_s}
 +\frac1{\sqrt2}\int_s^t e^{-A(u,t)/2}B(u)du .
 \tag{22.4}
$$
特别是若 $a(t)\ge a_0>0$、$B(t)\le B_0$，有
$$
 \sqrt{H_t}\le e^{-a_0(t-s)/2}\sqrt{H_s}
      +\frac{\sqrt2 B_0}{a_0}(1-e^{-a_0(t-s)/2}).
 \tag{22.5}
$$

**证明。** 先对严格正初态。结合 (22.1)、瞬时不等式和 (22.3)，得几乎处处
$$
 \dot H_t\le-a(t)H_t+\sqrt2 B(t)\sqrt{H_t}.
$$
不能在 $H_t=0$ 处直接除以 $\sqrt{H_t}$。取 $\varepsilon>0$，令 $z_\varepsilon(t)=\sqrt{H_t+\varepsilon}$，它在有限时间区间上绝对连续，并有
$$
 \dot z_\varepsilon(t)
 \le-\frac{a(t)}2z_\varepsilon(t)
    +\frac{a(t)}2\frac{\varepsilon}{z_\varepsilon(t)}
    +\frac{B(t)}{\sqrt2}
 \le-\frac{a(t)}2z_\varepsilon(t)
    +\frac{a(t)}2\sqrt{\varepsilon}
    +\frac{B(t)}{\sqrt2}.
$$
使用积分因子 $e^{A(s,t)/2}$ 并在 $[s,t]$ 积分，再令 $\varepsilon\downarrow0$，额外误差项因 $a$ 局部可积而消失，得到 (22.4)。对于允许零坐标的初态，用严格正概率初态逼近，例如 $(1-\gamma)\mu_s+\gamma\pi_s$，由有限线性方程关于初值的连续性及各时刻 $\pi_t>0$、相对熵连续性，令 $\gamma\downarrow0$ 即得同式。(22.5) 则由对指数核、$B$ 的统一界以及指数积分直接计算。

结合 (22.2) 和 (22.5)，长期有
$$
 \limsup_{t\to\infty}\|\mu_t-\pi_t\|_1\le\frac{2B_0}{a_0}.
$$
右边较大时也应使用概率差最多为二这一平凡界。这并不声称 $2B_0/a_0$ 总是最优；它是一条适用于所有初始概率的易核验跟踪估计。当 $B_0/a_0$ 很小，即参考移动慢且当前松弛快时，它定量保证系统接近瞬时平衡。

## 22.4 二状态模型的精确周期滞后

令状态为零与一，瞬时目标概率为 $\pi_t=(1-r(t),r(t))$，其中 $0<r(t)<1$。固定正松弛参数 $\lambda$，选择
$$
 q_t(0,1)=\lambda r(t),\qquad
 q_t(1,0)=\lambda(1-r(t)).
$$
详细平衡由两侧的流量都等于 $\lambda r(t)(1-r(t))$ 直接验证。若 $p(t)=\mu_t(1)$，则 $\dot p(t)=\lambda(r(t)-p(t))$。令误差 $g(t)=p(t)-r(t)$，便有
$$
 \dot g(t)=-\lambda g(t)-\dot r(t),\qquad
 g(t)=e^{-\lambda(t-s)}g(s)
        -\int_s^t e^{-\lambda(t-u)}\dot r(u)du .
 \tag{22.6}
$$
于是 $|g(t)|\le e^{-\lambda(t-s)}|g(s)|+\sup_u|\dot r(u)|(1-e^{-\lambda(t-s)})/\lambda$。这给出了直接在概率误差上的更具体界。

**例 22.4（正弦参考的周期滞后）。** 取 $r(t)=r_0+v\sin(\omega t)$，$0<v<\min(r_0,1-r_0)$、$\omega>0$。该方程存在唯一同周期概率解
$$
 p_{\rm per}(t)=r_0+
      \frac{v\lambda}{\lambda^2+\omega^2}
      [\lambda\sin(\omega t)-\omega\cos(\omega t)].
$$
直接求导并代入可核对它满足方程；振幅小于 $v$，故是合法概率。任意其他解与之的差满足齐次方程 $\dot d=-\lambda d$，所以指数趋零；若两个不同解均周期，则其差既指数衰减又周期，只可能恒零，故周期解唯一。它和瞬时平衡的差为
$$
 p_{\rm per}(t)-r(t)=
 -\frac{v\omega}{\lambda^2+\omega^2}
       [\omega\sin(\omega t)+\lambda\cos(\omega t)] .
$$
误差振幅恰为 $v\omega/\sqrt{\lambda^2+\omega^2}$，与 (22.6) 中的上界 $v\omega/\lambda$ 相容，但在快驱动时不随频率无限增大。在 $\omega/\lambda\to0$ 时，误差振幅与 $v\omega/\lambda$ 渐近相等；在 $\omega/\lambda\to\infty$ 时，系统自身的周期振幅趋零，误差振幅趋 $v$，表现为系统无法跟随快速移动的平衡。

若 $r\in[\eta,1-\eta]$ 且 $0<\eta\le1/2$，Bernoulli 相对熵还满足
$$
 2(p-r)^2\le H((1-p,p)\mid(1-r,r))
       \le\frac{(p-r)^2}{r(1-r)}
       \le\frac{(p-r)^2}{\eta(1-\eta)} .
 \tag{22.7}
$$
第一项是 (22.2)；第二项可由 $\log z\le z-1$ 分别乘 $p,1-p$ 并相加，化简出中间表达式；端点用连续性。故对固定参考幅度及其离边界的正距离，低频周期跟踪的最大相对熵按 $(\omega/\lambda)^2$ 缩小，而不是按一次方缩小。这里对概率偏差的一次估计与对平方根熵的一次估计也因此具有相同的量级。

## 22.5 习题

<div data-mb-exercise="ch22-ex01">

**22.1** 证明若 $\pi_t$ 不恒定，沿 $\mu_t=\pi_t$ 并非该前向方程的一条解。说明在某一时刻二者相等时，(22.1) 的熵导数为什么为零而以后仍可能出现正熵。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2** 若 $a(t)=2$、$B(t)=e^{-t}$、$H_0=0$，求 (22.4) 给出的平方根熵及概率差上界。判断长期是否趋零。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3** 二状态模型中 $r(t)\in[1/4,3/4]$、$|\dot r(t)|\le 1/20$，$\lambda=2$。求 $B_0$ 的统一上界，使用 (17.4) 给 $a_0$ 的一个保守下界，再比较 (22.5) 及 (22.6) 给出的长期概率偏差估计。

</div>

<div data-mb-exercise="ch22-ex04">

**22.4** 在例22.4 中取 $r_0=1/2$、$v=1/4$、$\omega=1$、$\lambda=2$。写出周期概率解，求概率误差最大值，并用 (22.7) 给整个周期中的相对熵上界。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5** 取 $r(t)=r_0+\varepsilon t$ 仅在 $0\le t\le T$ 上定义并保持在 $(0,1)$，$p(0)=r_0$。求 $p(t)-r(t)$ 和长期趋势可见的有限区间界；为何不能随意令 $t\to\infty$ 而保持这个线性参考模型？

</div>

[查看习题解答](SOLUTIONS.md#第二十二章)
