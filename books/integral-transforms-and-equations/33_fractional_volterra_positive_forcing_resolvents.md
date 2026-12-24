# 第三十三章　分数 Volterra 方程的正预解核与强迫响应

正指数混合不仅告诉我们齐次分数松弛如何衰减。把它求一次导数，便得到另一个正核，它负责把任意给定的外部输入卷积成方程的解。这个核的总质量可以精确求出，因而比较原理、最大幅度界和常值输入下的稳定极限都能直接由积分得到。进一步，如果输入只在有限时间内偏离常值，那么这段变化留下的长时间尾项可由核渐近精确计算。本章只处理标量线性积分方程，着重证明其数学响应结构。

## 33.1 正预解核及其积分方程

沿用上一章 $0<\alpha<1,\lambda>0$ 及 $U(t)=E_\alpha(-\lambda t^\alpha)$。对 $t>0$ 定义
$$
 G(t)=-\frac{U'(t)}{\lambda}.
$$
由定理 32.2，
$$
 G(t)=\frac1\lambda
 \int_0^\infty r e^{-rt}\rho_{\alpha,\lambda}(r)\,dr>0 .
$$
并且 $G$ 完全单调于正轴。第九章的 Mittag–Leffler 级数逐项求导（在避开零点的紧区间上一致）给出
$$
 G(t)=\sum_{j=0}^\infty
 \frac{(-\lambda)^jt^{(j+1)\alpha-1}}{\Gamma((j+1)\alpha)}
 =t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha),
$$
其中 $E_{\alpha,\beta}(z)=\sum_{j\ge0}z^j/\Gamma(\alpha j+\beta)$。在每个有限时间区间，求和的绝对项积分之和有限：这是逐项积分后 Gamma 分母增长的结果（第九章），所以也可在 $L^1$ 中取和。

**命题 33.1（预解核质量与变换）**　有
$$
 \int_0^tG(s)\,ds=\frac{1-U(t)}{\lambda},
 \qquad
 \int_0^\infty G(s)\,ds=\frac1\lambda .
$$
令 $k_\alpha(t)=t^{\alpha-1}/\Gamma(\alpha)$，则在每个有限区间的 $L^1$ 空间中，
$$
 G=k_\alpha-\lambda k_\alpha*G,\qquad
 \mathcal L G(s)=\frac{1}{s^\alpha+\lambda}\quad(s>0).
$$

**证明。** 由上一章的正混合式，Tonelli 给出
$$
 \int_0^tG(s)\,ds
 =\frac1\lambda\int_0^\infty (1-e^{-rt})\rho_{\alpha,\lambda}(r)\,dr
 =\frac{1-U(t)}{\lambda}.
$$
令 $t\to\infty$，因 $U(t)\to0$ 得总质量。将 $G$ 的级数与 $k_\alpha$ 卷积，利用第九章的分数积分半群及幂次公式，每项幂次提高 $\alpha$ 阶，恰与原级数从第二项起相消。由于在有限区间内卷积算子 $k_\alpha*$ 对 $L^1$ 有界，级数交换合法，得预解恒等式。对正实数 $s$，利用 $G=-U'/\lambda$ 分部积分（$U$ 有界并在有限区间绝对连续），得到
$$
 \mathcal L G(s)=\frac{1-s\mathcal L U(s)}{\lambda}
 =\frac1{s^\alpha+\lambda}.
$$
证毕。

由定理 32.3 的 $n=1$ 情形还得到
$$
 G(t)\sim
 \frac{\sin(\pi\alpha)\Gamma(1+\alpha)}{\pi\lambda^2}
 t^{-\alpha-1}\quad(t\to\infty).
$$
在短时间端从级数首项读得 $G(t)\sim t^{\alpha-1}/\Gamma(\alpha)$。因此核在零点虽无界却可积，而在无穷远也可积。

## 33.2 强迫问题的准确解

设暂时在 $[0,T]$ 上有连续函数 $f$ 和给定初值 $u_0$。考虑 Volterra 方程
$$
 u(t)=u_0+I_\alpha(f-\lambda u)(t),
 \qquad I_\alpha v=k_\alpha*v.
$$

**定理 33.2（强迫响应）**　该方程存在唯一连续解
$$
 u(t)=u_0U(t)+\int_0^tG(t-s)f(s)\,ds.
$$
若 $f\in AC[0,T]$，则解也属于 $AC[0,T]$，并满足几乎处处的 Caputo 方程 $D_{\mathrm C}^\alpha u=f-\lambda u$ 及初值 $u(0)=u_0$。

**证明。** 因 $U$ 连续、$G\in L^1(0,T)$，与连续 $f$ 作零起点卷积得到连续函数。可直接用支配收敛看出：把卷积写成 $\int_0^T G(s) f(t-s)\mathbf1_{s<t}\,ds$，对时间连续变化，除了至多一个端点，因子逐点收敛，且受 $\|f\|_\infty$ 控制。第九章的齐次方程给出 $U=1-\lambda I_\alpha U$。命题 33.1 则给出 $G*f=I_\alpha f-\lambda I_\alpha(G*f)$，其中卷积结合律由有限区间绝对可积换序得出。两式合并，所给函数确实满足 Volterra 方程。

若两个连续解之差为 $w$，则 $w=-\lambda I_\alpha w$。按分数积分半群反复代入，得
$$
 \|w\|_\infty\le
 \frac{\lambda^nT^{n\alpha}}{\Gamma(1+n\alpha)}\|w\|_\infty .
$$
系数随 $n\to\infty$ 趋于零，故 $w=0$。若 $f$ 绝对连续，写作 $f=f(0)+I_1f'$，从卷积结合律得到
$$
 G*f=I_1\big(f(0)G+G*f'\big).
$$
括号内在 $L^1(0,T)$ 中，故卷积绝对连续。$U$ 已在第九章证明绝对连续，因此 $u$ 亦然。由第九章 Caputo 方程与对应 Volterra 方程的等价，得到所述微分式。证毕。

这里特意区分了连续输入下的积分方程，以及绝对连续输入下的 Caputo 微分方程。不能无条件将一切连续分数积分都视为绝对连续函数。

## 33.3 比较、幅度界及长期极限

**命题 33.3（正性与稳定幅度）**　若 $u_0\ge0$ 且 $f\ge0$，则 $u(t)\ge0$。若两份初值和输入满足 $u_0\le v_0$、$f\le g$，则对应解满足 $u\le v$。此外，对有界输入，
$$
 |u(t)|\le |u_0|U(t)+\frac{\|f\|_\infty}{\lambda}(1-U(t))
 \le\max\big(|u_0|,\|f\|_\infty/\lambda\big).
$$

**证明。** 利用定理 33.2 的表示，$U$ 和 $G$ 均非负，直接得到正性；对差的输入和初值应用正性即得比较结论。对表示式取绝对值，并用命题 33.1 的核积分值，得到第一个幅度界。因为 $U(t)\in[0,1]$，右侧是两个非负数的凸组合，故不超过两者最大值。证毕。

**定理 33.4（常值极限与有限时间偏离的尾项）**　若 $f$ 在正半轴上有界连续且 $f(t)\to F$，则 $u(t)\to F/\lambda$。进一步，若 $f(t)=F+h(t)$，其中 $h$ 连续并在 $[0,T_0]$ 外为零，则
$$
 u(t)-F/\lambda=(u_0-F/\lambda)U(t)+(G*h)(t).
$$
并且
$$
 \lim_{t\to\infty}t^{\alpha+1}(G*h)(t)
 =\frac{\sin(\pi\alpha)\Gamma(1+\alpha)}{\pi\lambda^2}
     \int_0^{T_0}h(s)\,ds .
$$

**证明。** 第一式中齐次项趋于零。强迫项重写为 $\int_0^\infty G(s)f(t-s)\mathbf1_{s<t}\,ds$。对固定 $s$，乘在 $G(s)$ 上的因子趋于 $F$，并受 $\|f\|_\infty$ 控制。$G$ 在整个正半轴可积，故支配收敛给出极限 $F\int G=F/\lambda$。

对常值输入 $F$，由命题 33.1，卷积的精确值为 $F(1-U(t))/\lambda$，于是分解式成立。对 $t>T_0$，最后一个卷积是 $\int_0^{T_0}G(t-s)h(s)\,ds$。令 $C$ 为命题 33.1 后面的长时间首项常数。由核渐近，对固定 $s$ 有 $t^{\alpha+1}G(t-s)\to C$；当 $t>2T_0$ 足够大时，$(t-s)\ge t/2$，由渐近的上界可知 $t^{\alpha+1}G(t-s)\le C'2^{\alpha+1}$，可用常数乘 $|h(s)|$ 支配。再施支配收敛得末式。证毕。

若初值恰好为 $F/\lambda$，齐次尾项消失，此时有限时间偏离引起的尾项比 $t^{-\alpha}$ 快一个幂次。若偏离的积分又恰为零，上式的首项常数为零，需要进一步展开才能确定下一阶，而不是仍声称有一个非零的 $t^{-\alpha-1}$ 主项。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1** 证明 $G$ 的总质量为 $1/\lambda$，并计算其 Laplace 变换在 $s=\lambda^{1/\alpha}$ 处的值。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2** 取常值输入 $f(t)=c$，初值 $u_0$，写出准确解。若 $c>0,u_0=0$，证明解严格增加并给出极限。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3** 取 $\lambda=4$、$u_0=-2$，$\|f\|_\infty\le6$。用命题 33.3 给出定量幅度上界，并求此上界在长时间的极限。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4** 设 $u_0=0,F=0,\alpha=1/2,\lambda=1$，输入 $f(t)=1-t$ 当 $0\le t\le1$，其后为零。求 $u(t)$ 的长时间首项。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5** 对相同初值的两份任意有界连续输入 $f_1,f_2$，证明两解在每个 $t$ 的差不超过 $\|f_1-f_2\|_\infty(1-U(t))/\lambda$。用一个常值差说明该时间依赖常数是锐的。

</div>

[本章习题解答](SOLUTIONS.md#第三十三章)
