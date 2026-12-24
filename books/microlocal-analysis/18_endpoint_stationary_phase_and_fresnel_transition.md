# 第十八章　驻点穿过积分端点时，半个 Fresnel 积分怎样接上内外两侧

在整条实线上，非退化驻点贡献一个完整的二次振荡包。可若积分只收集右半轴，驻点沿着实线移动到零的左边，观测并不会突然从「一个驻点」跳到「没有驻点」：波包穿越边界有自己的宽度。而且，右半轴的起始点本身能留下边界项。固定参数下先数驻点，和把驻点放在离端点只有一份宽度的位置上，是两个不同的极限。本章在同一个可计算模型里把它们接起来。

## 18.1 先换一个坐标，把端点留在画面里

设 $a\in C_c^\infty(\mathbb R;\mathbb C)$，$\sigma\in\{1,-1\}$，$\lambda>0$，考察
$$
 I_\sigma(\lambda,s)=\int_0^\infty e^{i\sigma\lambda(x-s)^2/2}a(x)\,dx .
 \tag{18.1}
$$
当 $s>0$，驻点 $x=s$ 在积分区域内；当 $s<0$，驻点在区域外。换坐标 $u=\sqrt{\lambda}(x-s)$ 后，下限不是零，而是 $-z=-\sqrt{\lambda}s$。定义
$$
 J_\sigma(z)=\int_{-z}^{\infty} e^{i\sigma u^2/2}\,du,\qquad
 G_\sigma=\sqrt{2\pi}\,e^{i\sigma\pi/4}.
 \tag{18.2}
$$
第一式为反常积分。对 $R>0$，在 $[R,L]$ 用 $(e^{i\sigma u^2/2})'=i\sigma u e^{i\sigma u^2/2}$ 分部积分：远端项随 $L\to\infty$ 消失，剩下的导数按 $u^{-2}$ 可积。再对剩项分部积分一次，得到
$$
 Q_\sigma(R):=\int_R^\infty e^{i\sigma u^2/2}\,du
 =-\frac{e^{i\sigma R^2/2}}{i\sigma R}+O(R^{-3})
 \qquad (R\to\infty).
 \tag{18.3}
$$
同样的积分有全线反常值 $G_\sigma$。可沿用[第十二章](12_one_dimensional_stationary_phase_and_fresnel_factor.md)的阻尼 Gaussian：尾部上若保留 $e^{-\eta u^2}$，直接使用导数 $(i\sigma-2\eta)u$ 分部，仍有对 $\eta\ge0$ 一致的 $O(R^{-1})$ 尾界，因此阻尼极限与反常值一致。

被积核为偶函数，所以 $J_\sigma(0)=G_\sigma/2$。对 $z<0$ 有 $J_\sigma(z)=Q_\sigma(-z)$；对 $z>0$ 则 $J_\sigma(z)=G_\sigma-Q_\sigma(z)$。这个函数从外侧的衰减边界项过渡到内侧的完整波包，并非一个台阶。在 [NIST DLMF §7.2 的 Fresnel 记号](https://dlmf.nist.gov/7.2.iii)下，令 $u=\sqrt{\pi}t$，得到
$$
 J_\sigma(z)=G_\sigma/2+
 \sqrt{\pi}\bigl[C(z/\sqrt{\pi})+i\sigma S(z/\sqrt{\pi})\bigr].
$$

## 18.2 振幅的哪一部分给驻点，哪一部分给端点

**定理 18.1（固定端点上的一致两项式）。** 给定 $s_0>0$，令
$$
 B(s)=
 \begin{cases}
 (a(s)-a(0))/s,&s\ne0,\\
 a'(0),&s=0 .
 \end{cases}
$$
对所有 $|s|\le s_0$，当 $\lambda\to\infty$ 时，
$$
 I_\sigma(\lambda,s)=
 \lambda^{-1/2}a(s)J_\sigma(\sqrt{\lambda}s)
 -\frac{e^{i\sigma\lambda s^2/2}}{i\sigma\lambda}\,B(s)
 +O_{a,s_0}(\lambda^{-3/2}).
 \tag{18.4}
$$
第一项中的 $a(s)$ 读的是驻点处的振幅，第二项的差商将它与真实端点处的振幅联系起来。若 $s<0$，$a(s)$ 用的是给定的光滑延拓，其值不是独立可观察量。

**证明。** 选光滑紧支撑窗 $\chi$，使它在 $[-2s_0,2s_0]$ 上恒为一。准确地拆开
$$
 a(x)=a(s)\chi(x)+(x-s)b_s(x),\qquad
 b_s(x)=\frac{a(x)-a(s)\chi(x)}{x-s}.
$$
差商在 $x=s$ 可光滑延拓，用
$$
 b_s(x)=\int_0^1
       \bigl[a'-a(s)\chi'\bigr](s+t(x-s))\,dt
$$
可看出各个固定阶数的导数在 $|s|\le s_0$ 一致有界，并且这些函数的支撑在同一个紧区间内。还有 $b_s(0)=B(s)$。

$\chi$ 这一项可用完整的半轴反常积分代替。误差振幅 $1-\chi$ 在端点附近为零，支撑处满足 $x-s\ge s_0$。对这项逐次使用分部积分，每步把振幅替成其除以 $x-s$ 后的导数；第一次得到的振幅在无穷远为 $O(x^{-2})$，往后更快衰减，且有限端和无穷远都没有边界项。于是误差为任意固定阶的 $O(\lambda^{-N})$，常数对 $|s|\le s_0$ 一致。替换后，缩放直接给出 $\lambda^{-1/2}J_\sigma(\sqrt\lambda s)$。

对第二项只作一次分部积分，恰好保留左端点：
$$
 \int_0^\infty e^{i\sigma\lambda(x-s)^2/2}(x-s)b_s(x)\,dx
 =-\frac{e^{i\sigma\lambda s^2/2}}{i\sigma\lambda}B(s)
  -\frac1{i\sigma\lambda}
    \int_0^\infty e^{i\sigma\lambda(x-s)^2/2}b'_s(x)\,dx .
$$
最后一个积分为 $O(\lambda^{-1/2})$，可以直接看到：令 $\delta=\lambda^{-1/2}$。在 $|x-s|\le\delta$ 的部分用长度至多 $2\delta$；其余至多两段各作一次分部积分。端点因子由 $|x-s|^{-1}\le\delta^{-1}$ 控制，导数项用
$$
 \int_{|x-s|>\delta} |b_s''(x)|\,|x-s|^{-1}\,dx
 \le \delta^{-1}\|b_s''\|_1,\qquad
 \int_{|x-s|>\delta} |x-s|^{-2}\,dx=2/\delta .
$$
它们均乘上 $\lambda^{-1}$，因而给出同阶一致上界。乘回前面的 $\lambda^{-1}$，证明 (18.4)。$\square$

## 18.3 看清楚三个区间怎么衔接

若 $s<0$ 固定，把 (18.3) 放进 (18.4)，驻点振幅 $a(s)$ 恰好与差商内的 $a(s)$ 抵消，留下
$$
 I_\sigma(\lambda,s)
 =\frac{a(0)e^{i\sigma\lambda s^2/2}}{i\sigma\lambda s}
   +O_s(\lambda^{-3/2}).
$$
若 $s>0$ 固定，仍有同样的端点项，但还多一个来自全线 Gaussian 的项 $\lambda^{-1/2}a(s)G_\sigma$。直接对无驻点积分做分部也能算到边界项；这里更重要的是不用在 $s=0$ 填入一个带 $1/s$ 的失效公式。

若 $s=z/\sqrt\lambda$，且 $z$ 在任一个固定有界区间内，对 $a(s)$ 与 $B(s)$ 展开，(18.4) 变成
$$
 I_\sigma(\lambda,z/\sqrt{\lambda})
 =\lambda^{-1/2}a(0)J_\sigma(z)
 +\lambda^{-1}a'(0)
   \left[zJ_\sigma(z)-\frac{e^{i\sigma z^2/2}}{i\sigma}\right]
 +O_{a,M}(\lambda^{-3/2}) ,
 \qquad |z|\le M .
 \tag{18.5}
$$
在 $z=0$，主阶只有完整 Gaussian 的一半；若 $a(0)=0$，那么原来容易漏掉的端点导数成为主项。这一半来自观测区域切去了另一侧，与两个驻点合并时的 Airy 尺度不是一回事。

## 习题

<div data-mb-exercise="ch18-ex01">

**18.1　两边加回来。** 证明 $J_\sigma(z)+J_\sigma(-z)=G_\sigma$、$J_{-1}(z)=\overline{J_1(z)}$，并给出 $|J_\sigma(z)-J_\sigma(w)|$ 关于实数 $z,w$ 的一个全局界。

</div>

<div data-mb-exercise="ch18-ex02">

**18.2　驻点正压在端点。** 设 $a(0)=0$、$a'(0)\ne0$。求 $\lim_{\lambda\to\infty}\lambda I_\sigma(\lambda,0)$。如果只保留一个按 $\lambda^{-1/2}$ 写出的 Fresnel 主项，为什么不能声称误差是 $O(\lambda^{-3/2})$？

</div>

<div data-mb-exercise="ch18-ex03">

**18.3　用一个可积试件核对符号。** 虽然 $a(x)=x e^{-x^2/2}$ 并不紧支撑，仍可计算 $s=0$ 的半轴积分。算出精确值，再比较 $\lambda^{-1}$ 的系数。这次不直接套定理 18.1。

</div>

<div data-mb-exercise="ch18-ex04">

**18.4　左侧没有驻点，但有边界项。** 设 $s<0$ 固定，直接对 (18.1) 作两次分部积分，证明首项为 $a(0)e^{i\sigma\lambda s^2/2}/(i\sigma\lambda s)$，余项为 $O_s(\lambda^{-2})$。解释为什么这不比 (18.4) 的一致估计更强。

</div>

<div data-mb-exercise="ch18-ex05">

**18.5　移动的下限。** 将 (18.1) 的下限换成 $c$，仍用固定的 $a$。当 $c$ 在一个紧区间里变化且 $s=c+z/\sqrt\lambda$、$|z|\le M$ 时，写出到 $O(\lambda^{-3/2})$ 为止的一致公式，并说明常数为何可以与 $c$ 无关。

</div>
