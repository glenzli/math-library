# 第三十四章　用一个走走停停的时钟，怎样解释分数阶衰减

普通的指数衰减使用平滑向前的时间；分数阶衰减却会在很长时间后仍留下明显余量。前一章从变换和卷积核得到了这种慢衰减的正性。这里换一个角度：先让一个单调跳过程累积等待长度，再问到达给定物理时间之前，原本的运行时钟走了多远。反过来读出的时钟是随机的，且能在一些区间停住。对它的分布做 Laplace 变换后，恰好得到一个可直接计算的指数核。

## 34.1　先构造累积等待，再反着问经过多少运行时间

固定 $0<\alpha<1$。在每单位运行时间中，以强度
$$
           \ell(dr)=\frac{\alpha}{\Gamma(1-\alpha)}r^{-1-\alpha}\,dr,
           \qquad r>0
\tag{34.1}
$$
累计正跳跃。具体可以对 $(1,\infty)$ 及每个 $(2^{-j-1},2^{-j}]$（$j\ge0$）分别使用独立 Poisson 过程，其到达率是该区间的 $\ell$ 质量，跳幅在区间内按归一化 $\ell$ 抽取。令 $D_s$ 为截至运行时间 $s$ 的跳幅总和。大跳跃在任意有限时间段内只有有限个；小跳的总期望为 $s\int_0^1r\,\ell(dr)<\infty$，因此有限时间小跳之和几乎处处有限。截断小跳所得路径在任意紧时间区间上一致收敛，因为所忽略的小跳总和由区间右端的忽略量控制。由此可取右连续非减的 $D_s$，且 $D_0=0$。

每个非空时间区间都有跳跃，几乎处处可同时对全部有理端点区间成立：若只累计大小超过 $\eta$ 的跳，区间无跳的概率为 $\exp[-(\text{区间长})\ell((\eta,\infty))]$，它在 $\eta\downarrow0$ 时趋零。故路径严格递增；而大小超过一的跳跃在无限时间内出现无穷多次，使 $D_s\to\infty$。称
$$
                    E_t=\inf\{s\ge0:D_s>t\}
\tag{34.2}
$$
为逆稳定时钟。$D$ 的一次正跳跃使 $E$ 在对应物理时间段保持不变。严格递增而右连续的 $D$ 也保证 $E$ 连续：若 $E_t=s>0$，对于任意足够小的 $\varepsilon>0$，由严格递增有 $D_{s-\varepsilon}<t<D_{s+\varepsilon}$。这两个不等式在 $t$ 的小邻域内仍成立，从而夹住逆时钟；在 $t=0$ 用右侧夹逼即可。

## 34.2　在 Laplace 变换里，它只剩一条指数核

**定理 34.1（正时钟和逆时钟的变换）。** 对 $s,\mu>0$，
$$
         \mathbb E e^{-\mu D_s}=e^{-s\mu^\alpha}.
\tag{34.3}
$$
记 $\nu_t$ 为 $E_t$ 的概率分布，则对 $\mu>0$ 有测度恒等式
$$
 \int_0^\infty e^{-\mu t}\nu_t(ds)\,dt
                 =\mu^{\alpha-1}e^{-s\mu^\alpha}\,ds .
\tag{34.4}
$$

**证明。** 对截断为有限强度的 Poisson 跳和，按跳数和跳幅条件化，得到指数 $\exp[-s\int(1-e^{-\mu r})\,\ell(dr)]$，积分先限于保留的跳幅。令截断趋完整，由非负积分的单调收敛与路径上收敛得到同一表达式。令 $v=\mu r$，并用
$$
 \int_0^\infty (1-e^{-v})v^{-1-\alpha}\,dv
     =\frac{1}{\alpha}\int_0^\infty e^{-v}v^{-\alpha}\,dv
     =\frac{\Gamma(1-\alpha)}{\alpha},
$$
其中分部积分的端点项均为零，便得 (34.3)。

对固定 $s$，$E_t>s$ 与 $D_s<t$ 等价，至少只可能在边界 $t=D_s$ 有开闭区间的差别；这个边界对 $t$ 的积分无影响。由 Tonelli，
$$
 \int_0^\infty e^{-\mu t}\mathbb P(E_t>s)\,dt
        =\mu^{-1}\mathbb E e^{-\mu D_s}
        =\mu^{-1}e^{-s\mu^\alpha}.
$$
这给出了 (34.4) 左侧测度在所有尾区间 $(s,\infty)$ 上的值；右侧积分在这些区间上恰有同样的值。总质量都为 $1/\mu$，故两测度相同。$\square$

例如以 $e^{-\eta s}$ 测试 (34.4)，得到 $\mathbb E e^{-\eta E_t}$ 的物理时间变换 $\mu^{\alpha-1}/(\mu^\alpha+\eta)$。这和[第三十二章](32_mittag_leffler_positive_mixtures_and_tail_asymptotics.md)中的 Mittag–Leffler 衰减变换相同：一个随机运行时间上的指数衰减，在物理时间上变成了缓慢的正混合。

## 34.3　均值不是物理时间本身

由 (34.4) 对 $s^m$ 积分，对整数 $m\ge1$，
$$
 \int_0^\infty e^{-\mu t}\mathbb E E_t^m\,dt
   =m!\,\mu^{-1-\alpha m},\qquad
 \mathbb E E_t^m=\frac{m!}{\Gamma(1+\alpha m)}t^{\alpha m}.
\tag{34.5}
$$
其中第二式由 Gamma 变换和唯一性得到；左边的矩函数确实在每一个有限时间连续。因为 $\mathbb P(E_t>s)\le e^{\mu t}\mathbb E e^{-\mu D_s}=e^{\mu t-s\mu^\alpha}$ 给局部的统一矩控制，且 $E_t$ 路径连续，可在每个有限时间段上用支配收敛。另由 (34.3) 和分布的 Laplace 变换唯一性，$D_s$ 与 $s^{1/\alpha}D_1$ 同分布，再比较逆过程的尾事件就得到 $E_t$ 与 $t^\alpha E_1$ 同分布。这里的等号是单时刻的分布关系，不是在说同一条路径是固定幂函数。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　小跳很多，为什么总等待长度仍有限？** 对 $0<\varepsilon\le1$，分别求每单位运行时间内大于 $\varepsilon$ 的跳跃率，以及小于 $\varepsilon$ 的跳幅总和期望。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　固定物理时间时，运行时间的尾不会太大。** 给出 $\mathbb P(E_t>s)$ 的指数上界，并说明为何这足以保证每个固定 $t$ 的全部整数矩存在。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　平均和二阶矩的时间尺度。** 从 (34.4) 直接算 $E_t$ 的一阶、二阶矩在 $t$ 上的 Laplace 变换，并求二者的时间表达式。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　时钟恒等式怎样得到幂尺度。** 用 (34.3) 证明 $D_s\overset{\rm d}=s^{1/\alpha}D_1$，再从尾事件推出 $E_t\overset{\rm d}=t^\alpha E_1$。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　半阶逆时钟的显式密度。** 在 $\alpha=1/2$ 时，证明 $E_t$（$t>0$）在 $s>0$ 上有密度 $(\pi t)^{-1/2}e^{-s^2/(4t)}$。可先取 $\mu=1$，把相关积分对 $s$ 求导，再用代换 $u=s^2/(4t)$ 检查它满足何种一阶方程。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
