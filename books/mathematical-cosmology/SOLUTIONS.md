# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由命题 1.2，若在 $r$ 接收，则

$$
L=cT\int_s^r\frac{dt}{t}=cT\log(r/s).
$$

令 $q=\exp(L/(cT))>1$，这个方程对每个 $s>0$ 都有唯一解 $R(s)=qs>s$。由命题 1.4，$1+z=a(qs)/a(s)=q$，故 $z=q-1$。

两个波峰的到达间隔为 $R(s+\delta)-R(s)=q\delta$，所以有限间隔比也等于 $q$。这一例恰好相等，是因为固定 $L$ 后，到达时刻是发射时刻的线性函数；并不是因为有限间隔可以普遍代替瞬时比值。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 由命题 1.2，固定 $s>0$ 后，$r>s$ 所能对应的站距是

$$
L(r)=
\begin{cases}
cT\log(r/s), & p=1,\\[3pt]
\displaystyle cT^p\frac{r^{1-p}-s^{1-p}}{1-p}, & p\ne1.
\end{cases}
$$

这个函数连续且严格递增，$r\downarrow s$ 时趋于零。若 $0<p<1$，$r^{1-p}$ 随 $r\to+\infty$ 趋于无穷；若 $p=1$，对数也趋于无穷。由中间值定理，这两种情形下所有 $L>0$ 都可达到。

若 $p>1$，令 $L_*=cT^p s^{1-p}/(p-1)$，则

$$
L(r)=L_*\left(1-\left(\frac sr\right)^{p-1}\right).
$$

有限的 $r>s$ 给出 $0<L(r)<L_*$，而 $r\to+\infty$ 时 $L(r)\to L_*$。因此可接收的范围恰为 $(0,L_*)$，上界不可取。对这个范围内的 $L$，解得 $r/s=(1-L/L_*)^{-1/(p-1)}$。由命题 1.4，

$$
z=\left(1-\frac{L}{L_*}\right)^{-p/(p-1)}-1,
$$

所以 $L\uparrow L_*$ 时 $z\to+\infty$。这是可接收信号的红移极限，不是在 $L_*$ 处收到了红移无穷大的光。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 发射时刻必须满足 $s<2T$。按命题 1.2，

$$
L(s)=cT\left(\frac{\pi}{4}-\arctan\frac{s-T}{T}\right).
$$

它随 $s$ 严格递减，连续地从 $s\to-\infty$ 时的极限 $3\pi cT/4$ 降到 $s\uparrow2T$ 时的极限 $0$。两端都不可取，因此有限发射时刻存在的范围是 $0<L<3\pi cT/4$。

由命题 1.4，

$$
1+z=\frac{2}{1+((s-T)/T)^2}.
$$

在 $s<2T$ 的条件下，分母小于、等于、大于 $2$，分别对应 $0<s<2T$、$s=0$、$s<0$。因为 $L(0)=\pi cT/2$，且 $L(s)$ 严格递减，所以

$$
\begin{array}{c|c}
\text{站距范围} & \text{红移符号}\\ \hline
0<L<\pi cT/2 & z>0\\
L=\pi cT/2 & z=0\\
\pi cT/2<L<3\pi cT/4 & z<0
\end{array}
$$

接收时刻和当时的膨胀率在这三种情形中都没有变。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 取 $\eta>0$ 使 $[r-\eta,r]\subset I$。当 $s$ 从 $r$ 向 $r-\eta$ 移动时，$c\int_s^r dt/a(t)$ 从零连续且严格地增大到一个正值。故对小于该正值的任意 $L>0$，由中间值定理和命题 1.2，存在唯一发射时刻 $s(L)\in(r-\eta,r)$。这个论证对任意足够小的 $\eta$ 成立，因而 $s(L)\to r$ 当 $L\downarrow0$。

由定义 1.5，$(1/a)'=-H/a$。用微积分基本定理和命题 1.4 得

$$
z(L)=\frac{a(r)}{a(s(L))}-1
=a(r)\left(\frac{1}{a(s(L))}-\frac{1}{a(r)}\right)
=a(r)\int_{s(L)}^r\frac{H(t)}{a(t)}\,dt.
$$

再用命题 1.2 将 $L$ 写成积分，得到

$$
\frac{z(L)}{D_{\mathrm r}(L)}
=\frac1c\,
\frac{\displaystyle\int_{s(L)}^r H(t)\,dt/a(t)}
{\displaystyle\int_{s(L)}^r dt/a(t)}.
$$

分式是以 $1/a(t)>0$ 为权的 $H$ 的平均值。它与 $H(r)$ 的差的绝对值不超过 $\sup_{t\in[s(L),r]}|H(t)-H(r)|$。由于 $H$ 连续且 $s(L)\to r$，这个上界趋于零。因此所求极限为 $H(r)/c$；若 $H(r)=0$，极限就是零。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 指数模型中，若发射时刻为 $s<T$，命题 1.2 给出

$$
L=c\int_s^T e^{h(T-t)}\,dt=\frac{c}{h}\bigl(e^{h(T-s)}-1\bigr).
$$

当 $s$ 从 $T$ 向 $-\infty$ 移动时，右端从零连续且严格地增大到无穷，所以任意 $L>0$ 都对应唯一的发射时刻。由例题 1.8 的红移公式，$z_{\mathrm{exp}}=e^{h(T-s)}-1=hL/c$。

对幂律模型，发射时刻须在 $(0,T)$ 内。命题 1.2 给出 $L=cT^p\int_s^T t^{-p}\,dt$。当 $s\downarrow0$ 时，若 $0<p<1$，这个积分式趋于有限上界 $cT/(1-p)$，而任何 $s>0$ 得到的值都严格小于它；若 $p=1$，对数积分发散；若 $p>1$，$s^{1-p}$ 项使积分趋于无穷。由于站距随 $s$ 减小而连续、严格地增大，共同比较的范围在 $0<p<1$ 时是 $(0,cT/(1-p))$，在 $p\ge1$ 时是所有 $L>0$。

在共同范围内，设幂律模型的发射时刻为 $s_{\mathrm p}$。由练习 1.4 的积分式，且 $a_{\mathrm p}(T)=1$，

$$
z_{\mathrm p}
=\int_{s_{\mathrm p}}^T\frac{p/t}{a_{\mathrm p}(t)}\,dt
>\frac pT\int_{s_{\mathrm p}}^T\frac{dt}{a_{\mathrm p}(t)}
=\frac{hL}{c}=z_{\mathrm{exp}}.
$$

不等式严格，是因为 $s_{\mathrm p}<T$，并且在整个 $[s_{\mathrm p},T)$ 上都有 $p/t>p/T$，权重 $1/a_{\mathrm p}(t)$ 也始终为正。

</div>
