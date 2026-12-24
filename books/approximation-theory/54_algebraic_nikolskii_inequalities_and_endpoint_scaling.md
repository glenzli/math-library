# 第五十四章　代数多项式的 Nikol'skii 不等式与端点尺度

在圆周上，次数为 $n$ 的三角多项式的峰值至少保留长度约 $1/n$ 的大值圆弧。但代数多项式在区间端点有另一种现象：代换 $x=\cos t$ 把角度 $1/n$ 压缩成距离 $1/n^2$。如果误差是按普通的区间长度积分，这会使最大误差与平均误差的比例发生变化。

## 54.1 Markov 估计和普通区间测度

在 $[-1,1]$ 上取测度 $dx/2$，记相应的范数为 $\|P\|_p$。设 $P$ 是次数不超过 $n\ge1$ 的代数多项式。由 [第七章](07_bernstein_and_markov_derivative_bounds.md) 的 Markov 导数界，

$$
\|P'\|_\infty\le n^2\|P\|_\infty.
$$

若系数为复数，像上一章一样固定导数处并取相位后的实部，即得相同估计。对 $M=\|P\|_\infty>0$，设 $|P(x_0)|=M$。在区间与 $[x_0-1/(2n^2),x_0+1/(2n^2)]$ 的交集上，$|P|\ge M/2$。即使 $x_0$ 位于端点，这个交集仍至少有长度 $1/(2n^2)$。

故对 $1\le p<\infty$，

$$
\|P\|_p^p\ge \frac{(M/2)^p}{4n^2},\qquad
\|P\|_\infty\le2(4n^2)^{1/p}\|P\|_p.
$$

对任意 $p\le q\le\infty$，用 [第五十三章](53_trigonometric_nikolskii_inequalities_and_sharpness.md) 的同样插值步骤，得

$$
\|P\|_q\le [2\cdot4^{1/p}]^{1-p/q}n^{2(1/p-1/q)}\|P\|_p.
$$

注意无穷范数仍与测度无关，但有限范数所在的测度会改变指数对应的真实尺度。

## 54.2 把集中圆弧搬到区间端点

令上一章的 $F_m$ 为归一化 Fejér 核。其 Fourier 系数关于 $k$ 对称，故它是次数不超过 $m-1$ 的余弦多项式。取

$$
Q_m(\cos t)=F_m(t)^2,\qquad 0\le t\le\pi.
$$

由 Chebyshev 关系 $\cos(kt)=T_k(\cos t)$，存在这样的实多项式 $Q_m$，次数不超过 $2(m-1)$。它满足 $0\le Q_m\le1$ 及 $Q_m(1)=1$。

普通区间测度换为角度后的形状是

$$
\int_{-1}^1 |Q_m(x)|^p\,\frac{dx}{2}
=\frac12\int_0^\pi F_m(t)^{2p}\sin t\,dt.
$$

在 $0\le t\le1/m$，$F_m\ge(2/\pi)^2$ 且 $\sin t\ge 2t/\pi$。因此

$$
\|Q_m\|_p^p\ge\frac{(2/\pi)^{4p}}{2\pi m^2}.
$$

另一方面，由 $F_m(t)\le\min(1,\pi^2/(m^2t^2))$ 与 $\sin t\le t$，

$$
\begin{aligned}
\|Q_m\|_p^p
&\le\frac12\int_0^{\pi/m}t\,dt
+\frac12\int_{\pi/m}^\infty \left(\frac\pi{mt}\right)^{4p}t\,dt\\
&=\frac{\pi^2}{4m^2}\left(1+\frac1{2p-1}\right).
\end{aligned}
$$

这里平方 Fejér 核让尾部在所有 $p\ge1$ 时都可按幂函数直接估计，避免最低指数处的对数损失。令 $m=\lfloor n/2\rfloor+1$，对于 $n\ge2$ 有 $2(m-1)\le n$ 且 $m$ 与 $n$ 同量级。上、下界说明 $\|Q_m\|_p\asymp_p m^{-2/p}$，而 $\|Q_m\|_\infty=1$。由此对于 $1\le p<q\le\infty$，54.1 的指数 $2(1/p-1/q)$ 无法改小。

## 54.3 改变测度后，次数指数也改变

再考虑 Chebyshev 概率测度

$$
d\nu(x)=\frac{dx}{\pi\sqrt{1-x^2}}, \qquad -1<x<1.
$$

把 $P$ 通过 $S(t)=P(\cos t)$ 搬到圆周，则对 $1\le p<\infty$，

$$
\int_{-1}^1|P|^p\,d\nu=\frac1\pi\int_0^\pi|S(t)|^p\,dt
=\int_{\mathbb T}|S(t)|^p\,\frac{dt}{2\pi}.
$$

最后一个等式来自 $S$ 是偶函数。无穷范数也相等，且 $S$ 的三角次数至多 $n$。于是上一章的结果直接给

$$
\|P\|_{L^q(\nu)}\le C_{p,q}\,n^{1/p-1/q}\|P\|_{L^p(\nu)}.
$$

这次不需要平方 Fejér 核：取 $P_m(\cos t)=F_m(t)$，次数为 $m-1$，用 53.3 即给相同指数的反向下界。因此在普通区间测度下，峰值集中一个长度 $n^{-2}$ 的端点区域；而 Chebyshev 测度对该区域给约 $n^{-1}$ 的质量。所谓次数指数的差别，是测度赋给峰值区域的质量不同造成的，不是两个定理矛盾。

## 54.4 用有限误差推导最大误差要记录范围

以上不等式用于两条次数至多 $n$ 的多项式曲线之差依然成立。例如若普通区间测度下 $\|P-R\|_2\le\varepsilon$，则 $\|P-R\|_\infty\le4n\varepsilon$；若用 Chebyshev 测度，则可由上一章精确 $L^2$ 比较得到 $\|P-R\|_\infty\le\sqrt{2n+1}\,\varepsilon$。

若误差函数是 $P-f$ 而 $f$ 并不是次数受控的多项式，这些有限维比较不可直接使用。需另外控制 $f$ 的逼近误差，再将多项式部分和残余部分拆开。否则甚至次数固定的近似也可能面对一个任意窄的尖峰。

## 54.5 习题

<div data-mb-exercise="ch54-ex01">

在普通区间概率测度下，从 Markov 导数界推出 $p=2,q=\infty$ 时的显式常数。将误差解释为两条同次数多项式之差。

</div>

<div data-mb-exercise="ch54-ex02">

求 $m=2$ 时 $F_2(t)$、$P_2(x)$ 与 $Q_2(x)$ 的具体多项式形式。在普通区间概率测度下算 $\|Q_2\|_1$ 与 $\|Q_2\|_2$。

</div>

<div data-mb-exercise="ch54-ex03">

详细计算 54.2 的尾部积分。为什么若不用平方，仅采用 $F_m$ 的那个上界，则在 $p=1$ 时会出现对数项？

</div>

<div data-mb-exercise="ch54-ex04">

固定 $u>0$，求当 $n$ 足够大时区间 $[1-u/n^2,1]$ 的普通概率测度与 Chebyshev 概率测度，并比较其渐近幂次。

</div>

<div data-mb-exercise="ch54-ex05">

设次数至多 $n$ 的多项式 $P,R$ 满足 $\|P-f\|_2\le\varepsilon$、$\|R-f\|_\infty\le\delta$，范数取普通区间概率测度。求出对 $\|P-f\|_\infty$ 的保证，并指出为什么第二个假设不可在推导中直接删除。

</div>

[本章习题解答](SOLUTIONS.md#第五十四章)
