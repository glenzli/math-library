# 第二章　有误差的响应能恢复到什么精度

相邻两个读数的差可以估计响应的斜率。把间隔缩短时，真正的响应在这小段时间内更接近一条直线，但两端的读数误差会被更小的间隔放大。若知道斜率变化有多快，就能选择合适的间隔，再用第一章的 Volterra 逆算子恢复卷积核。最后用两条不同的核产生能与同一条观测相容的响应，算出任何恢复方法都会遇到的误差。

## 2.1 让差分区间落在观测范围内

沿用[第一章](01_exact_identification_from_a_known_input.md)的 $T$、$V_f$ 和 $\mathcal R_f$，假设 $f\in C^1([0,T])$、$f(0)\ne0$。记真读数为 $y=V_fk$。用连续函数 $z$ 表示实际读数，假设 $\|z-y\|_\infty\le\delta$。这里的误差界是确定性的，无需概率模型，也无需 $z$ 可微。

给定 $0<h\le T$，对 $t\in[0,T]$ 令

$$
a_h(t)=\max\{0,\min\{t-h/2,T-h\}\},\qquad
(D_hz)(t)=\frac{z(a_h(t)+h)-z(a_h(t))}{h}.
\tag{2.1}
$$

区间 $[a_h(t),a_h(t)+h]$ 总包含 $t$，且落在 $[0,T]$ 内。它在中间区域以 $t$ 为中心，靠近两端时移到最近的可用位置。$a_h$ 连续，所以 $D_hz$ 也连续，可用作 $\mathcal R_f$ 的输入。

<a id="volterra-kernel-stability-difference"></a>

**定理 2.1（差分恢复的一致误差）。** 若真读数的导数 $y'$ 具有 Lipschitz 常数 $L>0$，则 $k_h^\delta=\mathcal R_f(D_hz)$ 满足

$$
\|k_h^\delta-k\|_\infty
\le |f(0)|^{-1} e^{T\|f'\|_\infty/|f(0)|}
    \left(\frac{Lh}{2}+\frac{2\delta}{h}\right).
\tag{2.2}
$$

若 $\delta>0$ 且 $2\sqrt{\delta/L}\le T$，取 $h=2\sqrt{\delta/L}$，括号内的界为 $2\sqrt{L\delta}$。

**证明。** 首先，两个端点的读数误差各至多为 $\delta$，故 $\|D_hz-D_hy\|_\infty\le2\delta/h$。其次，由微积分基本定理，$(D_hy)(t)$ 等于 $y'$ 在该区间上的平均值。写 $a=a_h(t)$，因 $t\in[a,a+h]$，

$$
|D_hy(t)-y'(t)|
\le \frac{L}{h}\int_a^{a+h}|s-t|\,ds
=\frac{L}{2h}\big((t-a)^2+(a+h-t)^2\big)
\le\frac{Lh}{2}.
$$

所以 $D_hz$ 与 $y'$ 的距离由两项之和控制。利用定理 1.1 中 $\mathcal R_f$ 的线性和范数界，得到式 (2.2)。把所给 $h$ 代入完成计算。$\square$

例如若 $f\in C^2$，核 $k$ 的 Lipschitz 常数不超过 $M$，且 $\|k\|_\infty\le K$，则可取

$$
L=|f(0)|M+\bigl(|f'(0)|+T\|f''\|_\infty\bigr)K
$$

作为 $y'$ 的 Lipschitz 界。理由是式 (1.2) 的第一项有 Lipschitz 常数 $|f(0)|M$。第二项对 $t$ 的导数为 $f'(0)k(t)+\int_0^t f''(t-s)k(s)\,ds$，其一致范数不超过括号中的系数乘 $K$。这只用到 $k$ 连续，此处不必对它求导。

## 2.2 同一条观测可以来自两个相距很远的核

取 $f\equiv1$，则 $\mathcal R_f$ 是恒等映射，真读数满足 $y'=k$。考虑所有 Lipschitz 常数至多为 $M>0$ 的核，误差仍满足 $\|z-y\|_\infty\le\delta$。恢复规则可以是任何把连续读数 $z$ 变成一个有界函数的映射。同一条 $z$ 只能得到一个估计值，因此若它与两个真核都相容，这个估计的最坏误差至少为两核距离的一半。

<a id="volterra-kernel-lipschitz-lower-bound"></a>

**定理 2.2（最坏误差的下界）。** 若 $0<\delta\le MT^2/2$，上述任意恢复规则都存在一个允许的核和一条允许的观测，使误差至少为 $\sqrt{2M\delta}$。因此当 $0<\delta\le MT^2/4$ 时，定理 2.1 给出的 $\sqrt{M\delta}$ 误差阶在这个核类上最优。

**证明。** 令 $\ell=\sqrt{2\delta/M}\le T$、$a=M\ell$，构造

$$
k_+(t)=a\max\{1-t/\ell,0\},\qquad k_-(t)=-k_+(t).
$$

两者的 Lipschitz 常数都是 $a/\ell=M$。正核的原函数单调上升，然后保持在面积 $a\ell/2=\delta$，负核的响应是它的相反数。因此两个响应的范数都不超过 $\delta$，而且都与零观测 $z=0$ 相容。任一规则在零观测给出同一个估计 $\widehat k$。由三角不等式，

$$
\max\{\|\widehat k-k_+\|_\infty,\|\widehat k-k_-\|_\infty\}
\ge \tfrac12\|k_+-k_-\|_\infty=a=\sqrt{2M\delta}.
$$

最后，当 $\delta\le MT^2/4$ 时，定理 2.1 对两个核所在的整个类都给出上界 $2\sqrt{M\delta}$。上下界有同一个关于 $\delta$ 的幂次。$\square$

例如在 $T=M=1$、$\delta=10^{-4}$ 时，长度 $\sqrt{2\delta}$ 的边界三角核，响应的最大值恰为 $\delta$，但其核值在起点为约 $0.0141$。取差分间隔 $h=0.02$，式 (2.2) 给出所有允许读数的误差至多 $0.02$。此例中两个界都可以用给定的噪声量级直接核对。

## 习题

<div data-mb-exercise="volterra-kernel-02-01">

**2.1** 令 $y(t)=t^2/2$。用式 (2.1) 求 $D_hy$，分别计算 $t=0$、$t=T$ 及 $h/2\le t\le T-h/2$ 时的差分偏差 $D_hy(t)-y'(t)$。

</div>

<div data-mb-exercise="volterra-kernel-02-02">

**2.2** 取 $f\equiv1$，已知核为某个未知常数 $b$，故 $y(t)=bt$。在 $\|z-y\|_\infty\le\delta$ 下，证明只用 $z(T)$ 就能以误差 $\delta/T$ 恢复 $b$，并用两个常数说明这一上界最优。

</div>

<div data-mb-exercise="volterra-kernel-02-03">

**2.3** 取 $f(t)=e^{-bt}$，$b\ge0$。证明真核满足 $k=y'+by$。设 $y'$ 具有 Lipschitz 常数 $L$，对估计 $D_hz+bz$ 给出一致误差上界。

</div>

<div data-mb-exercise="volterra-kernel-02-04">

**2.4** 取 $f\equiv1$。若 $|k(s)-k(t)|\le M|s-t|^\alpha$ 对 $0<\alpha\le1$ 成立，证明 $D_hz$ 的误差至多 $Mh^\alpha+2\delta/h$。当 $M,\delta>0$ 且 $(\delta/M)^{1/(1+\alpha)}\le T$ 时，为这个界选择一个 $h$，写出所得的误差阶。

</div>

<div data-mb-exercise="volterra-kernel-02-05">

**2.5** 沿用习题 2.4 的核类。取 $k_+(t)=a\max\{1-t/\ell,0\}$，$k_-=-k_+$。证明其 Hölder 常数至多 $a/\ell^\alpha$，再选择 $a,\ell$ 使两者都与零观测相容。由此给出与习题 2.4 同阶的最坏误差下界，并写明 $\delta$ 的范围。

</div>
