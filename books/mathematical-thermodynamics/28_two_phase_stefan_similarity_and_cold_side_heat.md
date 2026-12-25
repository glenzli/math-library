# 第二十八章　固体本来比熔点冷，还要分走多少界面热流

前一章省去了固体内部的传热，因为固体起初就在熔点。真正从低温开始融化时，来到界面的热流必须分成两部分：一部分补潜热，另一部分还要把界面前方的固体逐渐加热。前沿依旧可以按平方根走，但系数需要同时满足两边的导热。这里不仅求出唯一的参数，还用统一的焓基准说明为何不能把固侧的显热重复扣掉或漏掉。

## 28.1　液侧和固侧用各自的扩散尺度

以熔点 $T_m$、热边界 $T_b>T_m$、初始固体温度 $T_i<T_m$ 为常数，记 $\Delta_\ell=T_b-T_m$、$\Delta_s=T_m-T_i$。液、固两侧体积热容量分别为 $c_\ell,c_s>0$，导热系数为 $\kappa_\ell,\kappa_s>0$，扩散率 $D_\ell=\kappa_\ell/c_\ell,\ D_s=\kappa_s/c_s$。忽略体积改变与流动，两侧都满足对应热方程，在界面 $x=s(t)$ 都取 $T_m$。固侧在远处保持 $T_i$，边界 $x=0$ 固定为 $T_b$。

注入界面的净热流为 $q_\ell(s^-)-q_s(s^+)$，这里两边的 $q$ 都按向右为正。对体积潜热 $L>0$，令
$$
                         Ls'=q_\ell(s^-)-q_s(s^+).
\tag{28.1}
$$

## 28.2　两边争用热流，相似参数仍然唯一

设 $s(t)=2\lambda\sqrt{D_\ell t}$，令 $d=\sqrt{D_\ell/D_s}$，则固侧相似坐标在界面上取 $d\lambda$。用 $\operatorname{erfc}(z)=1-\operatorname{erf}(z)$，相似剖面是
$$
 \begin{aligned}
 T_\ell(x,t)&=T_b-\Delta_\ell
     \frac{\operatorname{erf}(x/(2\sqrt{D_\ell t}))}{\operatorname{erf}\lambda},\\
 T_s(x,t)&=T_i+\Delta_s
     \frac{\operatorname{erfc}(x/(2\sqrt{D_s t}))}{\operatorname{erfc}(d\lambda)} .
 \end{aligned}
\tag{28.2}
$$
两者都来自 $F''+2\eta F'=0$：液侧固定左端和界面，固侧用远场温度取代左端条件。将 (28.2) 微分代入 (28.1)，消去共同的 $t^{-1/2}$，得
$$
 L\sqrt{D_\ell}\lambda=
     \frac{\kappa_\ell\Delta_\ell}{\sqrt{\pi D_\ell}}\,
       \frac{e^{-\lambda^2}}{\operatorname{erf}\lambda}
     -\frac{\kappa_s\Delta_s}{\sqrt{\pi D_s}}\,
       \frac{e^{-d^2\lambda^2}}{\operatorname{erfc}(d\lambda)} .
\tag{28.3}
$$

**定理 28.1（相似分支的唯一性与固侧降温影响）。** 对正材料参数和 $\Delta_\ell>0,\Delta_s\ge0$，式 (28.3) 有且只有一个正根。固定其他参数时，$\Delta_s$ 增大使该根严格减小；$\Delta_s=0$ 时退回单相情形。

**证明。** 第一项是严格下降的正函数，从正无穷降至零。第二项在负号之前非降：对于 $z\ge0$，
$$
   \frac{e^{-z^2}}{\operatorname{erfc}(z)}
          =\left[\frac2{\sqrt\pi}\int_0^\infty e^{-u^2-2zu}\,du\right]^{-1}
$$
严格上升，因分母积分对 $z$ 严格下降。减去式中左边后，右边净差严格下降，在零右边趋正无穷、在无穷远趋负无穷，所以恰有一个根。增大 $\Delta_s$ 使每一个固定正 $\lambda$ 下的净差严格下降；其过零点便精确地向较小的 $\lambda$ 移动。若 $\Delta_s=0$，固侧温度恒为 $T_m$，(28.3) 化为 (27.2)。$\square$

在任意固定 $x>0$ 处，当 $t$ 下降至零，点位于固侧且 $x/(2\sqrt{D_s t})\to\infty$，故 $T_s(x,t)\to T_i$。这是初始条件在相似解中的体现，而非把低温固体替换为熔点固体。

## 28.3　相界两边要用同一份焓零点

以初始的低温固体 $T_i$ 为基准，正温区已吸收的总焓为
$$
  \mathcal Q(t)=\int_0^{s(t)}[c_s\Delta_s+L+c_\ell(T_\ell-T_m)]\,dx
                          +\int_{s(t)}^\infty c_s(T_s-T_i)\,dx .
\tag{28.4}
$$
在界面处，第一项的焓密度是 $c_s\Delta_s+L$，第二项是 $c_s\Delta_s$；跨相差恰为 $L$。对 (28.4) 求导，两个移动上限贡献恰好给 $Ls'$；用两边热方程把温度项变成热流。由于远处热流趋零，得到
$$
       \mathcal Q'(t)=Ls'+\kappa_\ell T_\ell'(s^-)
                         -\kappa_\ell T_\ell'(0)-\kappa_s T_s'(s^+)
                        =-\kappa_\ell T_\ell'(0).
\tag{28.5}
$$
这里的撇为位置导数，最后一步用 (28.1)。相似剖面的固侧超额温度有 Gaussian 型衰减，因而积分有限，也可在正时间段内对积分求导。液侧的 $c_s\Delta_s$ 不是新的潜热：它是在仍为固体时，从 $T_i$ 先被加热到熔点的显热，切换相的焓基准不能把它丢掉。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　固侧的热从哪里来。** 从 (28.2) 求 $T_s'(s^+)$ 及 $q_s(s^+)$ 的符号，说明为何它在 (28.1) 中应从液侧来流中减去。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　临界前沿如何随外侧加热变化。** 固定 $\Delta_s$ 与材料参数，对两个温差 $0<\Delta_\ell^{(1)}<\Delta_\ell^{(2)}$，比较两根的大小以及给定时刻的熔化深度。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　低温固侧逐渐回到熔点。** 证明在其他参数固定时，$\Delta_s\downarrow0$ 的正根连续趋到单相正根。这个结论为什么不要求先令 $c_s$ 或 $\kappa_s$ 为零？

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　固侧非常冷时的系数量级。** 固定 $\Delta_\ell>0$ 与材料参数，让 $\Delta_s\to\infty$。先证明 $\lambda\to0$，再将 (28.3) 乘 $\lambda$，求 $\lambda\Delta_s$ 的极限。此题仍在常材料参数的模型中讨论。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　焓基准漏写会差一项。** 假若在 (28.4) 的液侧被积函数中漏掉 $c_s\Delta_s$，重新求导时界面移动项会变成什么？用 (28.1) 比较这一错误公式与真实输入热流。

</div>

[查看本章题解](SOLUTIONS.md#第二十八章)
