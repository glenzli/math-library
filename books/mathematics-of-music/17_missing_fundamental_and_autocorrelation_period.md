# 第十七章　基频谱线缺了，自相关还能认出多长的周期

[第三章](03_harmonic_spectrum_timbre.md)已经从非零谐波编号的最大公因数读出最小周期。[上一章](16_phase_differences_and_local_pitch_frequency.md)则在一个短时频格里跟踪相位。两种作法分别要先知道谱线或先选对频格。现在换个计算：把声音同延迟后的自身相乘取平均。它不用选一条单独的谐波就能找回周期，还能解释为何一个很弱的奇次谐波会使半周期看上去几乎同样好。

## 17.1 为什么乘积的最高点正好是周期

设实声压
$$
x(t)=\sum_{j\in J}\bigl(a_j\cos(j\Omega t)+b_j\sin(j\Omega t)\bigr).
$$
$J$ 是有限非空正整数集，每个 $a_j^2+b_j^2>0$，$\Omega>0$ 为实际基角频率（弧度每秒），$T_0=2\pi/\Omega$。若谱线先按另一参照间隔编号，就按第三章除去编号的最大公因数；下面取 $\gcd(J)=1$。这是单个稳态有限谐波模型，不包括起音、颤音或多个不通约的持续音。

**命题 17.1（自相关的最大点）。** 令 $w_j=(a_j^2+b_j^2)/2$，定义
$$
R(\tau)=\frac{1}{T_0}\int_0^{T_0}x(t)x(t+\tau)\,dt.
$$
则 $R(\tau)=\sum_{j\in J}w_j\cos(j\Omega\tau)$，且 $R(\tau)=R(0)$ 当且仅当 $\tau\in T_0\mathbb Z$。因此最小的正等高峰给出 $T_0$，即使 $1\notin J$。

**证明。** 不同编号的交叉乘积在一个完整周期上积分为零。同编号内展开 $\cos(j\Omega(t+\tau))$ 和 $\sin(j\Omega(t+\tau))$，有关 $\sin(j\Omega\tau)$ 的两项系数相消，余下 $w_j\cos(j\Omega\tau)$。每个 $w_j>0$，所以所有余弦都等于 $1$ 时且仅在这时取最大值。这等价于每条谐波位移都绕满整圈，由第三章命题 3.6 就是原信号的周期（也包括零与负周期）。

相位没进入 $w_j$，所以自相关给出了原波形在何处精确重复，却不会让相位重新出现。对 $\cos t+\cos2t$ 和 $\cos t+\sin2t$，$R$ 完全一样；若靠平移从一个变成另一个，第一谐波迫使平移量是 $2\pi$ 的整数倍，第二谐波因此不可能改变。这个例子讨论物理周期与所丢信息，不拿周期代替人的音高感受。

## 17.2 高峰离真正的周期最远能有多远

对实数 $\phi$，用 $\operatorname{dist}_{2\pi}(\phi)=\min_{m\in\mathbb Z}|\phi-2\pi m|$ 表示到整圈的角距，值在 $[0,\pi]$。该量按角相加满足三角不等式：对每一项取最近整圈，合起来给出一个可用但未必最近的整圈。因为 $J$ 的最大公因数为一，可选整数 $c_j$ 使 $\sum_{j\in J}c_jj=1$。

**定理 17.2（全域二次峰距界）。** 定义 $B=\sum_{j\in J}c_j^2/w_j$，它为正。对任意 $\tau$，
$$
\frac{2}{\pi^2 B}\operatorname{dist}_{2\pi}(\Omega\tau)^2
\ \le\ R(0)-R(\tau)\
\le\ \frac12\!\left(\sum_{j\in J} j^2w_j\right)
       \operatorname{dist}_{2\pi}(\Omega\tau)^2 .
$$
任一组上述整数 $c_j$ 都给出有效下界；不声称其常数总是最优。

**证明。** 记 $d_j=\operatorname{dist}_{2\pi}(j\Omega\tau)$。由于 $1-\cos d_j=2\sin^2(d_j/2)$，在 $[0,\pi]$ 上有 $2d_j^2/\pi^2\le1-\cos d_j\le d_j^2/2$：左边用 $\sin s$ 在 $[0,\pi/2]$ 的弦下界，右边用 $\sin s\le s$。由整数线性组合与角距的三角不等式，
$$
\operatorname{dist}_{2\pi}(\Omega\tau)\le\sum_j |c_j|d_j
\le\sqrt B\left(\sum_j w_jd_j^2\right)^{1/2}.
$$
将逐项下界代入命题 17.1 的差，给第一个不等式。逐项上界中使用 $d_j\le j\operatorname{dist}_{2\pi}(\Omega\tau)$，给第二个。

若一个滞后窗口内已含某个真实整周期 $\tau_*$，并且该窗内 $|\widehat R-R|\le\eta$，而候选 $\widehat\tau$ 满足 $\widehat R(\widehat\tau)\ge \widehat R(\tau_*)-\xi$，则
$$
\operatorname{dist}_{2\pi}(\Omega\widehat\tau)
\le\pi\sqrt{\frac{B(2\eta+\xi)}2}.
$$
这是把 $R(0)-R(\widehat\tau)$ 以上下两次误差 $\eta$ 和近似最高点误差 $\xi$ 合计后代入。结论只把候选限制在**某个**整数周期附近。若窗口含零滞后或多个周期，仍应另选物理上合理的滞后范围来辨认第一正周期。

## 17.3 录音只有有限长度时，相关值不再完全正交

用复系数写 $x(t)=\sum_{k\in I}X_k e^{ik\Omega t}$，其中 $I=J\cup(-J)$，$X_{-k}=\overline{X_k}$。在任意起点 $a$ 和长度 $L>0$ 的矩形窗上，定义
$$
R_{a,L}(\tau)=\frac1L\int_a^{a+L}x(t)x(t+\tau)\,dt .
$$
这里要求滞后后的片段也可用，或把公式视为对已知模型信号的计算。若实录音只覆盖一个短区间，选滞后时必须让这两个片段同时落在记录内。同一个积分窗的定义，不应混同于对每个滞后再裁掉重叠部分、另除以可用长度的算法。

**命题 17.3（确定性的有限窗误差）。** 对任意 $a\in\mathbb R$ 和 $\tau\in\mathbb R$，
$$
|R_{a,L}(\tau)-R(\tau)|
 \le\frac{2}{L\Omega}
 \sum_{\substack{k,\ell\in I\\ k+\ell\ne0}}
     \frac{|X_k X_\ell|}{|k+\ell|}.
$$
若 $L$ 恰是 $T_0$ 的正整数倍，差为零。

**证明。** 乘积的每项为 $X_kX_\ell e^{i\ell\Omega\tau} e^{i(k+\ell)\Omega t}$。$k+\ell=0$ 的常频项正好合成 $R$；其余时间积分的原函数给分母 $i(k+\ell)\Omega$，起止两相位差的模最多为 $2$，除以 $L$ 并求和即得。若窗长为整周期倍数，则每一项非常频相位在起止时相同，故全部正好相消。

所以有限窗并非只是把真正的相关峰按同一比例变小，交叉项可以移动峰的位置。将这个误差上界代入定理 17.2 的推论，就能把“正在比较的几个滞后都很接近”转化为角距保证。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 取 $x(t)=3\cos(2t)+4\sin(3t)$。求最小周期、$R(\tau)$、$R(0)$ 与 $R(\pi)$。基频谱线存在吗？

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 取 $x(t)=\cos t$、$a=0,L=\pi/4$。算出 $R_{0,L}(\tau)$，并在 $[0,2\pi]$ 上找到一个最大点。与完整周期的相关函数对照。

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 令 $x(t)=\cos(2t)+\varepsilon\cos(3t)$，$0<\varepsilon<1$。求半周期滞后与真正最高峰的差。给出一个一致误差至多 $\varepsilon^2/2$ 的相关估计，却让半周期与整周期获得同样的分数。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 比较 $x(t)=\cos t+\cos2t+\cos3t$ 与 $y(t)=\cos t-\cos2t+\cos3t$ 的完整周期自相关。证明它们既不能只靠平移互相得到，也不能只靠一次时间反演加平移互相得到。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 取 $J=\{2,3\}$、$w_2=2,w_3=1$，在 $[T_0/2,3T_0/2]$ 内的一致相关误差至多 $0.01$。用 $-2+3=1$ 给出该窗内任一能达到最高估计分数的候选与 $T_0$ 的时间距离上界。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
