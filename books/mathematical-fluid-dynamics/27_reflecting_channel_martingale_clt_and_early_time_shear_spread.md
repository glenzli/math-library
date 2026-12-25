# 第二十七章　刚入水时染料团越拉越长，过久了为何收敛到扩散尺度

上一章求出了长期方差的斜率，但方差线性本身还不足以证明染料位置变成近似高斯。流速沿同一个粒子轨迹不断变化，把每一小步当成独立抽样又不对。本章用已经求出的截面校正函数，把沿途剪切的累积拆成一个有界端点差和一个鞅；然后给出完整的扩散极限，并计算短时的平方律怎样接向长时的线性律。

## 27.1　把沿途速度偏差改写成端点差与鞅

沿用[上一章](26_taylor_aris_dispersion_covariance_and_channel_cell_problem.md)的 $X,Y,f,\chi,D_\parallel,D_\perp$。本节不要求 $Y_0$ 从均匀分布出发。反射扩散在内部由 $\sqrt{2D_\perp}\,dB$ 驱动，到端点时有反射推力的局部时项。对 $\chi(Y_t)$ 使用 Itô 公式，因 $\chi'(\pm a)=0$，两个局部时项的系数为零。再用 $D_\perp\chi''=-f$，得到
$$
 X_t-\bar U t=\chi(Y_0)-\chi(Y_t)+M_t,\qquad
 M_t=\sqrt{2D_\parallel}\,W_t
       +\sqrt{2D_\perp}\int_0^t\chi'(Y_s)dB_s .
 \tag{27.1}
$$
纠正以后，过去的长相关性出现在随机钟里，而不是残留一个随时间累积的确定偏差。两条驱动布朗独立，故连续鞅 $M$ 的二次变差为
$$
 \langle M\rangle_t=2D_\parallel t+2D_\perp\int_0^t(\chi'(Y_s))^2 ds .
 \tag{27.2}
$$

## 27.2　随机钟的速度为什么趋于常数

**定理 27.1（顺流扩散的过程极限）。** 对任意初始横向位置，在每个固定的有限 $s$ 区间上，
$$
 \left(\frac{X_{Ts}-\bar U Ts}{\sqrt T}\right)_{s\ge0}
 \ \Longrightarrow\ \big(\sqrt{2D_{\rm eff}}\,\mathcal W_s\big)_{s\ge0}
 \qquad(T\to\infty),
 \tag{27.3}
$$
其中 $\mathcal W$ 是标准布朗运动，箭头指有限时间区间的连续路径空间中按分布收敛。若 $D_{\rm eff}=0$，右侧理解为零过程。

**证明。** 置 $g=(\chi')^2-\langle(\chi')^2\rangle$。它的截面均值为零，再解一个 Neumann 校正问题 $-D_\perp\zeta''=g$、$\zeta'(\pm a)=0$。和 (27.1) 相同，
$$
 \int_0^t g(Y_s)\,ds
 =\zeta(Y_0)-\zeta(Y_t)+\sqrt{2D_\perp}\int_0^t\zeta'(Y_s)dB_s .
$$
在 $0\le t\le TS$ 上，端点差一致有界；由于 $\zeta'$ 有界，Doob 的 $L^2$ 极大不等式把末项的上确界平方期望控制在常数乘 $TS$ 内。因此全式除以 $T$ 后，在每个固定 $S$ 上一致依概率趋零。将它代入 (27.2)，可知 $\langle M\rangle_{Ts}/T\to2D_{\rm eff}s$ 在 $0\le s\le S$ 一致依概率成立。

由连续鞅的布朗时间变换定理，$M_t$ 可写成在二次变差时刻读一个布朗运动。在重新缩放时间、振幅后，布朗部分自身仍具有标准布朗分布，随机时刻则一致依概率趋向确定时刻 $2D_{\rm eff}s$。布朗路径在紧区间的连续模使两种读法的差趋零；这一步并不要求布朗部分与随机时钟独立。因此 $M_{Ts}/\sqrt T$ 收敛到所述布朗过程。最后，(27.1) 的端点差除以 $\sqrt T$ 一致趋零，故同一结论适用于 $X$。$\square$

这一结果比仅有方差极限更强：许多个扩散尺度下的时刻可以一起看，极限增量符合布朗模型。它仍是大时尺度结论；不能把有限时刻的染料轮廓直接等同于高斯。

## 27.3　短时仍近似留在原流速层，故有平方律

现在重新假设截面初始分布为均匀，使上一章的协方差公式可用。记 $\eta_n=D_\perp\lambda_n$。将 (26.3) 逐项积分可得
$$
 \operatorname{Var}X_t
   =2D_{\rm eff}t
      -2\sum_{n\ge1}\frac{f_n^2}{\eta_n^2}(1-e^{-\eta_n t}).
 \tag{27.4}
$$
截面达到充分混合前，方差比长期斜率的直线小；差的绝对值始终不超过 $2\langle f^2\rangle/\eta_1^2$。而当 $t\downarrow0$，由 $C(s)\to C(0)=\langle f^2\rangle$，直接从 (26.2) 得
$$
 \operatorname{Var}X_t=2D_\parallel t+\langle f^2\rangle t^2+o(t^2).
$$
这个 $t^2$ 项来自刚开始时每枚粒子几乎还留在自己最初的流速层。对固定 $t$ 先让 $D_\perp\downarrow0$，式 (26.3) 中每个指数趋于一，从而剪切贡献趋于 $\langle f^2\rangle t^2$；对固定 $D_\perp>0$ 先让 $t\to\infty$，剪切贡献则仅线性增长。长期有效系数里含 $1/D_\perp$，不表示减小横向扩散就会在短时产生无限方差。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　精确的有限时间修正差多少。** 积分 $\int_0^t(t-s)e^{-\eta s}\,ds$，用它推出 (27.4) 并证明相对于 $2D_{\rm eff}t$ 的绝对差上界。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　线性剪切时端点误差最多多大。** 取 $f(y)=\gamma y$，求零均值 $\chi$，并给出 (27.1) 中有界端点差的统一上界。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　长时间与关闭横向扩散为什么不能互换。** 设 $f$ 非恒零，用 (27.4) 和 (26.2) 求
$t^{-2}(\operatorname{Var}X_t-2D_\parallel t)$ 对 $t\to\infty$、$D_\perp\downarrow0$ 两种次序的迭代极限。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　一个余弦的方差怎样转弯。** 当 $f=Ae_n$ 时，把剪切贡献写成 $\eta_n t$ 的函数。在小参数、大参数两端分别化简，指出哪个时间尺度控制这一过渡。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　不均匀投放会长期带来另一种平均流速吗。** 对任意初始横向分布，从 (27.1) 证明 $|\mathbb E X_t-\bar U t|\le2\|\chi\|_\infty$。说明这一命题仍不要求在所有有限时刻都用 $\bar U t$ 当作完全准确的均值。

</div>

[查看习题解答](SOLUTIONS.md#第二十七章)
