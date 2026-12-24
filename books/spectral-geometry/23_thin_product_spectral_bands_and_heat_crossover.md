# 第二十三章　越压越薄的矩形，在哪些时间里还是二维的

一张窄长矩形的横向激发频率越来越高。在固定的低谱窗口，它看起来像一段线；但若测量分辨率跟着宽度一起缩小，横向振型又会进入读数。用可分离的矩形作例子，可以把这两种极限的差别算得很清楚，还能解释为何横向用 Dirichlet 条件时，应先减掉整个谱共同上升的基能量。

## 23.1 横向基模的能量必须先定标

取 $\Omega_\epsilon=(0,L)\times(0,\epsilon a)$、$L,a>0,\epsilon>0$。同一坐标方向的两端同时取 Neumann 或同时取 Dirichlet，两方向的选择可不同。设长方向的区间 Laplace 特征值为 $\lambda_m=(\pi m/L)^2$，Neumann 时 $m\ge0$，Dirichlet 时 $m\ge1$。在横向参考区间 $(0,a)$ 上取 $\mu_n=(\pi n/a)^2$，分别从 $n=0$ 或 $n=1$ 开始，记最小的序号为 $n_0$。缩放后的原谱按二维乘积排列为
$$
\lambda_m+\epsilon^{-2}\mu_n.
$$
当横向取 Dirichlet 时，原本每个谱值都至少为 $\epsilon^{-2}\mu_1$，所以不能直接拿固定的谱窗口找低振型。我们改看平移后的非负算子
$$
A_\epsilon=-\Delta_{\Omega_\epsilon}-\epsilon^{-2}\mu_{n_0}.
$$
可用幺正换元 $f(x,y)\mapsto\sqrt\epsilon\, f(x,\epsilon z)$ 放在固定矩形 $(0,L)\times(0,a)$ 上。这里的谱恰为
$$
\lambda_m+\epsilon^{-2}(\mu_n-\mu_{n_0}).
\tag{23.1}
$$

**命题 23.1（第一带的谱与低能预解算子）。** 记 $g=\mu_{n_0+1}-\mu_{n_0}>0$。若 $E\ge0$ 且 $\epsilon^{-2}g>E$，则 $A_\epsilon$ 在 $[0,E]$ 的谱，包含重数在内，恰等于长方向落在该窗口的 $\lambda_m$。固定矩形上，令 $Jv=v(x)\psi_{n_0}(z)$，其中 $\psi_{n_0}$ 是归一化横向基模；令 $H_\parallel$ 为长方向区间 Laplace 算子，则
$$
\big\|(A_\epsilon+I)^{-1}-J(H_\parallel+I)^{-1}J^*\big\|
\le \frac{1}{1+\epsilon^{-2}g}.
\tag{23.2}
$$

**证明。** 在横向基模子空间，谱是 $\lambda_m$；其正交补上，由（23.1）和 $\lambda_m\ge0$，谱至少为 $\epsilon^{-2}g$。这给出窗口恰合，并说明右侧的嵌入算子在基模子空间上与全预解算子相同，在正交补上为零；剩余预解算子的范数由最小能量给（23.2）。横向基模在 Neumann 时是常数，在 Dirichlet 时是第一支正弦。收缩的是允许观测的模态，不是把任何横向函数都自动替换成常数。

## 23.2 固定热时间与缩放热时间给不同的读数

令
$$
Z_\parallel(t)=\sum_m e^{-t\lambda_m},\qquad
\widehat Z_\perp(s)=\sum_{n\ge n_0}e^{-s(\mu_n-\mu_{n_0})},\qquad
\widehat Z_\epsilon(t)=\operatorname{Tr}(e^{-tA_\epsilon}).
$$
由（23.1），正项逐项乘得
$$
\widehat Z_\epsilon(t)=Z_\parallel(t)\widehat Z_\perp(t/\epsilon^2).
\tag{23.3}
$$
这给两类极限。

**定理 23.2（薄矩形的热迹尺度）。** 固定 $t>0$ 时，$\widehat Z_\epsilon(t)\to Z_\parallel(t)$。若固定 $\sigma>0$ 而取 $t=\epsilon^2\sigma$，则
$$
\lim_{\epsilon\downarrow0}\epsilon\,\widehat Z_\epsilon(\epsilon^2\sigma)
=\frac{L}{\sqrt{4\pi\sigma}}\widehat Z_\perp(\sigma).
\tag{23.4}
$$
式（23.4）的右端在 $\sigma\to\infty$ 时等价于 $L/\sqrt{4\pi\sigma}$，在 $\sigma\downarrow0$ 时等价于 $La/(4\pi\sigma)$。

**证明。** 先看横向级数。因为 $\mu_n-\mu_{n_0}=(\pi/a)^2(n-n_0)(n+n_0)\ge g(n-n_0)$，
$$
0\le \widehat Z_\perp(s)-1\le\frac{e^{-sg}}{1-e^{-sg}}.
\tag{23.5}
$$
固定 $t$ 时代入 $s=t/\epsilon^2$ 就得第一种极限，在 $t$ 有固定正下界的整个区间上横向因子也一致趋于一。对第二种，横向因子不再接近一，而是恰固定为 $\widehat Z_\perp(\sigma)$。长方向用[第二章](02_heat_traces_for_one_dimensional_spectra.md)的区间短时首项 $Z_\parallel(t)\sim L/\sqrt{4\pi t}$，于是乘以 $\epsilon$ 得到（23.4）。最后，$\sigma$ 大时由（23.5）横向只剩一支；$\sigma$ 小时参考横区间的热迹首项是 $a/\sqrt{4\pi\sigma}$，减去横向基能只会多乘趋到一的 $e^{\sigma\mu_{n_0}}$，所以得到二维项。

两种幂次 $t^{-1/2}$、$t^{-1}$ 不是互相冲突的模型。前者适用于热扩散已经填过横向宽度的读数，后者对应分辨率细到可以分辨横向模态。正因这两个尺度不同，不能因为对每个固定 $t>0$ 都有热迹收敛，就宣称收敛在 $t$ 接近零的全部范围内还是同一种行为。

## 习题

<div data-mb-exercise="ch23-ex01">

**1.** 取 $L=2,\ a=1,\epsilon=1/4$，两方向取 Neumann。低于第一横向激发的原谱一共有几个值（按重数）？在恰等于第一横向激发的能量上有几个独立振型？

</div>

<div data-mb-exercise="ch23-ex02">

**2.** 令 $L=a=1$，长方向取 Neumann、横向取 Dirichlet。写出原本的最低能量、减去基能后的第一个纯横向激发间隙，并给出减去基能后对长方向预解算子的式（23.2）界。

</div>

<div data-mb-exercise="ch23-ex03">

**3.** 在固定矩形中证明 $e^{-tA_\epsilon}$ 与 $J e^{-tH_\parallel}J^*$ 的算子范数差至多为 $e^{-tg/\epsilon^2}$。这与热迹差的估计有什么不同？

</div>

<div data-mb-exercise="ch23-ex04">

**4.** 同取 $a=1$，分别比较横向 Neumann 和 Dirichlet 时 $\widehat Z_\perp(\sigma)-1$ 的大 $\sigma$ 首项。为什么二者在（23.4）的主项中却仍给同一个一维极限读数？

</div>

<div data-mb-exercise="ch23-ex05">

**5.** 给固定 $E>0$，写出充分小 $\epsilon$ 时 $A_\epsilon$ 在 $[0,E]$ 的谱计数（按重数），分别讨论长方向取 Neumann 或 Dirichlet。若横向取 Dirichlet 且不减去基能，原本同一窗口的计数怎样变？

</div>

[本章习题解答](SOLUTIONS.md#第二十三章)
