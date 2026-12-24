# 第五十八章　Zygmund 临界光滑性与对数连续模

小于一阶的 Hölder 条件通常可以通过一阶差分控制，但在恰好一阶的临界位置，第二差分具有另一种自然的尺度。它使那些局部斜率很大的函数仍可能拥有统一的二阶抵消性质。因此不能把一阶 Lipschitz 连续性与二阶差分的一阶增量界混成同一个概念。下面从一次简单的倍步长恒等式推出临界连续模的对数损失，再构造一个具有显式 Fourier 系数的函数，证明这个额外的对数确实无法普遍去掉。

## 58.1 二阶差分的临界条件

在圆周 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ 上令 $f$ 为连续（实或复值）函数，按其周期延拓处理平移。记中心二阶差分

$$
D_h^2f(x)=f(x+h)+f(x-h)-2f(x),
$$

并定义 Zygmund 半范数

$$
[f]_{\Lambda_1}=\sup_{0<|h|\le\pi}
\frac{\|D_h^2f\|_\infty}{|h|}.
$$

当其有限时，称 $f\in\Lambda_1$（Zygmund 类）。若 $f$ 为 Lipschitz 函数， Lipschitz 常数为 $L$，则

$$
|D_h^2 f(x)|\le |f(x+h)-f(x)|+|f(x-h)-f(x)|
\le2L|h|,
$$

所以 $[f]_{\Lambda_1}\le2L$。问题在于反方向是否成立。直接控制第二差分无法分别控制两个一阶差分，因为它们可能几乎互相抵消。

## 58.2 倍步长恒等式与对数损失

令 $\Delta_h f(x)=f(x+h)-f(x)$。严格恒等式

$$
\Delta_h f(x)=\frac12\Delta_{2h}f(x)-\frac12D_h^2f(x+h)
$$

把单次小尺度差分写成稍大尺度差分与中心二阶差分之和。取 $A=[f]_{\Lambda_1}$。当 $0<|h|\le1/2$，选择最小非负整数 $m$ 使 $2^m|h|\ge1/2$，于是 $2^m|h|<1$，且 $m\le\log_2(1/|h|)$。迭代恒等式得到

$$
\Delta_h f(x)
=2^{-m}\Delta_{2^m h}f(x)
-\sum_{j=0}^{m-1}2^{-j-1}D_{2^j h}^2 f(x+2^j h).
$$

每个第二差分项的范数不超过 $A2^j|h|$，所以每一级的损失都不超过 $A|h|/2$。终端第一差分范数至多 $2\|f\|_\infty$，而 $2^{-m}\le2|h|$。因此

$$
\|\Delta_h f\|_\infty
\le |h|\left(4\|f\|_\infty+\frac A2\log_2\frac1{|h|}\right).
$$

这就是 Zygmund 类的一阶对数连续模。由 $r^{1-\alpha}\log(1/r)$ 在 $0<r\le1/2$ 有界，立刻推出 $\Lambda_1$ 包含于任意指数 $0<\alpha<1$ 的 Hölder 类。请注意常数依赖于 $\alpha$；不能令 $\alpha\uparrow1$ 就宣称 Lipschitz 性。

## 58.3 对数损失的实际例子

定义连续周期函数

$$
f(x)=\sum_{j=0}^{\infty}2^{-j}\sin(2^j x).
$$

各项一致范数可和，故该级数一致收敛。对每个频率，二阶差分满足

$$
D_h^2\sin(2^j x)= -4\sin^2(2^{j-1}h)\sin(2^j x).
$$

取 $0<|h|\le1$，令 $J$ 为满足 $2^J|h|\le1$ 的最大非负整数。因为 $2^{J+1}|h|>1$，按低频、高频分割，有

$$
\|D_h^2f\|_\infty
\le |h|^2\sum_{j=0}^J2^j
+4\sum_{j>J}2^{-j}
\le 2|h|+8|h|.
$$

当 $1<|h|\le\pi$ 时，直接用 $\|D_h^2f\|_\infty\le4\|f\|_\infty\le8\le8|h|$。因此 $f\in\Lambda_1$。

再取 $h_m=2^{-m}>0$（$m\ge1$），$f(0)=0$。在 $0\le j\le m$ 时，$0<2^j h_m\le1$，由 $\sin t\ge t\sin1$（$0\le t\le1$ 上的凹性），前 $m+1$ 项各至少为 $h_m\sin1$。之后各项的绝对和不超过 $\sum_{j>m}2^{-j}=h_m$。于是

$$
\frac{f(h_m)-f(0)}{h_m}\ge(m+1)\sin1-1\longrightarrow\infty.
$$

故该函数不满足 Lipschitz 条件，且一阶增量在这些步长上有 $|h_m|\log(1/|h_m|)$ 的下界（对于充分大 $m$）。连同 58.2 的普遍上界，证明对数连续模的尺度不能普遍改善成纯线性。

## 58.4 单个 Fourier 系数的衰减

使用归一化 Fourier 系数

$$
\widehat f(n)=\frac1{2\pi}\int_{-\pi}^{\pi} f(x)e^{-inx}\,dx.
$$

平移的系数乘以相应相位，故

$$
\widehat{D_h^2 f}(n)=-4\sin^2(nh/2)\,\widehat f(n).
$$

对 $n\ne0$ 取 $h=\pi/|n|$，得到

$$
4|\widehat f(n)|\le\|D_h^2 f\|_\infty
\le\frac{\pi A}{|n|}.
$$

所以 Zygmund 类的非零频率系数有 $O(|n|^{-1})$ 的逐点界。这个结论本身不是一个完整的刻画，因为逐点系数衰减未表达同频带内许多系数之间的叠加或抵消。下一章将以频带整体的范数给出充要条件。

## 58.5 习题

<div data-mb-exercise="ch58-ex01">

证明任意 Lipschitz 函数的 Zygmund 半范数不超过 Lipschitz 常数的两倍；再对 $f(x)=|\sin(x/2)|$ 的周期延拓，查看在 $x=0$ 处获得的二阶差分比值，说明该因子二不能普遍减小。

</div>

<div data-mb-exercise="ch58-ex02">

从一阶差分的倍步长恒等式独立推出 58.2 的 $m$ 步精确表达式及对数连续模的界。

</div>

<div data-mb-exercise="ch58-ex03">

用 $\sin^2 t\le\min\{1,t^2\}$ 严格核对 58.3 级数的 Zygmund 半范数不超过十。

</div>

<div data-mb-exercise="ch58-ex04">

对 58.3 的级数，给出 $h_m=2^{-m}$ 时斜率的下界以及从 58.2 得到的上界，并解释为什么它既不 Lipschitz 又属于所有低于一阶的 Hölder 类。

</div>

<div data-mb-exercise="ch58-ex05">

证明 $\widehat{D_h^2 f}(n)$ 的公式，并通过选择 $h$ 得到 58.4 的逐个系数估计。计算 58.3 中级数在正频率 $2^j$ 的 Fourier 系数，核对衰减的阶。

</div>

[本章习题解答](SOLUTIONS.md#第五十八章)
