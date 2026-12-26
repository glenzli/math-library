# 第九十六章　从迹指数到矩阵 Bernstein 界：非交换和的标量方差预算

上一章讨论的高斯或随机符号矩阵和已经可以用迹矩控制。但若每一项本身是任意有界的随机 Hermitian 阵，如何得到随整体方差和单项最大幅度变化的指数尾部？这里引入迹指数方法，把标量指数函数关于矩阵全谱的比较与 Golden–Thompson 迹不等式结合。它给出一条完整可计算的矩阵 Bernstein 型上界；代价是方差预算为各项方差矩阵算子范数之和，而不是其总和的算子范数。我们会明确保留这个差别。

## 96.1　由一个有界随机矩阵控制指数矩

设 $X_1,\ldots,X_m$ 为独立随机 Hermitian $n\times n$ 矩阵，满足 $\mathbb E X_i=0$ 且 $\|X_i\|_{\mathrm{op}}\le L$ 几乎必然，其中 $L>0$。令
$$
S=\sum_iX_i,\qquad v_i=\|\mathbb E X_i^2\|_{\mathrm{op}},\qquad v=\sum_i v_i.
$$
这里 $\mathbb E X_i^2$ 是正半定矩阵；注意 $v$ 是非负标量。若 $v=0$，则全部 $X_i$ 恒零几乎必然：$\mathbb E\operatorname{Tr}X_i^2=\mathbb E\|X_i\|_F^2=0$。故下文考虑 $v>0$。

**引理 96.1（单项矩阵指数界）。** 对 $\theta\ge0$，记
$$
g_L(\theta)=\frac{e^{\theta L}-1-\theta L}{L^2}.
$$
则
$$
\mathbb E e^{\theta X_i}\preceq I+g_L(\theta)\mathbb E X_i^2
\preceq e^{g_L(\theta)v_i}I.
\tag{96.1}
$$

**证明。** 对任意 $x\in[-L,L]$，
$$
e^{\theta x}=1+\theta x+\sum_{k\ge2}\frac{\theta^k x^k}{k!}
\le1+\theta x+x^2\sum_{k\ge2}\frac{\theta^k L^{k-2}}{k!}
=1+\theta x+g_L(\theta)x^2.
$$
不等式利用 $x^k\le |x|^k\le x^2L^{k-2}$，并且全部级数绝对收敛。对 Hermitian 阵在其谱分解中逐特征值应用，即得到半定序下的同一不等式；取期待，中心化项消失。又 $\mathbb EX_i^2\preceq v_i I$、$1+g_L(\theta)v_i\le e^{g_L(\theta)v_i}$，得结论。证毕。

## 96.2　用 Golden–Thompson 将单项界累积

本节明确使用有限维矩阵分析中的 Golden–Thompson 不等式作为先修定理：对任意同阶 Hermitian 矩阵 $A,B$，
$$
\operatorname{Tr} e^{A+B}\le\operatorname{Tr}(e^A e^B).
\tag{96.2}
$$
右端非负实数，因为迹循环性将其写成正定矩阵 $e^{B/2}e^Ae^{B/2}$ 的迹。它不是矩阵半定序 $e^{A+B}\preceq e^Ae^B$，也不是指数乘法等式；只有迹形式可直接在以下论证中使用。

**命题 96.2（标量指数矩预算的累积）。** 对独立随机 Hermitian 矩阵 $Z_i$，若对某固定实 $\theta$ 有 $\mathbb E e^{\theta Z_i}\preceq e^{a_i}I$，$a_i$ 为确定实数，且这些指数迹期望有限，则
$$
\mathbb E\operatorname{Tr}e^{\theta\sum_i Z_i}\le n e^{\sum_i a_i}.
\tag{96.3}
$$

**证明。** 设 $S_{k-1}=\sum_{i<k}Z_i$。Golden–Thompson 给
$$
\operatorname{Tr}e^{\theta(S_{k-1}+Z_k)}\le
\operatorname{Tr}\big(e^{\theta S_{k-1}}e^{\theta Z_k}\big).
$$
条件于前 $k-1$ 个变量，独立性使 $\mathbb E e^{\theta Z_k}$ 保持既定期望。又 $e^{\theta S_{k-1}}$ 正定，故乘上一个半定序不等式再取迹保持该不等式（可用正平方根两边夹乘验证）。于是条件期待至多 $e^{a_k}\operatorname{Tr}e^{\theta S_{k-1}}$。迭代至初始和零，其指数迹为 $n$，得到 (96.3)。对于有界矩阵，这些积分均有限；一般满足所述的可积条件时同样使用非负条件期望。证毕。

将引理 96.1 的 $a_i=g_L(\theta)v_i$ 代入命题，即得
$$
\mathbb E\operatorname{Tr}e^{\theta S}\le n e^{g_L(\theta)v}.
\tag{96.4}
$$
这个证明选择把每个单项方差矩阵变成标量上界后再累加。若想保留矩阵方向信息，例如期望最后出现 $\|\sum_i\mathbb E X_i^2\|$，就不能在此处提前标量化，而需要比 (96.2) 的简单逐项使用更强的迹指数工具。本章不把两种方差预算混同。

## 96.3　优化指数参数得到 Bernstein 型尾

**定理 96.3（标量方差预算下的矩阵 Bernstein 界）。** 对上述独立中心化有界 Hermitian 矩阵和、$t>0$，
$$
\Pr(\|S\|_{\mathrm{op}}\ge t)
\le \min\left\{1,\ 2n\exp\left(-\frac{t^2}{2(v+Lt/3)}\right)\right\}.
\tag{96.5}
$$

**证明。** 对 $0\le\theta<3/L$，因整数 $k\ge2$ 有 $k!\ge2\cdot3^{k-2}$（从 $k=2$ 起归纳），
$$
g_L(\theta)=\sum_{k\ge2}\frac{\theta^kL^{k-2}}{k!}
\le\frac{\theta^2}{2(1-\theta L/3)}.
$$
又在 $\lambda_{\max}(S)\ge t$ 的事件上 $\operatorname{Tr}e^{\theta S}\ge e^{\theta t}$ 对 $\theta>0$ 成立。由 Markov 及 (96.4)，上尾概率至多
$$
n\exp\left(-\theta t+\frac{\theta^2 v}{2(1-\theta L/3)}\right).
$$
取 $\theta=t/(v+Lt/3)$，因 $v>0$ 有 $\theta L/3<1$，并给指数 $-t^2/[2(v+Lt/3)]$。同样对 $-S$ 应用该界（独立项 $-X_i$ 具有相同范数和平方期待），控制 $\lambda_{\min}(S)\le-t$ 的事件。两尾取并集、再与一比较，得结论。证毕。

该界的指数在 $Lt$ 相对于 $v$ 小的区域近似 $-t^2/(2v)$，而在 $Lt\gg v$ 时接近 $-3t/(2L)$，体现了小偏差的高斯式行为和大偏差的一次指数尺度。若给定失败概率 $\delta$，设 $h=\log(2n/\delta)>0$，(96.5) 直接给一个方便的上界。

**推论 96.4（显式概率阈值）。** 对 $0<\delta<1$，有
$$
\Pr\!\left(\|S\|_{\mathrm{op}}>
\sqrt{2vh}+\frac{2Lh}{3}\right)\le\delta,\qquad h=\log(2n/\delta).
\tag{96.6}
$$

**证明。** 取 $t=\sqrt{2vh}+2Lh/3$。直接展开 $t^2$ 可见 $t^2\ge2h(v+Lt/3)$（两端公共的 $2vh$ 与平方一次项消去后，剩余交叉项非负）。代入定理 96.3 得 $2ne^{-h}=\delta$。证毕。

若已知的是某一矩阵的各向同性方差情况（每项方差期待恰为标量乘单位阵），则这里的标量预算 $v$ 与总方差矩阵范数相等。一般方差方向分离的情况，两者可能相差大；不能把 (96.5) 所证明的尾界擅自换成较小的方差预算。

## 习题

[查看本章题解](SOLUTIONS.md#第九十六章)

<div data-mb-exercise="ch96-ex01">

**习题 96.1。** 令 $X=\epsilon B$，其中 $B$ 为确定 Hermitian 阵、$\epsilon$ 为对称符号，$\|B\|\le L$。直接求 $\mathbb E X^2$、$\mathbb E e^{\theta X}$，比较与引理 96.1 的界。

</div>

<div data-mb-exercise="ch96-ex02">

**习题 96.2。** 核查 $g_L(\theta)\le\theta^2/[2(1-\theta L/3)]$ 的级数证明，并解释为何后一个表达式只用于 $0\le\theta<3/L$。

</div>

<div data-mb-exercise="ch96-ex03">

**习题 96.3。** 对 $m$ 张独立 $X_i=\epsilon_i B$，$\|B\|=L>0$，写出定理 96.3 的 $v$ 和尾界，并从标量符号和描述 $\|S\|$ 的精确形式。

</div>

<div data-mb-exercise="ch96-ex04">

**习题 96.4。** 对 $X_i=\epsilon_i e_ie_i^*$、$i=1,\ldots,n$，求本章使用的标量预算 $v$ 与矩阵方差和的算子范数，解释为什么一般不能用后者替换定理 96.3 中的前者。

</div>

<div data-mb-exercise="ch96-ex05">

**习题 96.5。** 对 $v,L,h>0$，解关于 $t$ 的不等式 $t^2\ge2h(v+Lt/3)$，给出最小正阈值，并核对推论 96.4 给的简洁阈值不小于它。

</div>
