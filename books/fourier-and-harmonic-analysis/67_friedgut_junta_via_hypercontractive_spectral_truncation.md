# 第六十七章　超收缩频谱截断与 Friedgut 小坐标集逼近

一个函数依赖成千上万个坐标，是否意味着每个坐标都必须保留才能近似其输出？对布尔函数而言，如果总影响度很小，那么多数取值可以由少量坐标决定，即使无法事先指出这些坐标。本章证明 Friedgut 小坐标集逼近定理的一种明确量化版本。关键是把第65章的逐坐标 Fourier 估计从全局最大影响度推广到尚未选中的坐标，再联合控制遗漏的低频与高频能量。

## 67.1 坐标条件平均是 Fourier 投影

设 $f:\Omega_n\to\{-1,1\}$，对 $J\subseteq[n]$ 定义

$$
g_J(x)=\mathbb E[f(X)\mid X_J=x_J].
$$

此处 $X$ 均匀，所以该条件期望可直接写成对固定 $J$ 外所有坐标符号求平均。对 Fourier 字符 $\chi_S(X)=\prod_{i\in S}X_i$，若 $S\subseteq J$，条件平均就是 $\chi_S(x)$；否则至少一个未固定的符号平均为零。因此

$$
g_J(x)=\sum_{S\subseteq J}\widehat f(S)\chi_S(x),\qquad
\|f-g_J\|_2^2=\sum_{S\nsubseteq J}|\widehat f(S)|^2.
$$

任何只依赖 $J$ 的实值函数 $u$ 的 Fourier 支持也在 $J$ 的子集上，故 $f-g_J$ 与 $g_J-u$ 正交。这证明 $g_J$ 是这些函数中平方误差最小者。它的取值在 $[-1,1]$ 内，但一般还不是布尔函数。

## 67.2 对遗漏坐标的低频估计

令 $I_i=I_i(f)$、$I=\sum_i I_i$。若 $I=0$，所有非空 Fourier 系数均为零，$f$ 恒定，空坐标集已经足够。以下设 $I>0$。第65章的逐坐标超收缩估计为

$$
\sum_{S\ni i}3^{-|S|}|\widehat f(S)|^2\le I_i^{3/2}.
$$

因此对任意正整数 $k$，

$$
\sum_{\substack{S\ni i\\|S|\le k}}|\widehat f(S)|^2\le3^k I_i^{3/2}.
$$

给定阈值 $\tau>0$，设置 $J=\{i:I_i\ge\tau\}$，则 $|J|\tau\le I$，而对每个 $i\notin J$ 有 $I_i<\tau$。每个 $S\nsubseteq J$ 至少包含一个遗漏坐标，故

$$
\begin{aligned}
\sum_{\substack{S\nsubseteq J\\|S|\le k}}|\widehat f(S)|^2
&\le\sum_{i\notin J}\sum_{\substack{S\ni i\\|S|\le k}}|\widehat f(S)|^2\\
&\le3^k\sum_{i\notin J}I_i^{3/2}\le3^k\sqrt{\tau}\,I.
\end{aligned}
$$

可能有同一个 $S$ 被多次计数，但各项非负，所以上式方向不受影响。对于其余次数 $|S|>k$，直接使用 $I=\sum_S|S|\,|\widehat f(S)|^2$，得到

$$
\sum_{|S|>k}|\widehat f(S)|^2\le\frac{I}{k+1}.
$$

联合两部分及条件平均公式，得对任意 $k\ge1,\tau>0$ 成立的关键界：

$$
\|f-g_J\|_2^2\le3^k\sqrt{\tau}\,I+\frac{I}{k+1}.
$$

## 67.3 取参数与布尔化

给定目标误差 $0<\varepsilon<1$，在 $I>0$ 时取

$$
k=\max(1,\lceil 2I/\varepsilon\rceil),\qquad
\tau=\left(\frac{\varepsilon}{2I3^k}\right)^2.
$$

则上节两个误差项分别为 $\varepsilon/2$ 和至多 $\varepsilon/2$。这个选择也允许 $\tau>1$，此时没有坐标达到阈值，上述估计依然成立。于是

$$
\|f-g_J\|_2^2\le\varepsilon,\qquad
|J|\le \min\left\{n,\frac{4I^3 3^{2k}}{\varepsilon^2}\right\}.
$$

定义 $h(x)=1$ 若 $g_J(x)\ge0$，否则 $h(x)=-1$。它只依赖 $J$，且当 $h(x)\ne f(x)$ 时，必有 $|f(x)-g_J(x)|\ge1$，故 $\mathbb P(f\ne h)\le\|f-g_J\|_2^2\le\varepsilon$。

实际上还可精确计算阈值分类的误差。在固定 $x_J$ 的纤维上，$f$ 取 $1$ 的概率 $(1+g_J)/2$，取 $-1$ 的概率 $(1-g_J)/2$；取多数符号的错误概率为 $(1-|g_J|)/2$。所以它是所有依赖 $J$ 的布尔函数中错误概率最小的一个，且

$$
\mathbb P(f\ne h)=\mathbb E\frac{1-|g_J|}{2}
\le\frac12\mathbb E(1-g_J^2)
=\frac12\|f-g_J\|_2^2.
$$

最后一式来自正交分解及 $\mathbb E f^2=1$。由此得到比直接点态界更强的 $\varepsilon/2$ 误差估计（无需重新取参数）。这就是 Friedgut 定理的一种定量形式：总影响度固定、近似误差固定时，所需坐标数的上界与原维数无关。称只依赖少数坐标的布尔函数为小坐标集函数（junta）。此处的指数常数没有最优化。

## 67.4 什么能近似，什么不能近似

例如 $f(x)=\prod_{i=1}^r x_i$，它正好依赖 $r$ 个坐标，前 $r$ 个影响度都是一，其余为零；总影响度为 $r$。若 $J$ 遗漏至少一个前 $r$ 坐标，则 $g_J=0$，因此任何仅依赖 $J$ 的布尔函数与 $f$ 的不一致概率均为 $1/2$。这说明坐标集大小不能完全独立于总影响度。

另一种例子是 $f=2\mathbf1_A-1$，其中 $A$ 为固定 $r\ge1$ 个坐标的子立方体。第66章给出 $\alpha=2^{-r}$，$I=2r2^{-r}$。虽然精确函数依赖 $r$ 个坐标，但常值 $-1$ 的错误概率只有 $2^{-r}$。当目标误差大于等于这一值时，根本无需保留坐标；这与总影响度趋零一致。逼近定理只承诺均匀概率下多数输入的输出正确，而不是所有输入都正确。

## 67.5 习题

<div data-mb-exercise="ch67-ex01">

直接计算坐标条件平均 $g_J$ 的 Fourier 系数，并用正交性证明它在所有依赖 $J$ 的实值函数中平方误差最小。

</div>

<div data-mb-exercise="ch67-ex02">

从逐坐标超收缩估计推导阈值坐标集 $J=\{i:I_i\ge\tau\}$ 的遗漏低频界 $3^k\sqrt{\tau}I$，再导出条件平均的总平方误差上界。

</div>

<div data-mb-exercise="ch67-ex03">

按照本章给定的 $k,\tau$，证明坐标数界以及 $\|f-g_J\|_2^2\le\varepsilon$，处理总影响度为零和阈值超过一两种特殊情况。

</div>

<div data-mb-exercise="ch67-ex04">

证明多数符号分类在固定坐标集 $J$ 的布尔预测者中最优，并证明其最小错误概率等于 $\mathbb E(1-|g_J|)/2$，且不超过平方误差的一半。

</div>

<div data-mb-exercise="ch67-ex05">

对非空子集 $R\subseteq[n]$，设 $f=\chi_R$。求其总影响度，说明任何遗漏一个 $R$ 中坐标的坐标集函数至少有 $1/2$ 的错误概率。

</div>

[本章习题解答](SOLUTIONS.md#第六十七章)
