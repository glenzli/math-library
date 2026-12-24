# 第六十四章　Brezis–Lieb 积分分裂与范数缺陷

弱收敛往往不能保住范数，而逐点收敛也可能遗漏支撑很小的集中质量。如果函数列在 $L^p$ 中有界并且几乎处处收敛，可以比 Fatou 引理更精确地计算这种损失：原函数的 $p$ 次积分等于逐点极限的 $p$ 次积分与误差函数的 $p$ 次积分之和，再加一个趋于零的修正。这是 Brezis–Lieb 引理的内容。证明不需要交换两个未经控制的积分极限，而是先用一个任意小的系数控制大值部分，然后把剩余项交给支配收敛定理。

## 64.1 一个幂次增量的不等式

设 $1\le p<\infty$，$a,b$ 为实或复数，$\varepsilon>0$。存在与 $\varepsilon,p$ 有关的有限常数 $C_{\varepsilon,p}$，使

$$
\left||a+b|^p-|a|^p\right|
\le\varepsilon |a|^p+C_{\varepsilon,p}|b|^p.
$$

当 $p=1$，反三角不等式直接给 $C_{\varepsilon,1}=1$。当 $p>1$，利用实变量函数 $s^p$ 在 $s\ge0$ 上的均值估计与 $||a+b|-|a||\le |b|$，

$$
\left||a+b|^p-|a|^p\right|
\le p(|a|+|b|)^{p-1}|b|.
$$

选 $0<\delta\le1$ 使 $p2^{p-1}\delta\le\varepsilon$。若 $|b|\le\delta|a|$，右侧不超过 $p2^{p-1}\delta|a|^p$；若 $|b|>\delta|a|$，则 $|a|+|b|\le(1+\delta^{-1})|b|$，右侧不超过 $p(1+\delta^{-1})^{p-1}|b|^p$。分别组合得所需不等式。这一证明也包含 $a=0$ 或 $b=0$ 的情况。

## 64.2 Brezis–Lieb 引理

设 $(\Omega,\mathcal A,\mu)$ 为任意测度空间，$f_n\in L^p(\mu)$、$\sup_n\|f_n\|_p<\infty$，并且 $f_n\to f$ 几乎处处。由 Fatou 引理，$f\in L^p(\mu)$。令 $a_n=f_n-f$，则 $a_n\to0$ 几乎处处，且由三角不等式 $\sup_n\|a_n\|_p<\infty$。

欲证明的是

$$
\int_\Omega\bigl(|f_n|^p-|a_n|^p-|f|^p\bigr)\,d\mu\longrightarrow0.
$$

事实上我们将证明被积表达式的 $L^1$ 范数也趋零。记

$$
H_n=|f_n|^p-|a_n|^p-|f|^p.
$$

逐点有 $H_n\to0$。用 64.1 中 $a=a_n,b=f$ 的估计可得

$$
|H_n|\le\varepsilon|a_n|^p+(C_{\varepsilon,p}+1)|f|^p.
$$

定义非负函数 $v_n=(|H_n|-\varepsilon|a_n|^p)_+$（正部）。逐点 $v_n\to0$ 且 $v_n\le(C_{\varepsilon,p}+1)|f|^p$。在固定 $\varepsilon$ 下由支配收敛得 $\int v_n\to0$，而 $|H_n|\le\varepsilon|a_n|^p+v_n$。因此

$$
\limsup_{n\to\infty}\int |H_n|\,d\mu
\le\varepsilon\sup_n\|a_n\|_p^p.
$$

最后令 $\varepsilon\downarrow0$ 得结论。故尤其有范数分裂公式

$$
\|f_n\|_p^p=\|f\|_p^p+\|f_n-f\|_p^p+o(1).
$$

证明不要求空间测度有限，也不要求 $p>1$ 或函数为非负。它使用的是几乎处处收敛及 $L^p$ 一致有界；没有这两个条件时不能无条件应用。

## 64.3 何时没有范数缺陷

若在上述假设下又有 $\|f_n\|_p\to\|f\|_p$，则由分裂公式 $\|f_n-f\|_p^p\to0$，即强收敛。反向由范数的反三角不等式显然成立。若只知道依测度收敛，也可以在范数有界的条件下获得同样分裂：从任一子列中进一步选一条几乎处处收敛的子列（用误差阈值和测度可求和的抽取），在子列上应用引理。如果原分裂误差不趋于零，就会存在误差始终不小于某个正数的子列，这与该子列包含收敛到零的进一步子列矛盾。这里的依测度收敛指全空间意义下 $\mu(\{|f_n-f|>\eta\})\to0$ 对每个 $\eta>0$ 成立，包括无穷测度情形。

在有限测度空间，若另外 $\{|f_n|^p\}$ 一致可积，则结合依测度收敛及 Vitali 的结论，$\|f_n\|_p^p\to\|f\|_p^p$，从而强收敛。不过分裂公式本身不需要一致可积，所以也能刻画不强收敛时的缺陷。

## 64.4 有集中项而没有逐点可见误差的例子

在 $(0,1)$ 上令

$$
f_n(x)=1+n^{1/p}\mathbf{1}_{(0,1/n)}(x).
$$

对每个固定 $x>0$，充分大的 $n$ 时 $f_n(x)=1$，故 $f_n\to f=1$ 几乎处处。误差函数的 $p$ 次积分恒为一，而

$$
\|f_n\|_p^p=1-\frac1n+\frac1n(1+n^{1/p})^p
=1-\frac1n+(1+n^{-1/p})^p\longrightarrow2.
$$

因此极限函数的 $p$ 次积分为一，另一个一正好是误差函数的 $p$ 次积分。这个例子没有强收敛；即使每个固定点最终都不再看到误差，范数缺陷仍然存在。

在无穷测度空间还有另一种现象：令 $f_n=\mathbf{1}_{(n,n+1)}$ 定义在 $\mathbb R$，则 $f_n\to0$ 几乎处处，且 $\|f_n\|_p^p=1$。没有越来越高的尖峰，质量只是移到了无穷远。分裂公式在这两个例子都成立，但误差保留下来的机制不同，不应把所有范数缺陷都解释成高值集中。

## 64.5 习题

<div data-mb-exercise="ch64-ex01">

对 $p=2$ 直接展开平方，证明 64.1 的不等式可取 $C_{\varepsilon,2}=1+\varepsilon^{-1}$，并说明复数情形需取交叉项的实部。

</div>

<div data-mb-exercise="ch64-ex02">

从 64.1 独立完成 Brezis–Lieb 引理的证明，严格说明为什么固定 $\varepsilon$ 后可以用支配收敛，而不是直接对 $|f_n|^p$ 使用。

</div>

<div data-mb-exercise="ch64-ex03">

在有限测度空间，已知 $f_n\to f$ 几乎处处且 $\sup_n\|f_n\|_p<\infty$。证明若 $\|f_n\|_p\to\|f\|_p$ 则 $f_n\to f$ 强收敛；反向也证明。

</div>

<div data-mb-exercise="ch64-ex04">

计算 64.4 的集中例子中 $p=2$ 的精确范数分裂余项，并判断其强收敛性。同时说明 $p=1$ 时余项具体为何零。

</div>

<div data-mb-exercise="ch64-ex05">

设 $f_n\in L^p(\mathbb R)$ 一致有界且依测度收敛于 $f$。通过可求和测度的子列构造证明分裂公式仍成立，并用平移指标函数的例子说明几乎处处收敛不必等价于全空间依测度收敛。

</div>

[本章习题解答](SOLUTIONS.md#第六十四章)
