# 第十三章　强逼近能不能始终待在单位球内

第八章用双交换子识别了星代数的强闭包。给定闭包里的算子，我们已经知道可以在任意有限组向量上找近似，却不知道这些近似的范数要不要越来越大。本章证明近似可以与目标共享同一个范数上界：先处理自伴算子，用一对预解式把任意大小的近似压回单位球；再放进二阶块矩阵，同时逼近算子和它的伴随。

## 13.1 自伴部分的强近似

沿用第八章对第二变量线性的内积。设 $\mathcal A\subseteq\mathcal B(H)$ 是具体含幺 $C^*$ 子代数，包含环境单位 $I$，令 $\mathcal M=\mathcal A''$。记 $\mathcal A_{\mathrm{sa}}=\{a\in\mathcal A:a^*=a\}$，并类似定义 $\mathcal M_{\mathrm{sa}}$。

**自伴近似。** $\mathcal A_{\mathrm{sa}}$ 在强算子拓扑下稠密于 $\mathcal M_{\mathrm{sa}}$。

**证明。** 对 $b=b^*\in\mathcal M$，按双交换子定理取一个弱算子收敛到 $b$ 的网 $a_\iota\in\mathcal A$。取伴随是弱算子连续的，故 $(a_\iota+a_\iota^*)/2$ 仍弱收敛到 $b$。若 $b$ 不在 $\mathcal A_{\mathrm{sa}}$ 的强闭包里，就有向量 $x_1,\ldots,x_m$，使 $(bx_1,\ldots,bx_m)$ 不在 $\{(ax_1,\ldots,ax_m):a\in\mathcal A_{\mathrm{sa}}\}$ 的范数闭包里。后者是 $H^{\oplus m}$ 中一个闭实线性子空间。按实内积投影到其正交补，就有 $y_1,\ldots,y_m$，使
$$
T\ \longmapsto\ \operatorname{Re}\sum_{\ell=1}^m\langle y_\ell,Tx_\ell\rangle
$$
在所有 $a\in\mathcal A_{\mathrm{sa}}$ 上为零，但在 $b$ 上不为零。这是弱算子连续函数，与已得的弱逼近矛盾。

缺少的是统一范数界。不能仅从一个强收敛网就断言其范数有统一界；例如在无限维空间里，按所有有限维子空间 $E$ 的包含关系做网，取单位向量 $\eta_E\in E^\perp$，则 $(\dim E)P_{\mathbb C\eta_E}$ 强趋于零，但每条尾网的范数仍无界，其中 $P_{\mathbb C\eta_E}$ 是到这条直线的正交投影。

## 13.2 用两个预解式压缩范数

**Kaplansky 稠密性，自伴情形。** 对任意自伴缩量 $T\in\mathcal M$，存在 $a_\iota\in\mathcal A_{\mathrm{sa}}$，使 $\|a_\iota\|\le1$ 且 $a_\iota\to T$ 强收敛。

**证明。** 选取实函数
$$
f(t)=\frac{2t}{1+t^2}=\frac{1}{t-i}+\frac{1}{t+i}.
$$
它在全实轴上满足 $|f|\le1$，限制到 $[-1,1]$ 时连续且严格递增，从 $-1$ 到 $1$。设 $g:[-1,1]\to[-1,1]$ 是该限制的逆。连续函数演算给自伴 $b=g(T)\in\mathcal M$，并且 $f(b)=T$。按上节取 $b_\iota\in\mathcal A_{\mathrm{sa}}$ 强趋于 $b$，不假定它们有统一范数界。

对 $z=i$ 或 $z=-i$，每个自伴 $b_\iota$ 都有 $\|(b_\iota-zI)^{-1}\|\le1$，由实谱上的函数 $t\mapsto(t-z)^{-1}$ 的上界直接得到。预解恒等式给
$$
(b_\iota-zI)^{-1}-(b-zI)^{-1}
 =(b_\iota-zI)^{-1}(b-b_\iota)(b-zI)^{-1}.
$$
对任意固定 $x$，右端先用 $(b-zI)^{-1}x$ 这一固定向量测强收敛，再用最左项的统一界。因此两族预解式均强收敛。相加可知 $a_\iota=f(b_\iota)\to T$ 强收敛，且 $a_\iota\in\mathcal A_{\mathrm{sa}}$、$\|a_\iota\|\le1$。这个证明没有把不受控制的 $b_\iota$ 代入一个任意连续函数并假定演算仍强连续；统一界来自预解式本身。

若 $0\le T\le I$，可先近似自伴缩量 $2T-I$，再把近似送入 $a\mapsto(a+I)/2$，所以正缩量也能由 $\mathcal A$ 内的正缩量强逼近。

## 13.3 块矩阵让算子和伴随同时逼近

**Kaplansky 稠密性，一般情形。** 对任意 $\|T\|\le1$ 的 $T\in\mathcal M$，存在 $\|a_\iota\|\le1$ 的 $a_\iota\in\mathcal A$，使 $a_\iota\to T$ 且 $a_\iota^*\to T^*$ 强收敛。称这样的收敛为强星收敛。

**证明。** 在 $H\oplus H$ 上，$M_2(\mathcal A)$ 的强闭包恰是 $M_2(\mathcal M)$：限制到某一输入分量再投影到一个输出分量得到逐块强收敛；反过来，有限个分量的逐块逼近可以合成同一个强逼近。块算子
$$
X=\begin{pmatrix}0&T\\ T^*&0\end{pmatrix}
$$
自伴且是缩量，因为其平方为 $\operatorname{diag}(TT^*,T^*T)$。由自伴情形，取强趋于 $X$ 的自伴缩量矩阵 $X_\iota\in M_2(\mathcal A)$。其右上块 $a_\iota$ 范数至多为 $\|X_\iota\|$，左下块为 $a_\iota^*$。分别在 $(0,x)$、$(x,0)$ 上测强收敛，得到所求的两种强逼近。

在可分的 $H$ 上，还可以用序列：取单位球的可数稠密集 $\{x_j:j\ge1\}$，第 $n$ 次只要求算子与伴随在前 $n$ 条向量的误差都小于 $1/n$。由统一的范数界，这些有限测试自动延伸到每一条向量。一般 $H$ 不作这一可数假设，陈述应保留网。

## 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 若一网自伴算子 $b_\iota$ 强收敛到自伴 $b$，对固定 $z\notin\mathbb R$ 证明预解式强收敛，给出用 $\operatorname{Im}z$ 表示的误差界。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 求 $f(t)=2t/(1+t^2)$ 在 $[-1,1]$ 上的逆 $g$。说明为什么选择另一个代数根不能连续地穿过 $0$。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 在无限维 Hilbert 空间，按所有有限维子空间的包含关系，构造自伴有限秩算子的网，它强收敛到 $0$，但任意尾网中的范数都无界。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 设 $X=\begin{pmatrix}0&T\\T^*&0\end{pmatrix}$。直接证明 $\|X\|=\|T\|$，并写出如果自伴块矩阵 $X_\iota$ 强趋于 $X$，右上块与其伴随各由哪条测试向量控制。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 在可分 $H$ 上，设 $0\le T\le I$ 位于 $\mathcal A''$ 中。构造 $\mathcal A$ 内正缩量组成的强逼近序列，说明为什么不要求这些近似是投影。

</div>

[本章习题解答](SOLUTIONS.md#第十三章)
