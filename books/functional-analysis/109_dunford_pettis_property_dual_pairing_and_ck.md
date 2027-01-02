# 第一百零九章　Dunford–Pettis 性质的双弱配对判据与连续函数空间

第108章讨论了 Schur 性质，即弱收敛序列的范数收敛性。Dunford–Pettis 性质则要求任意弱紧算子将弱收敛序列映为范数收敛序列。本章建立这一空间性质的双弱零配对判据，并借助公共支配测度和一致可积性证明连续函数空间具有该性质。

## 109.1 弱紧性、完全连续性与 DP 性质

对同一标量域（实或复）的 Banach 空间 $X,Y$，称有界线性算子 $T:X\to Y$ 为完全连续（在本章采纳序列定义），若 $x_n\rightharpoonup x$ 蕴含 $\|Tx_n-Tx\|\to0$。称算子弱紧，若单位球的像在 $Y$ 的弱拓扑下相对紧。紧算子一定弱紧且完全连续：若弱收敛序列的像不范数收敛到目标像，可以取范数距离保持正下界的子序列；紧性使其有范数收敛子列，弱收敛迫使范数极限等于目标像，矛盾。

称 $X$ 具有 Dunford–Pettis 性质（简称 DP 性质），若对每个 Banach 空间 $Y$，每个弱紧的 $T:X\to Y$ 都完全连续。该空间性质应与有限测度上 $L^1$ 弱紧集的一致可积性刻画，即 Dunford–Pettis 紧性定理，相区分；后者是下述证明所用的外部输入。

**定理 109.1。** 设 $X$ 为实或复 Banach 空间，则 $X$ 有 DP 性质当且仅当对任意两列满足下述条件的向量与泛函，有

$$
x_n\rightharpoonup0\text{ 在 }X,\quad
\varphi_n\rightharpoonup0\text{ 在 }X^*
\quad\Longrightarrow\quad
\varphi_n(x_n)\to0.
$$

其中 $\varphi_n\rightharpoonup0$ 指对任意 $x^{**}\in X^{**}$ 均有 $x^{**}(\varphi_n)\to0$；弱星收敛只要求对任意 $x\in X$ 有 $\varphi_n(x)\to0$，即只测试规范像 $J_X(X)\subset X^{**}$。由一致有界原理，两种假设均保证相应序列范数有界，但不能互换。

**证明边界。** 第109.2节证明双弱配对条件推出 DP 性质；第109.3节构造 $c_0$ 值弱紧算子证明逆向。两方向在书内给出，调用第46章弱紧伴随与 Gantmacher 判据，并采用 Eberlein–Šmulian 定理的弱紧序列刻画作为外部输入。

## 109.2 双弱配对推出弱紧算子完全连续

假设双弱零配对条件成立，且 $T:X\to Y$ 为弱紧算子。设 $x_n\rightharpoonup0$，反设 $\|Tx_n\|$ 不趋零，则取子序列仍记为 $x_n$，使 $\|Tx_n\|\ge\epsilon>0$。由 Hahn–Banach 选 $y_n^*\in Y^*$ 满足

$$
\|y_n^*\|\le1,\qquad y_n^*(Tx_n)=\|Tx_n\|\ge\epsilon.
$$

由第46章的 Gantmacher 定理，弱紧算子的伴随 $T^*$ 仍弱紧，故 $(T^*y_n^*)$ 位于某个弱紧子集中。应用 Eberlein–Šmulian 定理选子列 $T^*y_{n_j}^*\rightharpoonup\varphi$ 于 $X^*$。令 $\psi_j=T^*y_{n_j}^*-\varphi$，则 $\psi_j\rightharpoonup0$，且 $x_{n_j}\rightharpoonup0$，由双弱配对假设得 $\psi_j(x_{n_j})\to0$。另外，对固定泛函 $\varphi\in X^*$，有 $\varphi(x_{n_j})\to0$，故

$$
y_{n_j}^*(Tx_{n_j})=(T^*y_{n_j}^*)(x_{n_j})
=\psi_j(x_{n_j})+\varphi(x_{n_j})\to0,
$$

这与其下界为 $\epsilon$ 矛盾。对任意弱收敛序列减去弱极限，即得相应结论，故 $T$ 完全连续。

## 109.3 由 DP 性质推出双弱配对判据

假设 $X$ 具有 DP 性质，且 $x_n,\varphi_n$ 满足定理中的两个弱零条件。定义

$$
Tx=(\varphi_n(x))_{n\ge1}.
$$

弱收敛 $\varphi_n\rightharpoonup0$ 蕴含对每个固定 $x\in X$ 上 $\varphi_n(x)\to0$，故 $T$ 的值域包含于 $c_0$。一致有界原理给 $\sup_n\|\varphi_n\|<\infty$，所以 $T:X\to c_0$ 有界线性。

由 $c_0^*=\ell^1$、$c_0^{**}=\ell^\infty$ 的标准识别，$c_0$ 的规范像为通常包含的 $c_0\subset\ell^\infty$。设 $e_n$ 为 $\ell^1$ 的标准坐标向量，则 $(T^*e_n)(x)=e_n(Tx)=\varphi_n(x)$ 对所有 $x\in X$ 成立，故 $T^*e_n=\varphi_n$。因此对任意 $x^{**}\in X^{**}$ 有

$$
(T^{**}x^{**})_n=x^{**}(T^*e_n)=x^{**}(\varphi_n).
$$

这里 $\varphi_n$ 在 $X^*$ 的弱拓扑下趋零，所以右端趋零。于是 $T^{**}X^{**}\subset c_0$（在双对偶中的规范像），Gantmacher 判据表明 $T$ 弱紧。按 DP 性质，$\|Tx_n\|_\infty\to0$，从而 $|\varphi_n(x_n)|\le\|Tx_n\|_\infty\to0$。即得逆命题。

弱星零假设只能保证 $T:X\to c_0$ 有界，不能保证其双伴随像落入 $c_0$。例如取 $X=c_0$、$\varphi_n$ 为其对偶 $\ell^1$ 中的坐标评价，则 $\varphi_n\rightharpoonup^*0$，而上述构造的 $T=I_{c_0}$。其双伴随在 $\ell^\infty$ 上为恒等，像包含常数一序列而不包含于 $c_0$ 的规范像，故该算子不弱紧。

## 109.4 C(K) 的 Dunford–Pettis 性质

令 $K$ 为任意非空紧 Hausdorff 空间，本节先讨论实 $C(K)$（复版本的相同证明使用有限正则复 Borel 测度）。由 Riesz 表示定理，实 $C(K)^*$ 等距同构于有限正则实符号 Borel 测度的空间 $M(K)$，范数为全变差。设 $f_n\rightharpoonup0$ 于 $C(K)$、$\mu_n\rightharpoonup0$ 于 $M(K)$。欲证 $\int f_n\,d\mu_n\to0$。

定义有限正则支配测度

$$
\lambda=\sum_{n=1}^\infty\frac{2^{-n}}{1+\|\mu_n\|}\,|\mu_n|.
$$

总质量至多一，且每个 $\mu_n\ll\lambda$。可数和仍正则：先对有限部分和用正则逼近，再以总变差很小的尾部控制误差。由 Radon–Nikodym 定理，写 $\mu_n=g_n\lambda$、$g_n\in L^1(\lambda)$。映射 $J:g\mapsto g\lambda$ 等距嵌入 $L^1(\lambda)\to M(K)$，因为符号测度的总变差为 $\int |g|d\lambda$；这些测度正则性可由 $|g|$ 积分的绝对连续性结合 $\lambda$ 的正则性得到：给任意 Borel 集 $E$，取紧集 $C\subseteq E\subseteq O$（$O$ 开），使 $\lambda(O\setminus C)$ 足够小，则 $\int_{O\setminus C}|g|\,d\lambda$ 任意小。于是总变差测度 $|g|\lambda$ 正则，所定义的符号（或复）测度也正则。若 $\lambda=0$，原来的测度列全为零，结论直接成立。

由 $J$ 线性等距且 $L^1(\lambda)$ 完备，像 $J(L^1(\lambda))$ 为 $M(K)$ 中的闭线性子空间。任给 $\psi\in(L^1(\lambda))^*$，$\psi\circ J^{-1}$ 在像上连续，由 Hahn–Banach 定理延拓为 $\widetilde\psi\in M(K)^*$。因 $\mu_n=Jg_n\rightharpoonup0$，有 $\psi(g_n)=\widetilde\psi(\mu_n)\to0$，故 $g_n\rightharpoonup0$ 于 $L^1(\lambda)$。序列及其弱极限组成弱紧集，所以可应用有限测度上的 Dunford–Pettis 紧性定理（外部输入：弱相对紧的 $L^1$ 集合一致可积），得到

$$
\lim_{R\to\infty}\sup_n\int_{\{|g_n|>R\}}|g_n|d\lambda=0.
$$

另一方面，$f_n$ 弱收敛于零蕴涵逐点 $f_n(x)\to0$（点评价是连续泛函），并由一致有界性原理有 $M=\sup_n\|f_n\|_\infty<\infty$。支配收敛得 $\int|f_n|d\lambda\to0$。于是

$$
\left|\int f_n\,d\mu_n\right|
\le R\int|f_n|d\lambda+M\int_{\{|g_n|>R\}}|g_n|d\lambda.
$$

给定任意 $\eta>0$，由一致可积性选 $R>0$，使 $M\sup_n\int_{\{|g_n|>R\}}|g_n|d\lambda<\eta/2$（$M=0$ 时配对恒零）；再由 $\int|f_n|d\lambda\to0$ 取充分大的 $n$，使第一项小于 $\eta/2$。故 $\int f_n\,d\mu_n\to0$。复标量情形同理采用有限正则复 Borel 测度、复 Radon–Nikodym 密度和复 Hahn–Banach 定理，截断估计对模取值，仍可由有限测度上一致可积性得到结论。因此由定理109.1，实、复 $C(K)$ 均具有 DP 性质；$K$ 为空时空间为零，结论直接成立。由第102章表示定理及有界线性等距同构保持双弱配对判据的事实，带序单位且范数为序单位范数的实 AM 空间也具有 DP 性质。

## 109.5 习题

<div data-mb-exercise="ch109-ex01">

区分紧算子、弱紧算子与完全连续算子的定义。证明紧算子一定完全连续，并说明为什么这不自动推出所有弱紧算子完全连续。

</div>

<div data-mb-exercise="ch109-ex02">

假设双弱配对条件成立，用弱紧伴随及弱收敛子列证明任意弱紧算子完全连续。

</div>

<div data-mb-exercise="ch109-ex03">

构造 $T:X\to c_0$ 以证明定理 109.1 的反方向，写出 $T^{**}$ 的各坐标并证明相应序列趋于零。

</div>

<div data-mb-exercise="ch109-ex04">

对弱零测度列构造共同支配测度 $\lambda$，证明 Radon–Nikodym 密度在 $L^1(\lambda)$ 中也是弱零的。

</div>

<div data-mb-exercise="ch109-ex05">

以 109.4 的积分截断证明 $C(K)$ 的 DP 性质。取紧空间 $K=[0,1]$，构造连续函数的范数一弱零序列，说明 DP 性质不意味着 Schur 性质。

</div>

[本章习题解答](SOLUTIONS.md#第一百零九章)
