# 第一百零九章　Dunford–Pettis 性质、双弱配对与连续函数空间

第108章讨论了一些空间中弱序列收敛是否自动升级为范数收敛。即使没有 Schur 性质，仍可能在加上一个弱紧算子的作用后将弱收敛升级为范数收敛，这便引出 Banach 空间的 Dunford–Pettis 性质。本章先证明它与一个双弱零配对条件等价，再用公共支配测度将连续函数空间的配对问题化为积分空间的一致可积性。

## 109.1 算子性质与空间性质

对实 Banach 空间 $X,Y$，称有界线性算子 $T:X\to Y$ 为完全连续（在本章采纳序列定义），若 $x_n\rightharpoonup x$ 蕴含 $\|Tx_n-Tx\|\to0$。称算子弱紧，若单位球的像在 $Y$ 的弱拓扑下相对紧。紧算子一定弱紧且完全连续：若弱收敛序列的像不范数收敛到目标像，可以取范数距离保持正下界的子序列；紧性使其有范数收敛子列，弱收敛迫使范数极限等于目标像，矛盾。

称 $X$ 具有 Dunford–Pettis 性质（简称 DP 性质），若对每个 Banach 空间 $Y$，每个弱紧的 $T:X\to Y$ 都完全连续。注意不要把这一空间性质与有限测度上 $L^1$ 弱紧集由一致可积刻画的 Dunford–Pettis 定理混为同一陈述；后者将作为本章的一个证明工具。

**定理 109.1。** $X$ 有 DP 性质当且仅当

$$
x_n\rightharpoonup0\text{ 在 }X,\quad
\varphi_n\rightharpoonup0\text{ 在 }X^*
\quad\Longrightarrow\quad
\varphi_n(x_n)\to0.
$$

这里 $X^*$ 的弱收敛指以 $X^{**}$ 的全部元素为测试，不只是相对于 $X$ 的弱星收敛。

**证明边界。** 第109.2节证明双弱配对条件推出 DP 性质；第109.3节构造 $c_0$ 值弱紧算子证明逆向。两方向在书内给出，调用第46章弱紧伴随与 Gantmacher 判据，并采用 Eberlein–Šmulian 定理的弱紧序列刻画作为外部输入。

## 109.2 双弱配对推出弱紧算子完全连续

假设双弱零配对条件成立，且 $T:X\to Y$ 为弱紧算子。设 $x_n\rightharpoonup0$，若 $\|Tx_n\|$ 不趋零，则可选子序列仍记为 $x_n$，使 $\|Tx_n\|\ge\epsilon>0$。由 Hahn–Banach 选 $y_n^*\in Y^*$ 满足

$$
\|y_n^*\|\le1,\qquad y_n^*(Tx_n)=\|Tx_n\|\ge\epsilon.
$$

第46章证明弱紧算子的伴随 $T^*$ 亦弱紧，因此 $(T^*y_n^*)$ 相对弱紧。在 Banach 空间中由 Eberlein–Šmulian 定理，可取子列 $T^*y_{n_j}^*\rightharpoonup\varphi$ 于 $X^*$。令 $\psi_j=T^*y_{n_j}^*-\varphi$，它弱零。同时 $x_{n_j}$ 弱零，所以假设给 $\psi_j(x_{n_j})\to0$；固定的 $\varphi$ 测试亦有 $\varphi(x_{n_j})\to0$。二者相加，

$$
y_{n_j}^*(Tx_{n_j})=(T^*y_{n_j}^*)(x_{n_j})
=\psi_j(x_{n_j})+\varphi(x_{n_j})\to0,
$$

与其至少为 $\epsilon$ 矛盾。由减去弱极限即可处理任意弱收敛序列，故 $T$ 完全连续。

## 109.3 反方向的 c₀ 算子构造

假设 $X$ 具有 DP 性质，且 $x_n,\varphi_n$ 满足定理中的两个弱零条件。定义

$$
Tx=(\varphi_n(x))_{n\ge1}.
$$

弱收敛 $\varphi_n\rightharpoonup0$ 蕴含每个固定 $x\in X$ 上 $\varphi_n(x)\to0$，因此 $T$ 取值于 $c_0$。一致有界原理给 $\sup_n\|\varphi_n\|<\infty$，所以 $T:X\to c_0$ 有界线性。

其弱紧性来自第46章的 Gantmacher 判据。由于 $c_0^*=\ell^1$、$c_0^{**}=\ell^\infty$，$T^*e_n=\varphi_n$ 对自然坐标基 $e_n\in\ell^1$ 成立；故任意 $x^{**}\in X^{**}$ 有

$$
(T^{**}x^{**})_n=x^{**}(T^*e_n)=x^{**}(\varphi_n).
$$

这里 $\varphi_n$ 确实在 $X^*$ 的弱拓扑下趋零，所以右端趋零。于是 $T^{**}X^{**}\subset c_0$（在双对偶中的规范像），Gantmacher 判据给 $T$ 弱紧。按 DP 性质，$\|Tx_n\|_\infty\to0$，从而 $|\varphi_n(x_n)|\le\|Tx_n\|_\infty\to0$。定理证毕。

这个构造也解释为何第二个条件不能简单替换成弱星零：弱星条件只确保 $Tx$ 值在 $c_0$，却不足以保证 $T^{**}$ 在 $c_0$ 中取值。

## 109.4 C(K) 的 Dunford–Pettis 性质

令 $K$ 为任意非空紧 Hausdorff 空间。由 Riesz 表示定理，$C(K)^*$ 等距同构于有限正则实符号 Borel 测度的空间 $M(K)$，范数为全变差。设 $f_n\rightharpoonup0$ 于 $C(K)$、$\mu_n\rightharpoonup0$ 于 $M(K)$。欲证 $\int f_n\,d\mu_n\to0$。

首先构造有限正则支配测度

$$
\lambda=\sum_{n=1}^\infty\frac{2^{-n}}{1+\|\mu_n\|}\,|\mu_n|.
$$

总质量至多一，且每个 $\mu_n\ll\lambda$。可数和仍正则：先对有限部分和用正则逼近，再以总变差很小的尾部控制误差。由 Radon–Nikodym 定理，写 $\mu_n=g_n\lambda$、$g_n\in L^1(\lambda)$。映射 $J:g\mapsto g\lambda$ 等距嵌入 $L^1(\lambda)\to M(K)$，因为符号测度的总变差为 $\int |g|d\lambda$；这些测度正则性可由对 $g$ 的积分截断结合 $\lambda$ 的正则性得到。

对 $L^1(\lambda)$ 的任一连续线性泛函，可按 $J$ 的逆像先视为定义在闭线性像上的泛函，再以 Hahn–Banach 延拓至 $M(K)$。因 $\mu_n$ 在 $M(K)$ 中弱零，得 $g_n\rightharpoonup0$ 于 $L^1(\lambda)$。由有限测度上的 Dunford–Pettis 紧性定理（外部输入：弱相对紧的 $L^1$ 集合一致可积），弱收敛序列的一致可积性成立，故

$$
\lim_{R\to\infty}\sup_n\int_{\{|g_n|>R\}}|g_n|d\lambda=0.
$$

另一方面，$f_n$ 弱零给逐点 $f_n(x)\to0$（点评价是连续泛函），并由一致有界性原理有 $M=\sup_n\|f_n\|_\infty<\infty$。支配收敛给 $\int|f_n|d\lambda\to0$。于是

$$
\left|\int f_n\,d\mu_n\right|
\le R\int|f_n|d\lambda+M\int_{\{|g_n|>R\}}|g_n|d\lambda.
$$

先选 $R$ 大使第二项统一足够小，再令 $n\to\infty$，第一项趋零，得到配对趋零。定理 109.1 说明 $C(K)$ 具有 DP 性质。由第102章表示，任一带序单位的实 AM 空间也具有该性质。

## 109.5 习题

<div data-mb-exercise="ch109-ex01">

区分紧算子、弱紧算子与完全连续算子的定义。证明紧算子一定完全连续，并说明为什么这不自动推出所有弱紧算子完全连续。

</div>

<div data-mb-exercise="ch109-ex02">

假设双弱配对条件成立，用弱紧伴随及弱收敛子列证明任意弱紧算子完全连续。

</div>

<div data-mb-exercise="ch109-ex03">

构造 $T:X\to c_0$ 以证明定理 109.1 的反方向，尤其明确 $T^{**}$ 的各坐标及其为何趋零。

</div>

<div data-mb-exercise="ch109-ex04">

对弱零测度列构造共同支配测度 $\lambda$，证明 Radon–Nikodym 密度在 $L^1(\lambda)$ 中也是弱零的。

</div>

<div data-mb-exercise="ch109-ex05">

以 109.4 的积分截断证明 $C(K)$ 的 DP 性质。取紧空间 $K=[0,1]$，构造连续函数的范数一弱零序列，说明 DP 性质不意味着 Schur 性质。

</div>

[本章习题解答](SOLUTIONS.md#第一百零九章)
