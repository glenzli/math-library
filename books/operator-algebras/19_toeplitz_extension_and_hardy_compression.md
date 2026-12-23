# 第十九章　Toeplitz 代数：单边位移怎样留下圆周符号

在双边整数上，向右移动一格后还能向左移回来；截掉负半轴后，向左移动会丢失起点的一个坐标。这一维误差足以让两个位移不交换，却也指出了何时能恢复交换：把所有由边界产生的紧算子看成零。本章先算出压缩乘法的误差，再找一族逐渐贴近圆周的单位向量，证明商中不仅保留了符号的乘法，还保留了完整的最大值范数。

## 19.1　从乘法压缩得到单边位移

在圆周 $\mathbb T$ 上用归一化圆周测度 $dm(e^{it})=dt/(2\pi)$。设 $H^2$ 是 $L^2(\mathbb T)$ 中由 $e_j(z)=z^j$（$j\ge0$）张成的闭子空间，$P$ 是到它的正交投影。若 $\varphi\in L^\infty(\mathbb T)$，则乘法算子 $M_\varphi$ 有界，定义
$$
T_\varphi=P M_\varphi\big|_{H^2}.
$$
压缩与取伴随可交换，给出 $T_\varphi^*=T_{\bar\varphi}$；投影范数为一，故 $\|T_\varphi\|\le\|\varphi\|_\infty$。若定义 $\widehat\varphi(m)=\int_{\mathbb T}\varphi(z)z^{-m}\,dm(z)$，则 $T_\varphi$ 的第 $(i,j)$ 个矩阵元是 $\widehat\varphi(i-j)$，同一斜对角线上的元素相同，这就是 Toeplitz 矩阵在这里的来源。

记 $S=T_z$。由 $Se_j=e_{j+1}$ 得 $S^*e_0=0$、$S^*e_j=e_{j-1}$（$j\ge1$）。令 $P_0$ 为到 $\mathbb C e_0$ 的投影，则
$$
S^*S=1,\qquad SS^*=1-P_0 .
\tag{19.1}
$$
对整数 $m\ge0$，有 $T_{z^m}=S^m$、$T_{z^{-m}}=(S^*)^m$。因此圆周乘法虽交换，压缩后并不交换。

**乘法缺陷。** 对 Laurent 单项式，若作用在足够靠后的基向量，两次位移与按位移之和执行一次完全一样；差只可能作用于有限多个最前的基向量，因而是有限秩。对 Laurent 多项式由双线性得到同样结论。对 $\varphi,\psi\in C(\mathbb T)$，用一致逼近的三角多项式，并用 $\|T_\varphi\|\le\|\varphi\|_\infty$ 把乘积差取算子范数极限，得到
$$
T_\varphi T_\psi-T_{\varphi\psi}\in\mathcal K(H^2).
\tag{19.2}
$$
这里用的是三角多项式的一致稠密性，不是假定每个连续函数的 Fourier 部分和本身一致收敛。

还有一种更强的情形：若 $\psi$ 是解析多项式，则 $M_\psi$ 保持 $H^2$，所以 $T_\varphi T_\psi=T_{\varphi\psi}$，没有误差。若 $\varphi$ 是反解析多项式（只含非正次幂），则 $M_\varphi$ 保持由严格负次幂张成的子空间，也使 $P M_\varphi (1-P)=0$，得同一精确乘法式。这个条件有方向：把两个因子调换，保持哪个子空间也随之改变。

## 19.2　局部测量给出本质范数

本质范数定义为
$$
\|A\|_{\mathrm{ess}}=\inf_{K\in\mathcal K(H^2)}\|A+K\|.
$$
对连续 $\varphi$ 上界 $\|T_\varphi\|_{\mathrm{ess}}\le\|\varphi\|_\infty$ 已经成立。要证明反向，不能只用单个 Fourier 基向量，因为 $\langle T_\varphi e_j,e_j\rangle$ 始终只读出常数项。固定 $\zeta\in\mathbb T$、$0<\rho<1$，改用
$$
k_{\rho,\zeta}(z)=\sqrt{1-\rho^2}\sum_{j\ge0}(\rho\bar\zeta)^j z^j
=\frac{\sqrt{1-\rho^2}}{1-\rho\bar\zeta z}.
\tag{19.3}
$$
几何级数表明其 $L^2$ 范数为一。每个固定的 Fourier 系数在 $\rho\uparrow1$ 时趋零，所以通过有限支撑向量的稠密性，$k_{\rho,\zeta}$ 弱收敛到零。任意紧算子都把这族向量送成范数趋零：若不然，某条序列的像可抽出范数收敛子列，但其弱极限为零，与范数保持离零有界矛盾。

这些向量的平方模是圆周 Poisson 核
$$
|k_{\rho,\zeta}(z)|^2=\frac{1-\rho^2}{|1-\rho\bar\zeta z|^2}.
$$
在 $\zeta$ 的任意固定邻域之外，分母对充分接近一的 $\rho$ 一致有正下界；分子却趋零。总质量为一，因此对在 $\zeta$ 连续的有界函数，先在小邻域内用连续性、再估计邻域外的质量，就得到
$$
\int_{\mathbb T}\varphi |k_{\rho,\zeta}|^2\,dm\longrightarrow\varphi(\zeta).
\tag{19.4}
$$
如果 $\varphi$ 只作为几乎处处等价类给出，此处要求它在 $\zeta$ 附近有在该点连续的代表。由投影的定义，式 (19.4) 左侧正是 $\langle T_\varphi k_{\rho,\zeta},k_{\rho,\zeta}\rangle$（内积取第一变量线性）。再允许加任意紧项，读数极限仍不变，故 $\|T_\varphi+K\|\ge|\varphi(\zeta)|$。对 $\zeta$ 取最大值可得
$$
\|T_\varphi\|_{\mathrm{ess}}
=\|T_\varphi\|=\|\varphi\|_\infty \qquad(\varphi\in C(\mathbb T)).
\tag{19.5}
$$

同一个估计还给出更强的范数读数：$\|T_\varphi k_{\rho,\zeta}\|\le \|M_\varphi k_{\rho,\zeta}\|$，右侧平方趋于 $|\varphi(\zeta)|^2$；结合 (19.4) 的下界，左侧恰趋于 $|\varphi(\zeta)|$。下一章将在符号为零的点用到这个结论。

## 19.3　全部紧算子都来自左端的一维缺口

记 $\mathcal T=C^*(S)\subseteq\mathcal B(H^2)$。由 (19.1)，$P_0\in\mathcal T$。对任意 $i,j\ge0$，
$$
E_{ij}=S^iP_0(S^*)^j
$$
把 $e_j$ 送到 $e_i$、把所有其他基向量送到零。有限矩阵的范数闭包是紧算子：有限秩算子是有限个秩一算子的和，而秩一算子的源、目标向量都可以在范数中截成有限坐标；再用 Hilbert 空间上紧算子能被有限秩逼近。因此 $\mathcal K(H^2)\subset\mathcal T$。由一致逼近，$T_\varphi$ 也属于 $\mathcal T$，只要 $\varphi$ 连续。

反向考虑 $\{T_\varphi+K:\varphi\in C(\mathbb T),\,K\in\mathcal K(H^2)\}$。式 (19.2) 以及紧算子理想性质说明它是含 $S$ 的含幺星代数。若其中一列 $T_{\varphi_j}+K_j$ 在算子范数下是 Cauchy 列，式 (19.5) 说明 $\varphi_j$ 一致 Cauchy，从而 $K_j$ 也在范数下 Cauchy，极限仍然在同一集合。于是该集合已经范数闭，恰等于 $\mathcal T$。

**定理 19.1（Toeplitz 扩张）。** 分解 $A=T_\varphi+K$ 的连续符号 $\varphi$ 由 $A$ 唯一决定，映射 $\sigma(A)=\varphi$ 给出等距商
$$
0\longrightarrow\mathcal K(H^2)\longrightarrow\mathcal T
\xrightarrow{\ \sigma\ } C(\mathbb T)\longrightarrow0 .
\tag{19.6}
$$
这里等距指 $\|A+\mathcal K(H^2)\|=\|\sigma(A)\|_\infty$，不是说带紧项的 $A$ 自身也有这个范数。

**证明。** 唯一性和商范数由 (19.5) 给出；乘法与伴随相容由 (19.2) 和压缩伴随公式给出。任意连续符号都能用 $T_\varphi$ 提升，零符号的元素恰为紧算子。$\square$

例如 $2I+S+S^*+3P_0$ 的符号为 $2+2\cos t$，本质范数为四；其在 $e_0$ 上的内积读数等于五，故实际范数至少五。紧项可以显著抬高某个向量的测量，却不会抬高贴近圆周的极限读数。历史背景见 [Coburn、Douglas、Schaeffer 和 Singer 的原论文 §1](https://www.numdam.org/item/PMIHES_1971__40__69_0.pdf#page=2)：其中把圆周例子作为半空间指数理论的起点。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 写出 $T_{z^3}T_{z^{-5}}-T_{z^{-2}}$ 的有限矩阵与秩。交换前两个因子的次序后，差是否仍非零？

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 设 $A=3I-S-S^*-4P_0$。求 $\|A\|_{\mathrm{ess}}$，证明 $A$ 不是紧算子，并说明只在 $e_0$ 上测量为何得不到本质范数。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 记 $Q_N$ 为到 $\operatorname{span}\{e_0,\ldots,e_N\}$ 的投影。对紧算子 $K$，证明 $Q_NKQ_N\to K$ 在算子范数下成立，从而有限矩阵元 $E_{ij}$ 的线性组合确实逼近每个紧算子。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 令 $\chi$ 为圆周右半圆的指示函数。证明 $T_\chi$ 有界却不属于 $\mathcal T$，使用其在左右开半圆上的贴边读数。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 对解析多项式 $p(z)=1+z$，分别计算 $T_p^*T_p$ 与 $T_pT_p^*$。哪一个等于 $T_{|p|^2}$？求另一项的偏差和两个算子的本质范数。

</div>
