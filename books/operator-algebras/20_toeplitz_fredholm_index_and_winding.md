# 第二十章　从 Toeplitz 符号的绕数计算 Fredholm 指数

圆周上的函数 $z$ 从不为零，压缩后的位移 $S$ 却不是满射。它恰好缺第一个坐标，因而指数为负一。问题是，这种一格的缺失能否由任意连续符号直接看出。本章先证明近似逆何时足以得到有限维核和余核，再把非零符号沿连续路径变成一次整数幂。最后利用正负 Fourier 频率不能重叠，说明在不加紧项时，符号甚至分别决定两种缺失的维数。

## 20.1　模紧算子可逆是什么意思

对 Hilbert 空间上的有界算子 $A$，称它是 **Fredholm 算子**，若 $\operatorname{ran}A$ 闭且 $\ker A$ 与 $\ker A^*$ 都有限维；余核可经正交投影识别为 $\ker A^*=(\operatorname{ran}A)^\perp$。采用符号约定
$$
\operatorname{ind}A=\dim\ker A-\dim\ker A^*.
$$

**命题 20.1（Atkinson 判据）。** $A$ 为 Fredholm，当且仅当有有界 $B$ 使 $BA-I$ 与 $AB-I$ 均紧。

**证明。** 若有这样的 $B$，$BA-I$ 在 $\ker A$ 上等于负恒等；紧算子不可能在无限维子空间有这种限制，因为正交单位序列没有范数收敛子列。对 $A^*$、$B^*$ 用同一论证，也得 $\ker A^*$ 有限维。若 $A$ 在 $(\ker A)^\perp$ 上没有一致的范数下界，可取这空间中的单位向量 $u_j$ 使 $Au_j\to0$。式 $u_j=BAu_j-(BA-I)u_j$ 给出一条范数收敛子列，其极限必是 $(\ker A)^\perp$ 中的单位核向量，矛盾。因此 $\|Au\|\ge c\|u\|$ 对 $u\perp\ker A$ 成立，某个 $c>0$。若一列像向量收敛，把原像换成正交于核的代表，这个下界令代表组成 Cauchy 列，故像闭。

反过来，Fredholm 条件下，$A$ 从 $(\ker A)^\perp$ 到 $\operatorname{ran}A$ 是两个 Banach 空间之间的有界双射，其逆由有界逆定理有界。用这个逆定义 $B$ 在 $\operatorname{ran}A$ 上的值，在其正交补上令 $B$ 为零。两个乘积和恒等之差分别是核和余核上的负投影，都是有限秩。$\square$

**指数对小范数扰动不变。** 把定义域写成 $M\oplus N$、值域写成 $R\oplus C$，其中 $N=\ker A$，$M=N^\perp$，$R=\operatorname{ran}A$，$C=R^\perp$。在这个顺序下，$A$ 的左上块 $A_0:M\to R$ 可逆，其余块为零。对充分靠近 $A$ 的算子 $A'$，其左上块 $B_0$ 仍可逆（用 Neumann 级数）。若另外三块记作 $E,F,G$，则
$$
\begin{pmatrix}I&0\\-F B_0^{-1}& I\end{pmatrix}
\begin{pmatrix}B_0&E\\ F&G\end{pmatrix}
\begin{pmatrix}I&-B_0^{-1}E\\ 0&I\end{pmatrix}
=
\begin{pmatrix}B_0&0\\ 0&G-FB_0^{-1}E\end{pmatrix}.
$$
两侧乘入的三角矩阵均有显式逆；它们不改变核与余核维数。右下块是从有限维 $N$ 到有限维 $C$ 的映射，由秩–零化度公式，其指数总是 $\dim N-\dim C$，与其秩无关。因此任何经过全是 Fredholm 算子的范数连续路径，指数保持常数。尤其若 $K$ 紧，$A+sK$（$0\le s\le1$）仍用同一个模紧逆，故 $\operatorname{ind}(A+K)=\operatorname{ind}A$。这不意味着核与余核两个维数各自不变，如 $I$ 和 $I-P_0$ 的指数相等，后者却同时多一个核维数与一个余核维数。

## 20.2　势必丢失几个坐标，由绕数决定

设 $\varphi\in C(\mathbb T)$ 处处不为零。沿 $z=e^{it}$（$0\le t\le2\pi$）取连续的辐角提升 $\vartheta(t)$，即 $\varphi(e^{it})/|\varphi(e^{it})|=e^{i\vartheta(t)}$。可把参数区间细分成若干小段，使归一化后的值在每段落入一个开半圆，在相邻端点把角度加上适当的 $2\pi$ 整数倍而接起来。任何两个提升之差是连续的 $2\pi$ 整数倍，必为常数。因此
$$
w=\operatorname{wind}(\varphi)=\frac{\vartheta(2\pi)-\vartheta(0)}{2\pi}
$$
是与选取无关的整数。它对因子相乘可加（提升相加），并在非零函数的连续变形中局部不变：若 $\|\varphi'-\varphi\|_\infty<\min_{\mathbb T}|\varphi|$，则比值 $\varphi'/\varphi$ 落在右半平面，有一个首尾相等的连续辐角，故绕数为零。用
$$
\ell(e^{it})=\log|\varphi(e^{it})|+i\big(\vartheta(t)-wt\big)
$$
得到圆周上的连续函数（端点值相等），并有 $\varphi(z)=z^w e^{\ell(z)}$。令指数里的 $\ell$ 线性变成零即给出从 $\varphi$ 到 $z^w$ 的处处不为零的同伦。

**定理 20.2（圆周上的 Toeplitz 指数）。** 设 $A=T_\varphi+K\in\mathcal T$，其中 $\varphi$ 连续，$K$ 紧。$A$ 是 Fredholm 当且仅当 $\varphi$ 在 $\mathbb T$ 上不为零；此时
$$
\operatorname{ind}A=-\operatorname{wind}(\varphi).
\tag{20.1}
$$

**证明。** 若 $\varphi$ 不为零，$T_{1/\varphi}$ 由 (19.2) 给出模紧逆，故 $T_\varphi$ 与 $A$ 均为 Fredholm，指数相同。反过来，若 $\varphi(\zeta)=0$，用 (19.3) 的弱零单位向量，第十九章的范数读数和紧性给出 $\|Ak_{\rho,\zeta}\|\to0$。倘若 $BA-I$ 紧，则
$$
\|k_{\rho,\zeta}\|\le\|B\|\,\|Ak_{\rho,\zeta}\|
+\|(BA-I)k_{\rho,\zeta}\|\longrightarrow0 ,
$$
与其单位范数矛盾。

当 $\varphi$ 无零点时，沿上面从 $\varphi$ 到 $z^w$ 的同伦压缩，得到一条范数连续的 Fredholm 路。若 $w\ge0$，$S^w$ 的核为零，余核由最前面 $w$ 个基向量张成。若 $w<0$，$T_{z^w}=(S^*)^{-w}$ 满射，核由最前面 $-w$ 个基向量张成。两种符号约定下的指数都等于 $-w$。$\square$

特别地，若 $\varphi(z)=z^{-m}\prod_{j=1}^q(z-\lambda_j)$ 且没有根在单位圆上，$\operatorname{wind}(\varphi)$ 等于单位圆内的根数（计重数）减 $m$。因为 $|\lambda_j|<1$ 的因子可沿 $z-s\lambda_j$ 变成 $z$，而 $|\lambda_j|>1$ 的因子沿 $sz-\lambda_j$ 变成非零常数；每条路径都不穿过零。经典结果及其作为几何指数的例子，可读 [MIT 泛函分析讲义 §4.2 的 Toeplitz 定理](https://ocw.mit.edu/courses/18-102-introduction-to-functional-analysis-spring-2021/3d4cc88026d44a01f936cd6a0aa995cb_MIT18_102s20_lec_FA.pdf#page=120)。

## 20.3　纯 Toeplitz 算子不能同时有两端缺陷

**命题 20.3（Coburn 引理在无零符号下的情形）。** 若 $\varphi$ 连续且处处不为零，则 $\ker T_\varphi$、$\ker T_\varphi^*$ 中至少一个为零。在上述指数约定下，
$$
\dim\ker T_\varphi=\max\{0,-w\},\qquad
\dim\ker T_\varphi^*=\max\{0,w\}.
\tag{20.2}
$$

**证明。** 若 $T_\varphi u=0$ 且 $T_{\bar\varphi}v=0$，其中 $u,v\in H^2$，那么 $\varphi u$ 与 $\bar\varphi v$ 的 Fourier 频率都严格为负。故
$$
(\varphi u)\bar v=u\,\overline{\bar\varphi v}
$$
左侧只有严格负频率，右侧只有严格正频率。这里乘积在 $L^1$：分别用有限 Fourier 和在 $L^2$ 逼近各因子，由 Cauchy–Schwarz 得乘积的 $L^1$ 逼近，逐个 Fourier 系数取极限即可保持相应频率限制。左右相等意味着所有 Fourier 系数都为零，由 Fourier 系数的唯一性（或三角多项式的连续函数一致稠密性与有限测度的唯一性）知乘积为零。除以无零点的 $\varphi$，得到 $u\bar v=0$ 几乎处处，因此 $uv=0$ 几乎处处。若 $u,v$ 都非零，设它们第一个非零系数分别在 $j_0,k_0$，则 $uv$ 在 $j_0+k_0$ 的系数恰为这两个系数之积，非零。用上述 $L^2$ 到 $L^1$ 的逼近同样可以严格计算这个系数。矛盾，故至少一个核为零，代入 (20.1) 即得 (20.2)。$\square$

当 $w=0$ 时，纯 Toeplitz 算子可逆；有紧项时则可能同时出现核和余核。反过来，$w\ne0$ 时，任何同符号的紧扰动都不可能变成可逆算子。比如 (19.6) 没有保幺星同态的截面，否则圆周函数 $z$ 的像必须是酉算子，但一切符号为 $z$ 的元素指数都为负一。

不要用有限方阵的指数推断这个结论。例如把 $S$ 截到 $e_0,\ldots,e_N$ 上，截断位移的核与余核各一维，指数为零。若把有限截断在尾部延拓为恒等以回到同一个 Hilbert 空间，在 $e_N$ 上与 $S$ 的差仍为一个单位向量，因此这种逼近不在范数中收敛。前面证明的是范数小扰动下的稳定性，并不适用于该截断。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 令 $\varphi(z)=z^{-2}(z-\tfrac12)(z-2)$。求绕数、指数、核与余核的维数，再从矩阵递推给出一条非零核向量。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 对 $\psi(z)=z+\tfrac12z^{-1}$，求指数并显式写出 $\ker T_\psi^*$ 的一个基向量，说明为何 $\ker T_\psi=0$。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 证明 $T_{|1-z|^2}$ 单射、像稠密但不闭。要求直接构造一列单位向量，使算子作用后的范数趋零。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 任意紧算子 $K$ 是否可能使 $S+K$ 可逆？进一步说明为什么不能有一个单个保幺代数同态 $C(\mathbb T)\to\mathcal T$ 在所有符号上选出提升（不要求保持星运算）。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 设 $\varphi(e^{it})=\exp(\cos t+i\cos t)$。说明它的 Toeplitz 压缩为什么可逆，而把函数乘上 $z^2$ 后会发生什么。分别求两种算子的核维数与值域余维。

</div>
