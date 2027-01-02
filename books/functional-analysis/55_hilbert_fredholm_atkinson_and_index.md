# 第五十五章　Fredholm 算子、Atkinson 定理与指数

Fredholm 算子将恒等算子加紧扰动所具有的有限维核、余核及闭值域性质推广至一般有界线性算子。Atkinson 定理通过模紧近似逆给出等价判据，本章进一步证明 Fredholm 指数在充分小的范数扰动及任意紧扰动下不变，并在 Fredholm 算子的复合下满足加法公式。单边移位是非零指数的基本例子。

## 55.1 Fredholm 算子的定义与闭值域判据

设 $H_1,H_2$ 为 Hilbert 空间，$T:H_1\to H_2$ 为有界线性算子。称 $T$ 为 Fredholm 算子，如果同时满足：

- $\ker T$ 有限维；
- $\operatorname{ran}T$ 是闭子空间；
- $\operatorname{ran}T$ 的余维有限，即 $H_2/\operatorname{ran}T$ 有限维。

由于值域闭，余核可等距识别为 $\operatorname{ran}T^\perp=\ker T^*$，所以定义指数
$$
 \operatorname{ind}T=\dim\ker T-\dim\ker T^* .
$$
闭值域条件独立于核与伴随核的有限维性。例如在 $\ell^2$ 上定义对角算子 $Te_n=e_n/n$（$n\ge1$），它是单射，值域包含所有有限支撑序列因而稠密，但不满射——序列 $(1/n)_{n\ge1}\in\ell^2$ 的唯一可能原像为 $(1,1,\ldots)$，并不在 $\ell^2$。它的核与伴随核均为零，却不属于 Fredholm 算子。

**命题 55.1（闭值域的范数判据）。** 有界算子 $T$ 的值域闭，当且仅当存在 $c>0$ 使
$$
 \|Tx\|\ge c\|x\|\quad(x\in(\ker T)^\perp).
$$

**证明。** 若 $(\ker T)^\perp=\{0\}$，则 $T=0$，值域为闭子空间且任取 $c>0$ 均满足下界。以下设 $(\ker T)^\perp\ne\{0\}$。若值域闭，则限制算子 $T_0=T|_{(\ker T)^\perp}:(\ker T)^\perp\to\operatorname{ran}T$ 是两个 Banach 空间之间的有界双射。由有界逆定理，取 $c=\|T_0^{-1}\|^{-1}>0$ 即得下界。反之，若该下界成立且 $Tx_j$ 收敛，则记 $y_j=P_{(\ker T)^\perp}x_j$，有 $Ty_j=Tx_j$，故 $\|y_j-y_k\|\le c^{-1}\|Tx_j-Tx_k\|$。由正交补的完备性，$y_j$ 收敛于该正交补内的某个 $y$，因而 $Tx_j\to Ty$，证得值域闭。

## 55.2 Atkinson 定理与模紧近似逆

称有界算子 $S:H_2\to H_1$ 为 $T$ 的模紧近似逆（parametrix），如果
$$
 ST-I_{H_1}\in\mathcal K(H_1),\qquad
 TS-I_{H_2}\in\mathcal K(H_2).
$$
其中 $\mathcal K$ 表示紧算子集合。模紧近似逆要求两个复合与恒等算子之差均紧。

**定理 55.2（Atkinson 判别）。** 有界算子 $T:H_1\to H_2$ Fredholm，当且仅当存在上述模紧近似逆。若 $T$ Fredholm，可进一步选择近似逆，使两个误差分别为有限秩投影的相反算子。

**证明。** 先假设 $T$ Fredholm。由核和闭值域的正交分解得
$$
 H_1=(\ker T)^\perp\oplus\ker T,\qquad
 H_2=\operatorname{ran}T\oplus\ker T^*.
$$
在 $\operatorname{ran}T$ 上定义 $S$ 为 $T_0$ 的逆，在 $\ker T^*$ 上定义为零，由命题 55.1 得 $S$ 有界。直接计算
$$
 ST=I_{H_1}-P_{\ker T},\qquad
 TS=I_{H_2}-P_{\ker T^*}.
$$
两个投影的像都是有限维，故误差有限秩，特别是紧的。

反之，设 $ST=I_{H_1}+K_1$、$TS=I_{H_2}+K_2$，其中 $K_1,K_2$ 紧。对 $x\in\ker T$ 有 $x=-K_1x$，所以核的单位球中任意序列均有范数收敛子列；无限维 Hilbert 空间的正交单位向量列不具有这个性质，故核有限维。

为证值域闭，若命题 55.1 的下界不存在，则可在 $(\ker T)^\perp$ 中选单位向量 $x_j$，使 $Tx_j\to0$。由紧性可知 $K_1x_j$ 有收敛子列；由 $x_j=STx_j-K_1x_j$ 可知对应的 $x_j$ 也收敛到单位向量 $x$。该向量属于闭的正交补且满足 $Tx=0$，矛盾，故所需下界成立。最后对 $TS=I_{H_2}+K_2$ 取伴随，得到 $S^*T^*=I_{H_2}+K_2^*$。紧算子的伴随仍然紧（见第四十五章），对伴随算子重复上述核的有限维性证明，得到 $\ker T^*$ 有限维。结合已证闭值域性质，得 $T$ Fredholm。

当 $H_1=H_2=H$ 为无限维 Hilbert 空间时，可以构造有界算子代数模去闭双侧理想 $\mathcal K(H)$ 的商代数
$$
 \mathcal Q(H)=\mathcal B(H)/\mathcal K(H)
$$
（称为 Calkin 代数）。定理 55.2 正好说明 $T$ Fredholm 当且仅当其商类 $[T]$ 在该代数中可逆：可逆要求左右复合的商类都为单位元，提升回原代数就得到两个紧误差。这不是说原来的 $T$ 可逆，而是说它的有限维缺陷可以在商代数中被忽略。有限维情形中所有算子都 Fredholm，商为零代数；此时不必对零代数单位或可逆性另作约定，直接使用前述 Fredholm 判据即可。

## 55.3 Fredholm 指数的扰动不变性

**定理 55.3（Fredholm 性与指数的局部稳定）。** Fredholm 算子集合在算子范数拓扑中为开集，指数在这个开集上局部常数；特别地，若 $K:H_1\to H_2$ 紧且 $T$ Fredholm，则 $T+K$ Fredholm 且 $\operatorname{ind}(T+K)=\operatorname{ind}T$。

**证明。** 固定 Fredholm 算子 $T$，按核及余核分解定义域、陪域为闭的正交直和，算子表示为
$$
 T=\begin{pmatrix}A&0\\0&0\end{pmatrix},\qquad
 A:(\ker T)^\perp\longrightarrow\operatorname{ran}T
$$
为有界可逆算子。对于充分小的有界扰动 $E$，其左上块 $A'=A+E_{11}$ 仍可逆（Neumann 级数），故
$$
 T+E=\begin{pmatrix}A'&E_{12}\\E_{21}&E_{22}\end{pmatrix}.
$$
通过左右乘以可逆分块三角算子，化为
$$
 \begin{pmatrix}A'&0\\0&D\end{pmatrix},
 \qquad D=E_{22}-E_{21}(A')^{-1}E_{12}.
$$
具体地，左乘下三角算子，其左下块为 $-E_{21}(A')^{-1}$；随后右乘上三角算子，其右上块为 $-(A')^{-1}E_{12}$，两者各自对角块均为单位阵。这些可逆变换保持核维数、余核维数及闭值域性质。右下块 $D$ 由固定的有限维空间 $\ker T$ 映入固定的有限维空间 $\ker T^*$，所以分块对角算子为 Fredholm，且
$$
 \dim\ker D-\dim\operatorname{coker}D
 =(\dim\ker T-\operatorname{rank}D)
   -(\dim\ker T^*-\operatorname{rank}D)
 =\operatorname{ind}T .
$$
由此得到开性与局部常数性。若其中可逆块的定义域、值域都为零空间，则该块在任意扰动下仍可逆，而证明中剩余有限维论证仍适用。

对紧扰动 $K$，若 $S$ 为原算子的模紧近似逆，则 $S(T+tK)-I_{H_1}=(ST-I_{H_1})+tSK$、$(T+tK)S-I_{H_2}=(TS-I_{H_2})+tKS$ 均为紧算子，对任意 $t\in[0,1]$ 成立。由定理 55.2，该连续路径上的各算子均为 Fredholm。由于指数局部常数且区间连通，沿路径保持不变，故 $t=1$ 与 $t=0$ 的指数相同。

由于恒等算子指数为零，对任意紧 $K$ 有 $\operatorname{ind}(I+K)=0$，由此得到第十四章中恒等算子加紧扰动的核维数与余核维数相等的结论。一般 Fredholm 算子则无需具有零指数。

## 55.4 Fredholm 指数的复合公式

设 $T:H_1\to H_2$ 与 $U:H_2\to H_3$ 均 Fredholm，注意 $TU$ 一般无定义；以下研究定义良好的复合 $UT:H_1\to H_3$。

**定理 55.4（指数复合公式）。** $UT$ Fredholm，且
$$
 \operatorname{ind}(UT)=\operatorname{ind}U+\operatorname{ind}T .
$$

**证明。** 取 $T,U$ 的模紧近似逆 $S_T,S_U$。由紧算子的双侧理想性质，$S_TS_U$ 与 $UT$ 左右复合所得的两个算子与恒等算子之差均紧。所以由定理 55.2 知 $UT$ Fredholm。为计算指数，使用以下各有限维空间的正合序列：
$$
 0\to\ker T\to\ker(UT)\overset T\longrightarrow\ker U
 \longrightarrow\operatorname{coker}T
 \overset U\longrightarrow\operatorname{coker}(UT)
 \longrightarrow\operatorname{coker}U\to0.
$$
其中从 $\ker T$ 到 $\ker(UT)$ 取自然包含，从 $\ker U$ 到 $\operatorname{coker}T$ 取向量对 $\operatorname{ran}T$ 的等价类；从 $\operatorname{coker}T$ 到 $\operatorname{coker}(UT)$ 将 $[y]$ 映为 $[Uy]$；最后一个映射由 $H_3/\operatorname{ran}(UT)$ 到 $H_3/\operatorname{ran}U$，取自然商映射。由于 $U(\operatorname{ran}T)=\operatorname{ran}(UT)\subset\operatorname{ran}U$，各映射均良定义。首个包含单射，$\ker(UT)$ 中被 $T$ 映为零者恰为 $\ker T$；随后映射 $T$ 的像为 $\ker U\cap\operatorname{ran}T$，正是等价类映射在 $\ker U$ 上的核；又 $[Uy]=0$ 当且仅当存在 $x$ 使 $Uy=UTx$，即 $y-Tx\in\ker U$，故 $[y]$ 由 $\ker U$ 的元素表示。最后商映射的核恰为 $\operatorname{ran}U/\operatorname{ran}(UT)$，即 $[y]\mapsto[Uy]$ 的像，且最后的映射满射。因此序列正合。

有限维正合序列的维数交错和为零（逐个使用秩–零化度公式），故
$$
 \dim\ker(UT)-\dim\operatorname{coker}(UT)
   =\dim\ker T-\dim\operatorname{coker}T
    +\dim\ker U-\dim\operatorname{coker}U,
$$
即为所求。

例如在 $\ell^2(\mathbb N_0)$ 上，单边移位 $Ve_j=e_{j+1}$ 是单射、值域闭且余核一维，故指数为 $-1$；$V^*$ 为满射、核一维，指数为 $1$。$V^*V=I$ 而 $VV^*=I-P_{\mathbb C e_0}$，两者均为指数零的 Fredholm 算子。此例表明 Fredholm 算子的核维数与余核维数可以不同，而互为伴随的两个移位具有相反的指数。

进一步阅读：Richard Melrose 的 [Fredholm operators 讲义](https://math.mit.edu/~rbm/18-102-S18/Chapter3.pdf) 第 24 节，以及 Dyatlov 与 Zworski 的 [Mathematical Theory of Scattering Resonances](https://math.mit.edu/~dyatlov/res/res_final.pdf) 附录 C 的算子理论部分。本章只使用抽象 Hilbert 算子与闭值域、紧理想和有限维 Schur 补证明稳定性。

## 习题

<div data-mb-exercise="ch55-ex01">

**55.1　非闭稠密值域的实例。** 在 $\ell^2$ 上取 $Te_n=e_n/n$。证明 $\ker T=\ker T^*=0$，值域不闭；用命题 55.1 直接给出非 Fredholm 性的另一证明。

</div>

<div data-mb-exercise="ch55-ex02">

**55.2　单边移位幂的 Fredholm 指数与模紧逆。** 求单边移位 $V$ 的 $p$ 次幂（整数 $p\ge1$）的 Fredholm 指数、模紧近似逆以及两个复合误差，分别用核、余核和指数复合公式验证。

</div>

<div data-mb-exercise="ch55-ex03">

**55.3　有限秩扰动的指数不变性。** 在 $\ell^2(\mathbb N_0)$ 上定义 $Te_0=0$、$Te_j=e_{j+1}$（$j\ge1$）。计算其核和余核，并与单边移位 $V$ 比较，验证指数相同。

</div>

<div data-mb-exercise="ch55-ex04">

**55.4　单侧模紧逆条件的局限。** 令 $Je_n=e_{2n}$（$n\ge0$），定义在 $\ell^2(\mathbb N_0)$ 上。证明 $J^*J=I$，但 $JJ^*-I$ 不紧，且 $J$ 不是 Fredholm 算子。

</div>

<div data-mb-exercise="ch55-ex05">

**55.5　核与余核维数的扰动变化。** 在 $H=\mathbb C\oplus\ell^2$ 上令 $T_0=0\oplus I$，对实数 $\epsilon$ 定义 $T_\epsilon=\epsilon I_{\mathbb C}\oplus I$。计算 $\epsilon=0$ 与 $\epsilon\ne0$ 时的核、余核和 Fredholm 指数；说明所得结论与定理 55.3 的关系。

</div>

[本章习题解答](SOLUTIONS.md#第五十五章)
