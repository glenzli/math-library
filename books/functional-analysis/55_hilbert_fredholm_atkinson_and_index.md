# 第五十五章　去掉有限维缺陷，算子还能怎样取逆

第十四章研究过由恒等算子减去紧算子构成的算子，它可能没有普通逆，但核与余核都受到有限维控制。现在我们把这种现象抽象成一般的 Fredholm 算子概念。对于无限维算子，无法仅靠有限矩阵的行列式判断方程是否可解，但可以寻找一个近似逆，使正反两个复合算子与恒等算子的差都是紧算子。这个条件与 Fredholm 性恰好等价，并且把无限维方程失去的自由度变成一个稳定的整数。本章在 Hilbert 空间上证明这一等价性、指数的局部不变性和复合公式，并借单边位移展示为什么核的维数与余核的维数不必相等。

## 55.1 有限的核、余核与闭值域

设 $H_1,H_2$ 为 Hilbert 空间，$T:H_1\to H_2$ 为有界线性算子。称 $T$ 为 Fredholm 算子，如果同时满足：

- $\ker T$ 有限维；
- $\operatorname{ran}T$ 是闭子空间；
- $\operatorname{ran}T$ 的余维有限，即 $H_2/\operatorname{ran}T$ 有限维。

由于值域闭，余核可等距识别为 $\operatorname{ran}T^\perp=\ker T^*$，所以定义指数
$$
 \operatorname{ind}T=\dim\ker T-\dim\ker T^* .
$$
此处闭值域必须单独要求。比如在 $\ell^2$ 上定义对角算子 $Te_n=e_n/n$（$n\ge1$），它是单射，像包含所有有限支撑序列因而稠密，但不满射——序列 $(1/n)_{n\ge1}\in\ell^2$ 的唯一可能原像为 $(1,1,\ldots)$，并不在 $\ell^2$。它的核与伴随核均为零，却不属于 Fredholm 算子。

**命题 55.1（闭值域的范数判据）。** 有界算子 $T$ 的值域闭，当且仅当存在 $c>0$ 使
$$
 \|Tx\|\ge c\|x\|\quad(x\in(\ker T)^\perp).
$$

**证明。** 若值域闭，限制 $T_0=T|_{(\ker T)^\perp}$ 是从闭子空间到另一闭子空间的有界双射。由有界逆定理，其逆有界，因此得到所需下界。反过来，若存在这样的下界，而 $Tx_j$ 收敛，则将各 $x_j$ 投影到 $(\ker T)^\perp$ 得 $y_j$，有 $Ty_j=Tx_j$。下界保证 $y_j$ 为 Cauchy 列；该正交补是完备空间，因此 $y_j$ 收敛到某个 $y$。算子的连续性给 $Tx_j\to Ty$，所以其值域包含全部极限点。

## 55.2 Atkinson 定理：模去紧算子之后的逆

称有界算子 $S:H_2\to H_1$ 为 $T$ 的模紧近似逆（parametrix），如果
$$
 ST-I_{H_1}\in\mathcal K(H_1),\qquad
 TS-I_{H_2}\in\mathcal K(H_2).
$$
其中 $\mathcal K$ 表示紧算子集合。要求两个复合都具有紧误差，不能只检查其中一个方向。

**定理 55.2（Atkinson 判别）。** 有界算子 $T:H_1\to H_2$ Fredholm，当且仅当存在上述模紧近似逆。若 $T$ Fredholm，还可选使两个误差都是有限秩投影的负值的近似逆。

**证明。** 先假设 $T$ Fredholm。以核和闭值域的正交分解写
$$
 H_1=(\ker T)^\perp\oplus\ker T,\qquad
 H_2=\operatorname{ran}T\oplus\ker T^*.
$$
在 $\operatorname{ran}T$ 上定义 $S$ 为 $T_0$ 的逆，在 $\ker T^*$ 上定义为零，由命题 55.1 知 $S$ 有界。直接计算
$$
 ST=I_{H_1}-P_{\ker T},\qquad
 TS=I_{H_2}-P_{\ker T^*}.
$$
两个投影的像都是有限维，故误差有限秩，特别是紧的。

反过来，设 $ST=I_{H_1}+K_1$、$TS=I_{H_2}+K_2$，其中 $K_1,K_2$ 紧。对 $x\in\ker T$ 有 $x=-K_1x$，所以核上单位球的任意序列有收敛子列；无限维 Hilbert 空间的正交单位向量列不具有这个性质，故核有限维。

为证值域闭，若命题 55.1 的下界不存在，则可在 $(\ker T)^\perp$ 中选单位向量 $x_j$，使 $Tx_j\to0$。紧性使 $K_1x_j$ 有收敛子列；由 $x_j=STx_j-K_1x_j$ 可知对应的 $x_j$ 也收敛到单位向量 $x$。该向量属于闭的正交补且满足 $Tx=0$，这不可能，故所需下界成立。最后对 $TS=I_{H_2}+K_2$ 取伴随，得到 $S^*T^*=I_{H_2}+K_2^*$。紧算子的伴随仍然紧（见第四十五章），重复核的有限维论证给 $\ker T^*$ 有限维。结合已证明的闭值域，从而 $T$ Fredholm。

当 $H_1=H_2=H$ 时，可以构造有界算子代数模去闭双侧理想 $\mathcal K(H)$ 的商代数
$$
 \mathcal Q(H)=\mathcal B(H)/\mathcal K(H)
$$
（称为 Calkin 代数）。定理 55.2 正好说明 $T$ Fredholm 当且仅当其商类 $[T]$ 在该代数中可逆：可逆要求左右复合的商类都为单位元，提升回原代数就得到两个紧误差。这不是说原来的 $T$ 可逆，而是说它的有限维缺陷可以在商代数中被忽略。

## 55.3 小扰动不会改变指数

**定理 55.3（Fredholm 性与指数的局部稳定）。** Fredholm 算子集合在算子范数拓扑中为开集，指数在这个开集上局部常数；特别地，若 $K:H_1\to H_2$ 紧且 $T$ Fredholm，则 $T+K$ Fredholm 且 $\operatorname{ind}(T+K)=\operatorname{ind}T$。

**证明。** 固定 Fredholm 算子 $T$，按照其核和余核将定义域、陪域分成闭的正交直和，算子表示为
$$
 T=\begin{pmatrix}A&0\\0&0\end{pmatrix},\qquad
 A:(\ker T)^\perp\longrightarrow\operatorname{ran}T
$$
为有界可逆算子。对于充分小的有界扰动 $E$，其左上块 $A'=A+E_{11}$ 仍可逆（Neumann 级数），故
$$
 T+E=\begin{pmatrix}A'&E_{12}\\E_{21}&E_{22}\end{pmatrix}.
$$
借助左右可逆的分块三角算子，可以把它化为
$$
 \begin{pmatrix}A'&0\\0&D\end{pmatrix},
 \qquad D=E_{22}-E_{21}(A')^{-1}E_{12}.
$$
具体地，左侧乘下三角算子，其左下块为 $-E_{21}(A')^{-1}$；随后右侧乘上三角算子，其右上块为 $-(A')^{-1}E_{12}$，两者各自对角块均为单位阵。这样既保留核维数、值域闭性，也保留余核维数。右下块 $D$ 从固定的有限维 $\ker T$ 映向固定有限维 $\ker T^*$，所以分块对角算子为 Fredholm，且
$$
 \dim\ker D-\dim\operatorname{coker}D
 =(\dim\ker T-\operatorname{rank}D)
   -(\dim\ker T^*-\operatorname{rank}D)
 =\operatorname{ind}T .
$$
这就证明开性与局部常数性。若其中可逆块的定义域、值域都为零空间，则该块无条件保持可逆，而证明中剩余有限维论证仍适用。

对紧扰动 $K$，若 $S$ 为原算子的模紧近似逆，则 $S(T+tK)-I$、$(T+tK)S-I$ 都是紧算子，适用于 $t\in[0,1]$。定理 55.2 给整条连续路径上的算子均为 Fredholm。由于指数局部常数且区间连通，沿路径保持不变，因此 $t=1$ 与 $t=0$ 的指数相同。

由于恒等算子指数为零，对任意紧 $K$ 有 $\operatorname{ind}(I+K)=0$，于是恢复第十四章中恒等算子加紧扰动的核与余核维数相同的经典情形。一般 Fredholm 算子则无需具有零指数。

## 55.4 指数如何沿复合相加

设 $T:H_1\to H_2$ 与 $U:H_2\to H_3$ 均 Fredholm，则 $TU$ 未必有定义，正确的复合为 $UT:H_1\to H_3$。

**定理 55.4（指数复合公式）。** $UT$ Fredholm，且
$$
 \operatorname{ind}(UT)=\operatorname{ind}U+\operatorname{ind}T .
$$

**证明。** 取 $T,U$ 的模紧近似逆 $S_T,S_U$。复合算子 $S_TS_U$ 分别在 $UT$ 左右复合，展开后与恒等算子的差均为紧算子（利用紧算子理想性质）。所以由定理 55.2 知 $UT$ Fredholm。为计算指数，使用以下各有限维空间的正合序列：
$$
 0\to\ker T\to\ker(UT)\overset T\longrightarrow\ker U
 \longrightarrow\operatorname{coker}T
 \overset U\longrightarrow\operatorname{coker}(UT)
 \longrightarrow\operatorname{coker}U\to0.
$$
其中从 $\ker U$ 到 $\operatorname{coker}T$ 的映射取向量模去 $\operatorname{ran}T$ 的余类；从 $\operatorname{coker}T$ 到 $\operatorname{coker}(UT)$ 把 $[y]$ 送到 $[Uy]$；最后一个映射将 $H_3/\operatorname{ran}(UT)$ 的余类进一步模去 $\operatorname{ran}U$。这些映射皆良定义。序列各点的正合性可逐项检查：$\ker(UT)$ 中被 $T$ 映为零者就是 $\ker T$；$\ker U$ 中能来自 $\ker(UT)$ 的元素恰为 $\ker U\cap\operatorname{ran}T$；若 $[y]$ 被 $U$ 映为零余类，则 $Uy=UTx$ 对某个 $x$，从而 $y-Tx\in\ker U$ 给相同的余类；最后一个商映射的核恰由 $\operatorname{ran}U$ 产生，所以就是前一个映射的像，且最后商映射满射。

有限维正合序列的维数交错和为零（逐个使用秩–零化度公式），故
$$
 \dim\ker(UT)-\dim\operatorname{coker}(UT)
   =\dim\ker T-\dim\operatorname{coker}T
    +\dim\ker U-\dim\operatorname{coker}U,
$$
即为所求。

例如在 $\ell^2(\mathbb N_0)$ 上，单边移位 $Ve_j=e_{j+1}$ 是单射、值域闭且余核一维，故指数为 $-1$；$V^*$ 为满射、核一维，指数为 $1$。$V^*V=I$ 而 $VV^*=I-P_{\mathbb C e_0}$，两者均为指数零的 Fredholm 算子。这揭示了无限维指数不为零的缺陷结构：一侧缺少若干方向，另一侧有不同数目的自由度。

进一步阅读：Richard Melrose 的 [Fredholm operators 讲义](https://math.mit.edu/~rbm/18-102-S18/Chapter3.pdf) 第 24 节，以及 Dyatlov 与 Zworski 的 [Mathematical Theory of Scattering Resonances](https://math.mit.edu/~dyatlov/res/res_final.pdf) 附录 C 的算子理论部分。本章只使用抽象 Hilbert 算子与闭值域、紧理想和有限维 Schur 补证明稳定性。

## 习题

<div data-mb-exercise="ch55-ex01">

**55.1　稠密值域仍可能不闭。** 在 $\ell^2$ 上取 $Te_n=e_n/n$。证明 $\ker T=\ker T^*=0$，值域不闭；用命题 55.1 直接给出另外一种非 Fredholm 性的证明。

</div>

<div data-mb-exercise="ch55-ex02">

**55.2　单边移位的幂及其近似逆。** 求单边移位 $V$ 的 $p$ 次幂（$p\ge1$）的 Fredholm 指数、模紧近似逆以及两个复合误差，分别用核、余核和指数复合公式验证。

</div>

<div data-mb-exercise="ch55-ex03">

**55.3　一个非零秩扰动不能改变指数。** 在 $\ell^2(\mathbb N_0)$ 上定义 $Te_0=0$、$Te_j=e_{j+1}$（$j\ge1$）。计算其核和余核，并与单边移位 $V$ 比较，验证指数相同。

</div>

<div data-mb-exercise="ch55-ex04">

**55.4　只检查一侧近似逆有什么问题？** 令 $Je_n=e_{2n}$（$n\ge0$），定义在 $\ell^2(\mathbb N_0)$ 上。证明 $J^*J=I$，但 $JJ^*-I$ 不紧，且 $J$ 不是 Fredholm 算子。

</div>

<div data-mb-exercise="ch55-ex05">

**55.5　核维数与余核维数可以同时改变。** 在 $H=\mathbb C\oplus\ell^2$ 上令 $T_0=0\oplus I$，对实数 $\epsilon$ 定义 $T_\epsilon=\epsilon I_{\mathbb C}\oplus I$。计算 $\epsilon=0$ 与 $\epsilon\ne0$ 时的核、余核和 Fredholm 指数；说明这个例子与定理 55.3 的关系。

</div>

[本章习题解答](SOLUTIONS.md#第五十五章)
