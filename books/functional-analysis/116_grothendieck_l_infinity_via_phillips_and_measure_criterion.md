# 第一百一十六章 ℓ∞ 的 Grothendieck 性质与不交开集弱紧判据

第114章利用 Phillips 引理证明了 $\ell^\infty$ 的标准坐标向量所成集合为有限制集合，第115章给出了 Grothendieck 性质的算子刻画：到 $c_0$ 的一切有界线性算子均弱紧。本章结合 Phillips 引理与正则测度的 Dieudonné–Grothendieck 弱紧判据，证明 $\ell^\infty$ 具有 Grothendieck 性质。证明的关键在于 Stone–Čech 紧化中的开闭集结构与不交开集上的一致变差估计。

## 116.1 正则测度的弱紧判据

令 $K$ 是紧 Hausdorff 空间，$M(K)$ 是有限正则有符号或复 Borel 测度空间，范数为总变差。由 Riesz 表示定理，$M(K)$ 与 $C(K)^*$ 等距同构。本章采用经典 Dieudonné–Grothendieck 弱紧判据，其中充分性作为外部定理引用：

总变差范数有界的测度族 $\mathcal H\subset M(K)$ 相对弱紧，当且仅当对每列两两不交的开集 $U_j\subset K$，

$$
\sup_{\mu\in\mathcal H}|\mu|(U_j)\longrightarrow0.
$$

这里使用总变差而非仅仅 $\mu(U_j)$，符号或复相位之间的抵消不能保证总变差趋于零。下面利用算子理论证明必要性。若条件失败，则可取 $\mu_j\in\mathcal H$、两两不交开集 $U_j$，使 $|\mu_j|(U_j)\ge\eta>0$。对每个 $j$ 选择 Borel 集 $B_j\subset U_j$ 满足 $|\mu_j(B_j)|\ge\eta/8$：实数情形可用正负分解；复数情形可将 Radon–Nikodym 相位划分为四个宽 $\pi/2$ 的扇区，必有一组对应的变差不小于 $\eta/4$，乘以适当单位复数后，积分的实部至少为该变差的 $1/\sqrt2$ 倍，故所取常数 $1/8$ 满足要求。因而 $\{B_j\}$ 也不交。

考虑有界算子

$$
T:M(K)\to\ell^1,\qquad T\mu=(\mu(B_j))_{j\ge1}.
$$

因为 $\sum_j|\mu(B_j)|\le\|\mu\|$，该算子有界。若 $\mathcal H$ 相对弱紧，则 $T\mathcal H$ 相对弱紧；由 Eberlein–Šmulian 定理和 $\ell^1$ Schur 性，它相对范数紧。范数相对紧的 $\ell^1$ 集合其坐标随指标增大而一致趋零（可由有限范数网得到），这与所选 $\mu_j$ 的估计矛盾。这证明了上述判据的必要方向。

## 116.2 Stone–Čech 紧化和开闭集

对离散的自然数集 $\mathbb N$，其 Stone–Čech 紧化 $\beta\mathbb N$ 具有超滤子表示。每个 $A\subset\mathbb N$ 对应开闭集

$$
\overline A=\{\mathcal U:A\in\mathcal U\},
$$

这些集合依据超滤子对有限交及补集的性质构成拓扑基，自然数对应的主超滤子集合稠密。反之，每个开闭集都是有限个此类基元素的并，因而仍对应某个 $A$。这里 $\overline A$ 也是 $A$ 在 $\beta\mathbb N$ 中的闭包。每个有界序列作为 $\mathbb N$ 上的有界连续函数，唯一延拓至 $\beta\mathbb N$ 上的连续函数，保持范数。这是 Stone–Čech 的延拓性质，于是

$$
\ell^\infty=C(\beta\mathbb N)
$$

给出等距同构。可先对有限值有界序列由开闭集指标函数构造延拓，再由一致逼近得到一般有界实或复序列的延拓；由稠密性可得延拓唯一且保持范数。

下面说明正则测度的开闭集近似性质。若 $K$ 是具有开闭集拓扑基的紧 Hausdorff 空间，$\mu\in M(K)$，$B\subset U$ 为 Borel 集且 $U$ 开，则对任意 $\delta>0$ 存在开闭集 $C\subset U$ 使 $|\mu|(B\triangle C)<\delta$。证明。由正则性选取紧集 $L\subset B$ 及开集 $O\supset B$，使 $|\mu|(B\setminus L)+|\mu|(O\setminus B)<\delta$，并可将 $O$ 与 $U$ 相交。由开闭集基的性质，为 $L$ 中每一点选取含于 $O$ 的开闭邻域，取有限子覆盖并令其并集为 $C$ 满足 $L\subset C\subset O$。于是 $B\triangle C$ 包含于两误差集合之并，结论成立。

## 116.3 从 Phillips 引理到 Grothendieck 定理

设 $\varphi_n$ 是 $(\ell^\infty)^*$ 的弱星零列。由 Riesz 表示定理，将其表示为 $\mu_n\in M(\beta\mathbb N)$。由一致有界原理，这些测度的变差范数一致有界。我们证明这族测度对任何两两不交开集 $U_j$ 满足总变差一致趋于零的条件。

反设结论不成立，可取递增的下标 $n_j$（必要时抽取开集序列的子列并重新编号为 $j$），满足 $|\mu_{n_j}|(U_j)\ge\eta>0$。测度下标可以取为严格递增，因为每个固定的有限测度在不交开集上的变差序列趋零，对有限族测度也一致趋于零。由 116.1 的相位分组，选择 $B_j\subset U_j$ 使 $|\mu_{n_j}(B_j)|\ge\eta/8$，再由116.2节的近似性质，得到开闭集 $C_j\subset U_j$ 满足 $|\mu_{n_j}(C_j)|\ge\eta/16$。这些开闭集两两不交，故对应两两不交的自然数子集 $A_j$。

定义有界线性算子 $V:\ell^\infty\to\ell^\infty$：

$$
(Va)(i)=\begin{cases}a_j,&i\in A_j,\\0,&i\notin\bigcup_j A_j.\end{cases}
$$

范数不超过一，并且 $Ve_j=\mathbf1_{A_j}$。令 $\theta_j=V^*\varphi_{n_j}$。对于固定 $a\in\ell^\infty$，$\theta_j(a)=\varphi_{n_j}(Va)\to0$，所以 $\theta_j$ 弱星零。第114章的 Phillips 引理给出

$$
\sum_{k\ge1}|\theta_j(e_k)|\to0.
$$

但是 $|\theta_j(e_j)|=|\varphi_{n_j}(\mathbf1_{A_j})|=|\mu_{n_j}(C_j)|\ge\eta/16$，矛盾。因此测度族满足任意两两不交开集上的变差一致趋零条件。由 Dieudonné–Grothendieck 判据的充分方向，$\{\mu_n\}$ 相对弱紧，即 $\{\varphi_n\}$ 相对弱紧。

最后，弱收敛子列的极限必为其弱星极限零。若原序列非弱零，存在双对偶泛函及一子列，使该泛函在子列上的绝对值具有正下界；相对弱紧性和 Eberlein–Šmulian 可进一步抽取弱收敛子列，极限只能为零，矛盾。所以原序列弱零。$\ell^\infty$ 为 Grothendieck 空间。其中使用了116.1节测度弱紧判据的充分性。

由于 $\ell^\infty$ 含有闭的非反身子空间 $c_0$，而反身 Banach 空间的闭子空间反身，所以 $\ell^\infty$ 不反身。这证明了上一章可分性条件不能去掉。另由前章任意到可分空间的有界算子均弱紧，特别所有 $\ell^\infty\to c_0$ 的有界算子弱紧，因此不存在一个限制于 $c_0$ 是恒等的有界线性算子。

## 116.4 习题

<div data-mb-exercise="ch116-ex01">

设 $\mathcal H\subset M(K)$ 相对弱紧。利用相位分组与到 $\ell^1$ 的算子证明：对任意两两不交的 Borel 集 $A_n$，$\sup_{\mu\in\mathcal H}|\mu|(A_n)\to0$。

</div>

<div data-mb-exercise="ch116-ex02">

严格证明开闭集基空间中 $B\subset U$ 的开闭近似结论，并说明在 $K=[0,1]$ 上该结论一般不成立。

</div>

<div data-mb-exercise="ch116-ex03">

设 $A_j\subset\mathbb N$ 两两不交且非空，构造本章算子 $V$；证明其为等距嵌入，且存在范数一的左逆 $W:\ell^\infty\to\ell^\infty$。

</div>

<div data-mb-exercise="ch116-ex04">

证明若 $(\varphi_n)$ 在 $(\ell^\infty)^*$ 中弱星零，则对任意两两不交自然数子集 $A_j$，有 $\sum_j|\varphi_n(\mathbf1_{A_j})|\to0$。要求仅使用 Phillips 引理而不使用测度弱紧判据。

</div>

<div data-mb-exercise="ch116-ex05">

利用 Grothendieck 性质和可分商结论证明不存在有界满射 $\ell^\infty\to c_0$，也不存在有界满射到无限维 $\ell^1$；与第114章的无投影结论比较。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十六章)
