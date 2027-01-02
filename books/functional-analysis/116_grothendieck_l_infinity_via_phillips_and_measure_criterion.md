# 第一百一十六章 ℓ∞ 的 Grothendieck 性质与正则测度弱紧判据

第114章利用 Phillips 引理证明了 $\ell^\infty$ 的标准坐标向量所成集合为有限制集合，第115章给出了 Grothendieck 性质的算子刻画：到 $c_0$ 的一切有界线性算子均弱紧。本章结合 Phillips 引理与正则测度的 Dieudonné–Grothendieck 弱紧判据，证明 $\ell^\infty$ 具有 Grothendieck 性质。证明的关键在于 Stone–Čech 紧化中的开闭集结构与不交开集上的一致变差估计。

## 116.1 Dieudonné–Grothendieck 弱紧判据

令 $K$ 是紧 Hausdorff 空间，$M(K)$ 是有限正则有符号或复 Borel 测度空间，范数为总变差。由 Riesz 表示定理，$M(K)$ 与 $C(K)^*$ 等距同构。本章采用经典 Dieudonné–Grothendieck 弱紧判据，其中充分性作为外部定理引用：

总变差范数有界的测度族 $\mathcal H\subset M(K)$ 相对弱紧，当且仅当对每列两两不交的开集 $U_j\subset K$，

$$
\sup_{\mu\in\mathcal H}|\mu|(U_j)\longrightarrow0.
$$

这里使用总变差而非仅仅 $\mu(U_j)$，符号或复相位的抵消不能保证总变差趋零。下面证明必要性。若一致趋零条件不成立，存在 $\eta>0$；抽取并重新编号开集的子列后，可选取 $\mu_j\in\mathcal H$ 使 $|\mu_j|(U_j)\ge\eta$（将原正下界适当缩小即可）。对每个 $j$ 选 Borel 集 $B_j\subset U_j$ 使 $|\mu_j(B_j)|\ge\eta/8$：实情形由 Hahn 分解可得；复情形写 $d\mu_j=h_j\,d|\mu_j|$，其中 $|h_j|=1$ 几乎处处。取四个互不交的半开扇区划分单位圆，每组宽度 $\pi/2$，对应 Borel 集构成 $U_j$ 的分割（忽略一个零变差集）。至少一组的变差不小于 $\eta/4$，乘以单位复数使对应扇区的中心相位为零后，积分实部至少为该变差的 $1/\sqrt2$ 倍，故 $\eta/8$ 的下界成立。由于 $B_j\subset U_j$，这些集合两两不交。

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

这些集合构成拓扑基，因为两个基元素的交对应原集合的交，补集对应补集。主超滤子组成的自然数集稠密：每个非空基元素所对应的集合非空，包含一个主超滤子。每个开闭集是有限个基元素的并（由紧性），故仍对应某个 $A$。对任意 $\mathcal U\in\overline A$ 以及任意含 $\mathcal U$ 的基邻域 $\overline B$，有 $A\cap B\in\mathcal U$，从而 $A\cap B\ne\varnothing$，该邻域与 $A$ 的主超滤子相交。由此及 $\overline A$ 闭可知该记号确为 $A$ 在 $\beta\mathbb N$ 中的闭包。每个有界序列视为 $\mathbb N$ 上的有界连续函数，唯一等范数延拓至 $\beta\mathbb N$；于是

$$
\ell^\infty=C(\beta\mathbb N)
$$

给出等距同构。可先对有限值有界序列由开闭集指标函数构造延拓，再由一致逼近得到一般有界实或复序列的延拓；由稠密性可得延拓唯一且保持范数。

若 $K$ 为具有开闭集基的紧 Hausdorff 空间，$\mu\in M(K)$，$B\subset U$ 为 Borel 集且 $U$ 开，则任给 $\delta>0$，存在开闭集 $C\subset U$ 使 $|\mu|(B\triangle C)<\delta$。证明。由有限正则测度 $|\mu|$ 的内外正则性，选紧集 $L\subset B$ 及开集 $O\supset B$，使 $|\mu|(B\setminus L)+|\mu|(O\setminus B)<\delta$，将 $O$ 替换为 $O\cap U$ 后仍满足估计。若 $L=\varnothing$，取 $C=\varnothing$ 即可；否则由开闭集基，为 $L$ 中每点选取含于 $O$ 的开闭邻域，取有限子覆盖的并 $C$，满足 $L\subset C\subset O\subset U$。由 $B\triangle C\subset (B\setminus L)\cup(O\setminus B)$ 得证。

## 116.3 ℓ∞ 的 Grothendieck 性质

设 $\varphi_n$ 是 $(\ell^\infty)^*$ 的弱星零列。由 Riesz 表示定理，将其表示为 $\mu_n\in M(\beta\mathbb N)$。由一致有界原理，这些测度的变差范数一致有界。我们证明这族测度对任何两两不交开集 $U_j$ 满足总变差一致趋于零的条件。

反设一致趋零条件不成立。则可取某 $\eta>0$ 及无限多的开集指标 $j$，使 $\sup_n|\mu_n|(U_j)>2\eta$。对任意固定 $N$，由于开集两两不交且各测度有限，有 $\max_{1\le n\le N}|\mu_n|(U_j)\to0$。故可递归选取严格递增的开集指标及严格递增测度指标 $n_j$，重新编号开集后满足 $|\mu_{n_j}|(U_j)\ge\eta$。由116.1节的相位分组，选 Borel 集 $B_j\subset U_j$ 使 $|\mu_{n_j}(B_j)|\ge\eta/8$，再由116.2节取开闭集 $C_j\subset U_j$，满足 $|\mu_{n_j}|(B_j\triangle C_j)<\eta/16$。因 $|\mu_{n_j}(B_j)-\mu_{n_j}(C_j)|\le|\mu_{n_j}|(B_j\triangle C_j)$，得 $|\mu_{n_j}(C_j)|\ge\eta/16$。这些开闭集两两不交，故对应两两不交的自然数子集 $A_j$。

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

由于 $\ell^\infty$ 含有闭的非反身子空间 $c_0$，而反身 Banach 空间的闭子空间反身，所以 $\ell^\infty$ 不反身。这说明第115章“可分 Grothendieck 空间必反身”中的可分性条件不能去掉。另由前章任意到可分空间的有界算子均弱紧，特别所有 $\ell^\infty\to c_0$ 的有界算子弱紧，因此不存在一个限制于 $c_0$ 是恒等的有界线性算子。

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

利用 Grothendieck 性质和可分商结论证明不存在有界线性满射 $\ell^\infty\to c_0$，也不存在有界线性满射到无限维 $\ell^1$；与第114章的无投影结论比较。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十六章)
