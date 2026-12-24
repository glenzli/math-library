# 第一百一十六章 ℓ∞ 的 Grothendieck 性质与不交开集弱紧判据

在前两章，我们通过 Phillips 引理得到了 $\ell^\infty$ 中标准坐标向量构成的有限制集，并证明了 Grothendieck 性质等价于所有到 $c_0$ 的有界算子均弱紧。本章进一步展示 Phillips 引理如何排除对偶序列在两两不交区域上的变差集中。结合正则测度的经典 Dieudonné–Grothendieck 弱紧判据，这就足够证明 $\ell^\infty$ 的 Grothendieck 性质。这一例子的重要性不只在于得到一个非反身空间：它将序列收敛的反常现象与紧空间上的开闭集结构连接了起来。

## 116.1 正则测度的弱紧判据

令 $K$ 是紧 Hausdorff 空间，$M(K)$ 是有限正则有符号或复 Borel 测度空间，范数为总变差。由 Riesz 表示定理，$M(K)$ 与 $C(K)^*$ 等距同构。以下使用经典 Dieudonné–Grothendieck 弱紧判据（作为本章引用的外部定理，其充分性不在此重证）：

一个在总变差范数下有界的族 $\mathcal H\subset M(K)$ 相对弱紧，当且仅当对每列两两不交的开集 $U_j\subset K$，

$$
\sup_{\mu\in\mathcal H}|\mu|(U_j)\longrightarrow0.
$$

这里使用总变差而非仅仅 $\mu(U_j)$，正负或复相位的抵消不能当作质量消失。必要性也可从前章算子理论直接理解。若条件失败，则可取 $\mu_j\in\mathcal H$、两两不交开集 $U_j$，使 $|\mu_j|(U_j)\ge\eta>0$。对每个 $j$ 选择 Borel 集 $B_j\subset U_j$ 满足 $|\mu_j(B_j)|\ge\eta/8$：实数情形可用正负分解；复数情形可将 Radon–Nikodym 相位按四个宽 $\pi/2$ 的扇区分组，至少一个扇区对应的变差不小于 $\eta/4$，转动其中心相位后积分实部至少是该变差的 $1/\sqrt2$ 倍，因此常数 $1/8$ 合法。这样 $\{B_j\}$ 也不交。

考虑有界算子

$$
T:M(K)\to\ell^1,\qquad T\mu=(\mu(B_j))_{j\ge1}.
$$

因为 $\sum_j|\mu(B_j)|\le\|\mu\|$，确实有界。若 $\mathcal H$ 相对弱紧，则 $T\mathcal H$ 相对弱紧；由 Eberlein–Šmulian 与 $\ell^1$ Schur 性，它相对范数紧。范数相对紧的 $\ell^1$ 集合其高位坐标一致趋零（从有限范数网直接得到），与所选 $\mu_j$ 的读数矛盾。这证明了上述判据的必要方向，并突出了充分方向所提供的额外内容。

## 116.2 Stone–Čech 紧化和开闭集

对离散的自然数集 $\mathbb N$，其 Stone–Čech 紧化 $\beta\mathbb N$ 可用超滤子模型描述。每个 $A\subset\mathbb N$ 对应开闭集

$$
\overline A=\{\mathcal U:A\in\mathcal U\},
$$

这些集合由超滤子的有限交、补集规则构成拓扑基，含有主超滤子的自然数集稠密。反过来，每个开闭集都是有限个此类基元素的并，因而仍对应某个 $A$。这里 $\overline A$ 也是 $A$ 在 $\beta\mathbb N$ 中的闭包。每个有界序列作为 $\mathbb N$ 上的有界连续函数，唯一延拓至 $\beta\mathbb N$ 上的连续函数，范数不变。这是 Stone–Čech 的延拓性质，于是

$$
\ell^\infty=C(\beta\mathbb N)
$$

是等距同构。可先对有限值有界序列由开闭集指标函数构造延拓，再借一致逼近得到一般有界实或复序列的延拓；稠密性给唯一性和范数不变。

还需一条近似性质。若 $K$ 是具有开闭集拓扑基的紧 Hausdorff 空间，$\mu\in M(K)$，$B\subset U$ 为 Borel 集且 $U$ 开，则对任意 $\delta>0$ 存在开闭集 $C\subset U$ 使 $|\mu|(B\triangle C)<\delta$。证明：由正则性选紧集 $L\subset B$ 及开集 $O\supset B$，使 $|\mu|(B\setminus L)+|\mu|(O\setminus B)<\delta$，并可将 $O$ 与 $U$ 相交。利用开闭集基给 $L$ 的每个点选择含于 $O$ 的开闭邻域，有限子覆盖的并 $C$ 满足 $L\subset C\subset O$。于是 $B\triangle C$ 被两个误差集合的并覆盖，结论成立。

## 116.3 从 Phillips 引理到 Grothendieck 定理

设 $\varphi_n$ 是 $(\ell^\infty)^*$ 的弱星零列。经 Riesz 表示，将它们看成 $\mu_n\in M(\beta\mathbb N)$。由一致有界原理，这些测度的变差范数一致有界。我们证明这族测度对任何两两不交开集 $U_j$ 一致满足变差消失。

若不然，可取递增的下标 $n_j$（这里可重选开集并取子列，使编号仍为 $j$），满足 $|\mu_{n_j}|(U_j)\ge\eta>0$。之所以能让测度下标严格递增，是因为每个固定有限测度在不交开集上的变差序列趋零，有限个测度同样一致趋零。由 116.1 的相位分组，选择 $B_j\subset U_j$ 使 $|\mu_{n_j}(B_j)|\ge\eta/8$，再用 116.2 近似，得到开闭集 $C_j\subset U_j$ 满足 $|\mu_{n_j}(C_j)|\ge\eta/16$。这些开闭集两两不交，故对应两两不交的自然数子集 $A_j$。

定义有界线性算子 $V:\ell^\infty\to\ell^\infty$：

$$
(Va)(i)=\begin{cases}a_j,&i\in A_j,\\0,&i\notin\bigcup_j A_j.\end{cases}
$$

范数不超过一，并且 $Ve_j=\mathbf1_{A_j}$。令 $\theta_j=V^*\varphi_{n_j}$。对于固定 $a\in\ell^\infty$，$\theta_j(a)=\varphi_{n_j}(Va)\to0$，所以 $\theta_j$ 弱星零。上一章之前证明的 Phillips 引理（第114章）给

$$
\sum_{k\ge1}|\theta_j(e_k)|\to0.
$$

但是 $|\theta_j(e_j)|=|\varphi_{n_j}(\mathbf1_{A_j})|=|\mu_{n_j}(C_j)|\ge\eta/16$，矛盾。这证明了所有不交开集上的一致消失条件。由 Dieudonné–Grothendieck 判据的充分方向，$\{\mu_n\}$ 相对弱紧，即 $\{\varphi_n\}$ 相对弱紧。

最后，弱收敛子列的极限必须也是弱星极限零。若原序列非弱零，某一双对偶泛函会在一子列上保持绝对值正下界；相对弱紧性和 Eberlein–Šmulian 再给一个弱收敛子列，极限只能为零，矛盾。所以原序列弱零。$\ell^\infty$ 确为 Grothendieck 空间。该证明使用的额外经典深结果正是 116.1 的测度弱紧判据，并非单凭 Phillips 引理的形式就自动推出所有 Banach 空间中的弱紧性。

由于 $\ell^\infty$ 含有闭的非反身子空间 $c_0$，而反身 Banach 空间的闭子空间反身，所以 $\ell^\infty$ 不反身。这证明了上一章可分性条件不能去掉。另由前章任意到可分空间的有界算子均弱紧，特别所有 $\ell^\infty\to c_0$ 的有界算子弱紧，因此不存在一个限制于 $c_0$ 是恒等的有界线性算子。

## 116.4 习题

<div data-mb-exercise="ch116-ex01">

设 $\mathcal H\subset M(K)$ 相对弱紧。利用相位分组与到 $\ell^1$ 的算子证明：对任意两两不交的 Borel 集 $A_n$，$\sup_{\mu\in\mathcal H}|\mu|(A_n)\to0$。

</div>

<div data-mb-exercise="ch116-ex02">

严格证明开闭集基空间中 $B\subset U$ 的开闭近似结论，并说明在 $K=[0,1]$ 上不能要求相同的开闭近似。

</div>

<div data-mb-exercise="ch116-ex03">

设 $A_j\subset\mathbb N$ 两两不交且非空，构造本章算子 $V$；证明其为等距嵌入，且存在范数一的左逆 $W:\ell^\infty\to\ell^\infty$。

</div>

<div data-mb-exercise="ch116-ex04">

证明若 $(\varphi_n)$ 在 $(\ell^\infty)^*$ 中弱星零，则对任意两两不交自然数子集 $A_j$，有 $\sum_j|\varphi_n(\mathbf1_{A_j})|\to0$。这一结论只适用 Phillips 引理即可，不必调用测度弱紧判据。

</div>

<div data-mb-exercise="ch116-ex05">

利用 Grothendieck 性质和可分商结论证明不存在有界满射 $\ell^\infty\to c_0$，也不存在有界满射到无限维 $\ell^1$；与第114章的无投影结论比较。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十六章)
