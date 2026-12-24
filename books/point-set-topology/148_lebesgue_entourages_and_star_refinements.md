# 第一百四十八章　Lebesgue 邻近关系与开覆盖的星细化

度量紧空间的 Lebesgue 数是这样一个尺度：任意足够小的球都落在原开覆盖的某个成员内。这个尺度使我们无需逐点重算覆盖条件，也能系统地控制小变动和构造细化。但一般紧 Hausdorff 空间可能不可度量；上一章的唯一相容一致结构使这种统一尺度仍然可以存在。本章证明任意开覆盖都有一个相应的 Lebesgue 邻近关系，并将它用于构造比普通细化更强的星细化。

## 148.1 每个点共用一个邻近标准

令 $X$ 为非空紧 Hausdorff 空间，取第147章的相容一致结构。对任意开覆盖 $\mathcal W$，称邻近关系 $E$ 是这份覆盖的 Lebesgue 邻近关系，如果
$$
\forall x\in X\ \exists W\in\mathcal W:\quad E[x]\subseteq W.
\tag{148.1}
$$
这里覆盖成员可以随 $x$ 改变，但 $E$ 对所有点须是同一个关系。

**定理148.1。** 紧 Hausdorff 空间的每个开覆盖都有对称且在积空间中开着的 Lebesgue 邻近关系。

**证明。** 由紧性，从 $\mathcal W$ 取有限子覆盖 $W_1,\ldots,W_m$。对它应用引理147.1，得到闭集覆盖 $F_i\subseteq W_i$ 和连续函数 $f_i:X\to[0,1]$，在 $F_i$ 上等于1，在 $X\setminus W_i$ 上等于0。令
$$
E=\bigcap_{i=1}^m\{(x,y):|f_i(x)-f_i(y)|<1/2\}.
$$
其为对称开邻近关系。固定任意 $x$，由于 $F_i$ 覆盖空间，选 $i$ 使 $x\in F_i$。对任意 $y\in E[x]$，有 $f_i(y)>1/2$；又 $f_i$ 在 $X\setminus W_i$ 上恒零，故 $y\in W_i$，于是 $E[x]\subseteq W_i$。这就证明了 (148.1)。$\square$

若 $X$ 还带相容度量 $d$，由于该度量给出的结构与第147章唯一一致结构相同，存在 $\varepsilon>0$ 使 $\{(x,y):d(x,y)<\varepsilon\}\subseteq E$。因此每个 $d$-开球 $B_d(x,\varepsilon)$ 均包含在原覆盖的某个成员中，这恢复了紧度量空间的 Lebesgue 数结论（以球半径为尺度的版本）。

## 148.2 覆盖的星细化

对点 $x$ 的星在第145章已经定义。对任意子集 $A\subseteq X$ 和开覆盖 $\mathcal V$，进一步定义
$$
\operatorname{St}(A,\mathcal V)=
\bigcup_{\substack{V\in\mathcal V\\V\cap A\ne\varnothing}} V.
$$
当 $A=\{x\}$ 时即为点的星。若对每个 $V\in\mathcal V$ 都存在 $W\in\mathcal W$ 使
$$
\operatorname{St}(V,\mathcal V)\subseteq W,
\tag{148.2}
$$
则称 $\mathcal V$ 是 $\mathcal W$ 的星细化。这比普通细化强：不仅每个单独覆盖成员位于某个原成员内，连所有与它直接相交的覆盖成员的并都必须落在同一原成员内。

**定理148.2。** 紧 Hausdorff 空间的任意开覆盖都有有限开星细化。

**证明。** 由定理148.1 先取得一个 Lebesgue 邻近关系 $E$。用一致结构的平方缩小公理，先取对称邻近关系 $D$ 使 $D^2\subseteq E$，再取对称邻近关系 $H$ 使 $H^2\subseteq D$。因含对角线，$H\subseteq H^2\subseteq D$，故 $H^3\subseteq D^2\subseteq E$。由定理147.3，$H$ 含对角线的积开邻域；与其逆关系取交，可选对称的积开邻近关系 $V\subseteq H$。于是 $V^3\subseteq E$，且每个截面 $V[x]$ 是含 $x$ 的开集。

取开覆盖 $\mathcal V_0=\{V[x]:x\in X\}$。固定其中成员 $V[a]$；若 $V[b]$ 与它相交，则可选 $c\in V[a]\cap V[b]$。对任意 $z\in V[b]$，关系 $(a,c),(c,b),(b,z)$ 均属于 $V$，第二个关系用到对称性，故 $(a,z)\in V^3\subseteq E$。因此每个与 $V[a]$ 相交的覆盖成员都包含于 $E[a]$，从而
$$
\operatorname{St}(V[a],\mathcal V_0)\subseteq E[a].
$$
再由 (148.1)，有某个 $W\in\mathcal W$ 包含 $E[a]$，故 $\mathcal V_0$ 为星细化。

最后由紧性，选 $\mathcal V_0$ 的有限子覆盖 $\mathcal V$。对每个保留的成员 $V_0\in\mathcal V$，其关于 $\mathcal V$ 的星只会比关于 $\mathcal V_0$ 的星小。因此 (148.2) 仍成立，且 $\mathcal V$ 有限。$\square$

这解释了为何在星细化中需要控制三步邻近关系：从一个覆盖成员的中心，先走到共同点，再走到另一个中心，最后走到另一个成员中的目标点。这三次控制将原覆盖的局部条件推广到覆盖成员之间的相交关系。

## 148.3 逐层星细化与统一点分离

**命题148.3。** 给紧 Hausdorff 空间上一列开覆盖 $(\mathcal W_n)_{n\ge1}$，存在有限开覆盖列 $(\mathcal V_n)_{n\ge1}$，使 $\mathcal V_n$ 细化 $\mathcal W_n$，且 $\mathcal V_{n+1}$ 星细化 $\mathcal V_n$。

**证明。** 先取 $\mathcal V_1$ 为 $\mathcal W_1$ 的有限开星细化。已构造 $\mathcal V_n$ 时，令 $\mathcal A$ 为全体非空交集 $V\cap W$（$V\in\mathcal V_n,\ W\in\mathcal W_{n+1}$）组成的开覆盖。由定理148.2，选它的有限开星细化 $\mathcal V_{n+1}$。星细化当然是普通细化，因为每个非空成员包含在关于该覆盖的自身星中。因此 $\mathcal V_{n+1}$ 细化 $\mathcal W_{n+1}$。而对 $\mathcal V_{n+1}$ 的任一成员，整个星包含于 $\mathcal A$ 的某成员，于是包含于 $\mathcal V_n$ 中某成员，满足星细化条件。递归完成。$\square$

特别地，如果 $X$ 可度量且 $\mathcal W_n$ 为半径 $1/n$ 的球覆盖，可选出逐层星细化的一列有限覆盖。它们不但给每个点的发展序列，还额外控制相邻覆盖成员的重叠区域：若某成员包含点 $x$，其整片星在更早一层仍落入单个成员。这不是由任意一列网格自动得到的，必须检查跨格子相交时的范围。

## 148.4 邻近关系与覆盖的一致转换

对任意开覆盖 $\mathcal W$，令
$$
G_{\mathcal W}=\bigcup_{W\in\mathcal W}W\times W.
$$
它是开对称邻近关系。对任意开邻近关系 $E$，则有有限开覆盖 $\mathcal W$ 使 $G_{\mathcal W}\subseteq E$，如第147章开头的构造：每个点先取小开邻域的平方包含于 $E$，再取有限子覆盖。

因此有限开覆盖的邻近关系 $G_{\mathcal W}$ 形成一致结构的基。而对任意开覆盖，定理148.1 使 $E[x]$ 落入某个具体成员，不仅仅是落入关于 $\mathcal W$ 的点星。这一区别十分重要：一个关系即使包含于 $G_{\mathcal W}$，也只保证与固定点邻近的每个点分别和它共享某个覆盖成员；若要整片邻域位于同一个成员，应使用 (148.1) 的更强结论。

## 习题

<div data-mb-exercise="ch148-ex01">

**148.1** 在通常紧区间 $X=[0,1]$ 上取开覆盖 $[0,2/3)$ 与 $(1/3,1]$（相对开集），证明 $E=\{(x,y):|x-y|<1/6\}$ 是 Lebesgue 邻近关系。

</div>

<div data-mb-exercise="ch148-ex02">

**148.2** 在上一题的覆盖下，取所有相对开球 $B(x,1/24)$ 为 $\mathcal V$，证明它为星细化，并给整个成员星与球中心的距离上界。

</div>

<div data-mb-exercise="ch148-ex03">

**148.3** 设 $\mathcal V$ 星细化 $\mathcal W$，$\mathcal A$ 普通细化 $\mathcal V$，三者都是由非空开集组成的覆盖。证明 $\mathcal A$ 也星细化 $\mathcal W$。

</div>

<div data-mb-exercise="ch148-ex04">

**148.4** 在三点离散空间 $X=\{1,2,3\}$ 上取覆盖 $\mathcal W=\{\{1,2\},\{2,3\},\{1,3\}\}$，计算 $G_{\mathcal W}$，说明它自身为何不是该覆盖的 Lebesgue 邻近关系。

</div>

<div data-mb-exercise="ch148-ex05">

**148.5** 对紧度量空间 $(X,d)$，设每个 $B(x,\varepsilon)$ 均落在给定覆盖的某成员内。证明任意非空且直径严格小于 $\varepsilon$ 的集合也落在某成员内，并给星细化球半径的一个充分条件。

</div>
