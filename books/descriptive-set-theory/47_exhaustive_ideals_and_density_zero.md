# 第四十七章　总量有界，为什么尾巴还不一定消失

上一章用一个费用上界识别集合，也可以另问：任意砍掉一段有限开头后，剩下的费用终究能不能小到任意精度？对权重的级数，两种问法常常一致；对分块取最大占比，却会得到完全不同的答案。本章把“每个集合尾巴都能删到很轻”用来拼一条可数上界，再用密度零理想说明，尾部条件虽然由简单的闭测试构成，也不必是闭集的可数并。

## 47.1 尾费用趋零与总费用有限

固定下半连续次测度 $\phi$，定义尾费用为
$$
\|A\|_\phi=\lim_{m\to\infty}\phi(A\setminus[0,m)),\qquad
\operatorname{Exh}(\phi)=\{A\subseteq\mathbb N:\|A\|_\phi=0\}.
$$
固定 $A$ 后，尾部随着截点 $m$ 增大而缩小，因此这个极限总在 $[0,\infty]$ 中存在。单调与次可加给出 $\operatorname{Exh}(\phi)$ 是理想，有限集总在其中。若 $A$ 尾费用趋零，取够大的 $m$ 使该尾费用有限，再加上有限前缀，便得 $\operatorname{Exh}(\phi)\subseteq\operatorname{Fin}(\phi)$。把趋零写成闭阈值，可以得到
$$
\operatorname{Exh}(\phi)=
\bigcap_{k\ge1}\ \bigcup_{m\ge0}
 \{A\subseteq\mathbb N:\phi(A\setminus[0,m))\le1/k\}.
$$
删除固定前缀是连续映射，所以每对固定 $k,m$ 的阈值集闭。整式是 $F_{\sigma\delta}$。

若 $\phi(A)=\sum_{n\in A}w_n$（$0\le w_n<\infty$），那么只要总和有限，尾和便趋零，所以两理想相等。但令 $\phi(\varnothing)=0$、$\phi(A)=1$ 对一切非空 $A$ 成立时，$\operatorname{Fin}(\phi)$ 是整个幂集，$\operatorname{Exh}(\phi)$ 却只有有限集：一个无限集合的任何尾部仍非空。

## 47.2 可数个坏尾巴能合成一个受控的好尾巴

若理想 $\mathcal I$ 中任意序列 $(A_j)_{j\ge1}$ 都有某个 $B\in\mathcal I$ 使 $A_j\setminus B$ 对每个 $j$ 有限，称其为 $P$-理想。这个上界只承诺几乎包含每个成员；直接取全部并未必仍在理想里。

**命题 47.1。** 每个 $\operatorname{Exh}(\phi)$ 都满足上述 $P$-性质。

**证明。** 给定序列 $(A_j)_{j\ge1}$，逐个选截点 $m_j$，使 $B_j=A_j\setminus[0,m_j)$ 的费用不超过 $2^{-j}$，令 $B=\bigcup_{j\ge1}B_j$。那么 $A_j\setminus B$ 至多在 $[0,m_j)$ 里。为证明 $B$ 自己可耗尽，先说明次测度在此可对可数并用上界：每个固定的有限前缀中，并集的点可以从有限多个成员见证；有限次可加后，就至多为所有成员费用之和，再取前缀上确界。

现固定 $\varepsilon>0$，先选整数 $J$ 使 $\sum_{j>J}2^{-j}<\varepsilon/2$。只剩下 $j\le J$ 这组固定的早期成员；它们各自在 $\operatorname{Exh}(\phi)$ 中，所以可取同一个截点 $m$，使它们所有在 $[0,m)$ 后的尾费用之和小于 $\varepsilon/2$。后期成员即使不作这次截断，费用仍然合计小于 $\varepsilon/2$。于是 $\phi(B\setminus[0,m))<\varepsilon$，得所求。$\square$

[S. Solecki 的解析 $P$-理想表示定理](https://doi.org/10.1016/S0168-0072(98)00051-7) 给出完整的反向刻画。这里证明的是构造出的尾部理想具备 $P$-性质，不把反向定理当成本章的推论。

## 47.3 分块密度与普通前缀密度

取 $I_k=[2^k-1,2^{k+1}-1)$（$k\ge0$），它们分割 $\mathbb N$，每块有 $2^k$ 个整数。令
$$
\phi(A)=\sup_{k\ge0}d_k(A),\qquad d_k(A)=\frac{|A\cap I_k|}{2^k}.
$$
每个固定块只读有限坐标，因此上述上确界定义一个下半连续次测度。它恒不超过 $1$；而在截点 $m=2^K-1$，尾费用恰为 $\sup_{k\ge K}d_k(A)$，所以 $\|A\|_\phi=\limsup_{k\to\infty}d_k(A)$。故尾部理想 $\mathcal Z$ 恰由各块占比趋零的集合组成。

它也恰由普通前缀密度 $|A\cap[0,N)|/N$ 趋零的集合组成。若前缀密度趋零，则第 $k$ 块的点不多于截至 $2^{k+1}-1$ 的总点数，而这个截点与块长之比小于 $2$，故 $d_k(A)\to0$。反过来给定 $\delta>0$，从某一块起 $d_k(A)\le\delta$；对 $N\in I_L$（$L\ge1$），此前早期固定若干块的点数除以 $N$ 趋零，其余已遇到的点数至多为 $\delta(2^{L+1}-1)$，且 $N\ge 2^L-1$，故这部分的比值至多 $3\delta$。任取 $\delta$ 便得普通密度趋零。

## 47.4 密度零理想不是闭集的可数并

**定理 47.2。** $\mathcal Z$ 在 Cantor 拓扑中是 $F_{\sigma\delta}$，不是 $F_\sigma$。

**证明。** 上界已经给出。给 $\mathcal Z$ 另配度量
$$
\rho(A,B)=\sup_{k\ge0}\frac{|(A\triangle B)\cap I_k|}{2^k}.
$$
不同集合在某一固定块不同，故距离为正；三角不等式来自 $A\triangle C\subseteq(A\triangle B)\cup(B\triangle C)$。此度量拓扑比 Cantor 拓扑细，因为若在第 $k$ 块改变一位，距离至少是 $2^{-k}$。

它在 $\mathcal Z$ 完备。对一列 $\rho$-Cauchy 集合，每个固定块的交集最终相同，据此定义逐块极限 $A$。给 $\varepsilon>0$，选取一个统一的 Cauchy 截点；对该截点以后任一序列项，逐块取极限都得到与 $A$ 在该块的差占比至多 $\varepsilon$，故取上确界后距离也至多 $\varepsilon$。由于所选序列项本身块占比趋零，可知 $A$ 的块占比的上极限不超过 $\varepsilon$；任取 $\varepsilon$，得 $A\in\mathcal Z$。

若 $F$ 在 Cantor 空间中闭且 $F\subseteq\mathcal Z$，则 $F$ 在 $\rho$ 下闭且无内点。为证后者，固定 $A\in\mathcal Z$ 和 $\varepsilon>0$。取 $0<\delta<\min(\varepsilon,1/4)$，对所有充分大的 $k$，从 $I_k\setminus A$ 选 $\lfloor\delta2^k\rfloor$ 个点，记为 $J_k$。这可行，因为 $d_k(A)\to0$。令 $A_n$ 只把前 $n$ 块中所选的点加入 $A$；各 $A_n$ 只改有限多个点，仍在 $\mathcal Z$ 且 $\rho(A_n,A)\le\delta$。然而其 Cantor 极限把所有所选点都加入 $A$，在每个足够大的块有至少 $\lfloor\delta2^k\rfloor$ 个点，因此不在 $\mathcal Z$。若 $\rho$ 球整个包含在 $F$ 中，各 $A_n$ 都在 $F$，其 Cantor 极限也在 $F$，矛盾。若 $\mathcal Z$ 是可数个这样的闭集之并，就把非空完备度量空间写成可数个无处稠密集之并，违背 Baire 纲定理。$\square$

## 47.5 练习

<div data-mb-exercise="ch47-ex01">

**47.1** 设 $\phi$ 是下半连续次测度，$(A_j)_{j\ge1}$ 任意。仅用有限前缀证明 $\phi(\bigcup_j A_j)\le\sum_j\phi(A_j)$，指出为何不需要假定两两不交。

</div>

<div data-mb-exercise="ch47-ex02">

**47.2** 分别取 $\phi(A)=\min(1,|A|)$ 与 $\psi(A)=\sum_{n\in A}2^{-n-1}$。比较两者各自的有限费用类和尾部类。两者都为有界次测度，哪一种会在尾部留下正费用？

</div>

<div data-mb-exercise="ch47-ex03">

**47.3** 若有限非负权重 $w_n\to0$ 且总和发散，证明其求和理想是真 $P$-理想，并且每个无限集合都包含一个无限的理想成员。选择子列时写出所需的不等式。

</div>

<div data-mb-exercise="ch47-ex04">

**47.4** 沿 47.3 的分块，令 $A$ 在第 $k$ 块恰取 $\lfloor 2^{k/2}\rfloor$ 个点，令 $B$ 填满编号为偶数的块而不取奇数块。求两者的尾费用，比较它们是否属于 $\operatorname{Fin}(\phi)$ 与 $\operatorname{Exh}(\phi)$。

</div>

<div data-mb-exercise="ch47-ex05">

**47.5** 在 $\mathcal Z$ 上分别使用 Cantor 拓扑和 $\rho$ 拓扑。用序列证明 $\rho$ 拓扑严格更细，并证明有限集在 $\rho$ 下依旧稠密。解释为何这两条不矛盾。

</div>
