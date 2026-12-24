# 第二十七章　删掉这一层小振荡后，还要等多少轮

不连续点可以很稠密，却不一定难以逐点逼近。区别在于把振荡较小的地方删掉以后，剩下的闭集上还能不能找到相对平静的一小块。第一次删除看的是真实空间的邻域，下一次则只看剩下的点；这两种振荡不能混在一起。本章给出这项反复删除的精确规则，再证明第一 Baire 类恰是每个固定精度都能在可数轮内删空的实函数。连只有零、一两种值，且定义在可数紧集上的函数，也足以出现任意有限轮和真正的极限轮。

## 27.1　在剩余闭集上重新测量

以下令 $X$ 为 Polish 空间。给定实函数 $f$、闭集 $F\subseteq X$ 和精度 $\varepsilon>0$，定义
$$
D_\varepsilon(F)=
\{x\in F:\operatorname{diam}(f(U\cap F))\ge\varepsilon
       \text{ 对每个含 }x\text{ 的开邻域 }U\}.
\tag{27.1}
$$
这里的直径是所有函数值之差的绝对值的上确界，可以为无穷。若某邻域的直径严格小于 $\varepsilon$，邻域内每个 $F$ 中的点都可用同一个证据。因此 $F\setminus D_\varepsilon(F)$ 在 $F$ 中相对开，$D_\varepsilon(F)$ 闭。对闭集 $F\subseteq G$ 则有 $D_\varepsilon(F)\subseteq D_\varepsilon(G)$，因为放回旧点只会增大直径。定义序列
$$
F^\varepsilon_0=X,\qquad
F^\varepsilon_{\alpha+1}=D_\varepsilon(F^\varepsilon_\alpha),\qquad
F^\varepsilon_\lambda=\bigcap_{\alpha<\lambda}F^\varepsilon_\alpha
\quad(\lambda\text{ 为非零极限序数}).
\tag{27.2}
$$
第一个变空的序数记为 $\beta_\varepsilon(f)$；若没有可数轮达到空集，记为 $\omega_1$。第一步并不等同于整个不连续点集：只有取过所有正精度后，第一步所得闭集的并才是全部不连续点。

**引理 27.1（闭集上能找到小振荡）。** 若 $f_n$ 连续且逐点趋于 $f$，则在任意非空闭集 $F$ 的每个非空相对开集 $V$ 中，都有非空相对开子集 $W$ 满足 $\operatorname{diam}(f(W))<\varepsilon$。

**证明。** 在 $F$ 中取递增的闭集列
$$
C_N=\bigcap_{m,n\ge N}\{x\in F:|f_m(x)-f_n(x)|\le \varepsilon/6\}.
$$
逐点 Cauchy 性给 $\bigcup_N C_N=F$。闭集 $F$ 可完备度量化，其开子空间 $V$ 是 Baire 空间；所以必有 $C_N$ 在 $V$ 内含一个非空相对开集 $V'$。在 $C_N$ 内取极限，有 $|f-f_N|\le\varepsilon/6$。从 $V'$ 内一点出发继续缩小相对开邻域，使连续函数 $f_N$ 在其中振幅小于 $\varepsilon/3$。三角不等式给 $f$ 的振幅至多 $2\varepsilon/3$，故取该相对开集即可。$\square$

在 $F=X$ 应用引理可见，$X\setminus D_{1/m}(X)$ 对每个正整数 $m$ 都稠密开。它们的交正是 $f$ 的连续点集，因而是稠密 $G_\delta$。这比只说某个稠密子空间上的限制函数连续更强；[第六章](06_baire_property_and_generic_continuity.md)讨论的是后者。

## 27.2　可数深度的双向判据

**定理 27.2。** 对 Polish 空间 $X$ 上的实函数 $f$，下列条件等价：

1. $f$ 属于第一 Baire 类。
2. 对每个正整数 $m$，有 $\beta_{1/m}(f)<\omega_1$。
3. 对每个非空闭集 $F\subseteq X$，限制 $f|_F$ 至少有一个相对连续点。

**证明。** 引理 27.1 可以在任一闭集上运行，因此其后的稠密 $G_\delta$ 结论在闭集的相对拓扑中也成立，得 $1\Rightarrow3$。

由 3，任一非空闭集上的导数都严格缩小：在相对连续点可选函数值直径小于 $1/m$ 的邻域。在一列递减的闭集上，严格的后继步至多可数多个。事实上，对每个严格差 $F^\varepsilon_\alpha\setminus F^\varepsilon_{\alpha+1}$，在可数拓扑基中取一个开集，要求它碰到前者却与 $F^\varepsilon_{\alpha+1}$ 不交。后续闭集都在 $F^\varepsilon_{\alpha+1}$ 内，这个基开集不可能再被取用。如果每个可数阶段都非空，就会得到不可数个严格后继步，矛盾。这证得 $3\Rightarrow2$。

由 2，固定 $m$ 后，$X$ 是各层
$$
F^{1/m}_\alpha\setminus F^{1/m}_{\alpha+1}
\qquad(\alpha<\beta_{1/m}(f))
$$
的不交并：一个点首次消失不可能发生在极限步，因为那一步只取交。考虑任意开目标集 $O\subseteq\mathbb R$。对每个 $m,\alpha$，以及每个基开集 $B$，若 $f(B\cap F^{1/m}_\alpha)\subseteq O$，则把
$$
B\cap F^{1/m}_\alpha\setminus F^{1/m}_{\alpha+1}
\tag{27.3}
$$
收入一列集合。这些集合都是闭集和开集的交，所以都是 $F_\sigma$，并且选用的集合全在 $f^{-1}(O)$ 内。反过来，若 $f(x)\in O$，选 $1/m$ 小于从 $f(x)$ 出发仍留于 $O$ 的某个开区间半径。找到 $x$ 所在的该精度层；按删除的定义，在这一层的闭集上有邻域直径小于 $1/m$，再选含 $x$ 的基开集 $B$ 包在邻域里。在 $B$ 与该闭集的交上，所有值便都在 $O$。于是 (27.3) 的可数并覆盖 $f^{-1}(O)$ 的每点。由[实值判据](26_baire_one_functions_and_closed_separators.md)，得 $2\Rightarrow1$。$\square$

这里只用一个固定精度下的消失轮次，再遍历一列精度。关于振荡秩和其他秩的系统比较可见 [Kechris 与 Louveau 的原论文](https://authors.library.caltech.edu/records/xtm8s-6zw43)；等价判据不需要该文的秩比较定理。

## 27.3　只有两个值也能叠出多层

从 $K_0=\{0\}$ 和 $g_0(0)=0$ 出发。令 $T_j(t)=2^{-j}+2^{-j-2}t$（$j\ge1$），定义
$$
K_{h+1}=\{0\}\cup\bigcup_{j\ge1} T_j(K_h),\qquad
g_{h+1}(0)=1-g_h(0),\qquad
g_{h+1}(T_j(t))=g_h(t).
\tag{27.4}
$$
每个 $K_h$ 都是 $[0,1]$ 内的可数紧集：每块紧，块的包含区间两两分离且收向零；一列点若不在有限多块中有子列，就有子列趋于零。每块在 $K_{h+1}$ 中又开又闭。二值函数在可数度量空间上的开集原像都是闭单点的可数并，因此 $g_h$ 属于第一 Baire 类。

**命题 27.3。** 对 $0<\varepsilon\le1$，在 $K_h$ 上有 $\beta_\varepsilon(g_h)=h+1$，而第 $h$ 轮留下的恰是 $\{0\}$。

**证明。** 当 $h=0$ 时，零点是全空间，第一轮就被删。假定结论对 $h$ 成立。对下一层，在任一块中测量振荡可以先把邻域缩在该块内；因它开闭，限制到块内与每次取导数可交换。因此在第 $k$ 轮，每个块保留的正是 $K_h$ 第 $k$ 轮剩余的像。对 $k\le h$，每块仍含它的零点像 $T_j(0)$。它们趋于新零点，函数值都与新零点相反。因此只要新零点还在第 $k$ 轮，任意邻域就有二值振荡，令它进入第 $k+1$ 轮。逐轮可见它一直留到第 $h+1$ 轮。此时各块已空，只剩新零点；再一轮才删完。$\square$

例如 $K_2$ 中，第一轮删掉最小的孤立点，第二轮删掉各个块中心，第三轮删掉零。若一直用第一轮时的邻域和点集，第二、三轮所测的振荡就不可能变小。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 对非空度量空间 $X$、闭集 $C\subseteq X$ 和 $f=\mathbf1_C$，求 $0<\varepsilon\le1$ 时的第一、二轮，并按 $C$ 是否开闭给出 $\beta_\varepsilon(f)$。

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 在实线上令 $f$ 在 $(-\infty,0),[0,1),[1,\infty)$ 三段分别取 $0,1,3$。对 $0<\varepsilon\le1$、$1<\varepsilon\le2$、$\varepsilon>2$ 分别求第一、二轮及对应轮次。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 给定闭集 $C\subseteq X$，对 $f|_C$ 从 $C$ 开始做 (27.2)。证明每轮剩余集包含在 $C\cap F^\varepsilon_\alpha$ 内；若 $C$ 也开，则每轮相等。给一个第一轮为严格包含的例子。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 保持 (27.4) 的 $K_2$ 和 $g_2$ 在非零点的值不变，只将 $g_2(0)$ 改为 $1$。此改动是否改变第一轮？求修改后的 $\beta_1$，与原来的三个轮次比较。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5（极限轮）。** 构造 $K=\{0\}\cup\bigcup_{j\ge1}T_j(K_j)$。在第 $j$ 块上用 $g_j$ 或 $1-g_j$，使该块中心总取 $1$；令新零点取 $0$。证明此函数为第一 Baire 类，且 $\beta_1=\omega+1$。

</div>
