# 第五十一章　在正确的拓扑中，稀薄集可以一次全部绕开

通常的 Baire 论证说，可数多个稀薄集可以在某个邻域中避开。这里的邻域还带一个固定茎，单纯把邻域变小不够：它可能强加一个新的初始元素。上一章证明开集可以只缩尾。把这个决定过程做成对角融合，就可以让最后留下的每个无限子集同时绕开一整列稀薄障碍，而仍保留原先的茎。

## 51.1 两个纯缩尾的性质

对 $E\subseteq[\omega]^\omega$，称它**完全 Ramsey**，若每个 $[s,A]$ 都有 $B\subseteq A$ 无限，使 $[s,B]$ 或全含于 $E$ 或与 $E$ 不交。称它 **Ramsey 零**，若每次都能选择后一种。两者的“每次”都固定原茎 $s$；只要求在空茎求一个同色块弱得多。

记 $\tau_E$ 为 Ellentuck 拓扑。稀疏（nowhere dense）指闭包的内部为空，第一纲（meager）指可数多个稀疏集的并；Baire 属性指与某个开集的对称差为第一纲。指明 $\tau_E$ 是必要的：普通乘积拓扑里的稀疏与这里的 Ramsey 零并不等同。

**命题 51.1。** 在 $\tau_E$ 中，Ramsey 零集恰是稀疏集。

**证明。** Ramsey 零使每个非空基本块含有一份与集合不交的非空开块，该开块也与其闭包不交，故集合稀疏。反过来，若 $E$ 稀疏，则 $O=[\omega]^\omega\setminus\overline E$ 是稠密开集。对任一基本块按定理 50.1 纯缩。产物不可能与 $O$ 不交，因为它本身是非空开块，必须命中稠密的 $O$。所以可纯缩到 $O$ 内，从而避开 $E$。$\square$

## 51.2 对角融合让可数多个障碍同时可避

**命题 51.2。** 可数多个 Ramsey 零集的并仍 Ramsey 零。因此在 $\tau_E$ 中，Ramsey 零集与第一纲集同一。

**证明。** 令障碍为 $E_0,E_1,\ldots$，固定原块 $[s,A]$。递归选 $b_0<b_1<\cdots$，每次从前轮保留的无限尾取下一点。选下 $b_n$ 之后，先去掉 $b_n$ 以内的点，然后对每个 $u\subseteq\{b_0,\ldots,b_n\}$ 及每个 $i\le n$，依次用 $E_i$ 的 Ramsey 零性质缩尾，使以 $s\cup u$ 为茎的块避开 $E_i$。一轮只有有限个配对，且后续缩尾不会破坏已经达成的避让。记该轮最后的尾为 $A_{n+1}$，供下一轮选点。

取 $B=\{b_n:n\in\omega\}$。固定一个具体 $X\in[s,B]$ 和一个障碍下标 $i$。因为 $X\setminus s$ 无限，取 $n\ge i$ 且 $b_n\in X\setminus s$；令 $u=(X\setminus s)\cap\{b_0,\ldots,b_n\}$。那么 $X$ 的剩余尾包含在 $A_{n+1}$ 中，故 $X\in[s\cup u,A_{n+1}]$，它在第 $n$ 轮就被安排避开 $E_i$。由于 $X,i$ 任意，整个 $[s,B]$ 都避开障碍之并。最后用命题 51.1，把稀疏集逐个换成 Ramsey 零集，便得到与第一纲的等同。$\square$

注意这个证明没有要求某个无限严格递减尾的交仍无限。最后拿到的是一轮一个、经过留存关系对角安排的点。相关的 $n$ 要根据正在检查的 $X$ 和固定的障碍编号 $i$ 选；如果直接拿预先指定的第 $i$ 个点，$X$ 可能跳过它。

## 51.3 Ellentuck 判据与 Borel 推论

**定理 51.1（Ellentuck 判据）。** $E\subseteq[\omega]^\omega$ 完全 Ramsey，当且仅当它有 $\tau_E$ 的 Baire 属性。特别地，每个普通乘积拓扑的 Borel 集都是完全 Ramsey。

**证明。** 若 $E$ 与开集 $O$ 之差 $\Delta=E\triangle O$ 是第一纲，命题 51.2 允许在给定茎不变时缩尾避开 $\Delta$。在得到的块上，$E$ 与 $O$ 的成员资格处处相同；再对 $O$ 用定理 50.1 作纯缩小，即得到 $E$ 的两种同色情形之一。

若 $E$ 完全 Ramsey，取所有包含在 $E$ 内的基本块之并 $O$，即它的内部。给任一 $[s,A]$，完全 Ramsey 性给 $[s,B]$，使它全含于 $E$ 或与 $E$ 不交。第一种情况下这个块本身开，故属于 $O$；第二种也当然避开 $E\setminus O$。所以 $E\triangle O=E\setminus O$ 是 Ramsey 零，具有所需的 Baire 表示。最后，普通乘积开集也是 $\tau_E$ 开集；有 Baire 属性的集合对可数并封闭，因为可数个对称差的并仍第一纲；对补也封闭，因为开集的补只差一个稀疏边界就等于它的内部。因此它们构成包含开集的 $\sigma$-代数，普通 Borel 集具有 $\tau_E$ 的 Baire 属性。$\square$

例如 $[\varnothing,2\omega]$ 在普通乘积拓扑中闭且无内部：只要允许再固定一个更大的奇数为存在，就能走出此集。在 Ellentuck 拓扑中它却是一个非空基本开块，当然不能是 Ramsey 零。这里换拓扑不是改写术语，而是让“避开还必须固定茎”变成可以反复使用的局部条件。可参见 [Ellentuck 的原论文](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/new-proof-that-analytic-sets-are-ramsey/21A99DC9D4BB1FF38D240C83E06D9017)；本节 Borel 结论对应 Galvin–Prikry 定理，没有引用解析集情形作前提。

## 51.4 练习

<div data-mb-exercise="ch51-ex01">

**51.1** 固定一个无限子集 $X$。直接证明单点集 $\{X\}$ 是 Ramsey 零，并从中推出任意可数子集都是 Ramsey 零。

</div>

<div data-mb-exercise="ch51-ex02">

**51.2** 完整核对 $[\varnothing,2\omega]$ 在普通乘积拓扑中闭且稀疏，在 Ellentuck 拓扑下却不是 Ramsey 零。不许把两种“开块”混用。

</div>

<div data-mb-exercise="ch51-ex03">

**51.3** 把无限集 $X$ 染为颜色 $\min X$。每一颜色类是否是完全 Ramsey 集？为什么不存在使所有无限子集同色的无限集合？这与有限染色结论矛盾吗？

</div>

<div data-mb-exercise="ch51-ex04">

**51.4** 若 $N$ 是 Ramsey 零集，证明 $E$ 完全 Ramsey 当且仅当 $E\triangle N$ 完全 Ramsey。给出不必展开 Baire 属性的纯缩尾证明。

</div>

<div data-mb-exercise="ch51-ex05">

**51.5** 给定一列 $\tau_E$ 稠密开集 $O_i$，证明每个基本块都可保持原茎纯缩到 $\bigcap_i O_i$ 里。说明这里除了普通 Baire 定理的“交稠密”外，还额外得到什么。

</div>
