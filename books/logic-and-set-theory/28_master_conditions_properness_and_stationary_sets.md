# 第二十八章　主条件保住哪些驻集

闭无界集穿入迫使没有添实数，却能让原来遇到每条闭无界集的集合突然避开一条。这并不矛盾：新出现的是长集合与旧驻集之间的关系。要细分哪些关系会变，不能只数不可数基数还剩哪些，而要问一个条件能否同时照顾某个可数初等子结构中看到的全部稠密要求。这样的条件称为主条件。一般的适当迫使能在所有相关子结构上找到主条件；在上一章的例子里，答案却恰好由子结构截断点是否落在目标驻集里决定。

## 28.1　适当迫使的局部要求

仍在基模型 $M$ 内讨论，记 $\kappa=\omega_1^M$。设 $\mathbb P$ 是偏序，$N\prec H_\Theta$ 可数且含 $\mathbb P$。集合 $B\subseteq\mathbb P$ 在 $q$ 以下预稠密，意为任意 $r\le q$ 都与某个 $b\in B$ 相容。称 $q$ 是 **$N$-主条件**，若对每个属于 $N$ 的稠密集 $D\subseteq\mathbb P$，$D\cap N$ 在 $q$ 以下预稠密。这等价于 $q$ 迫使泛型滤子遇到每个这样的 $D\cap N$：预稠密时，与某个 $b\in D\cap N$ 的共同加强条件在 $q$ 以下稠密；不预稠密时，有一个 $r\le q$ 与全部 $b$ 不相容。

称 $\mathbb P$ **适当**（proper），若对所有足够大的正则 $\Theta$，每个这样的 $N$ 与每个 $p\in\mathbb P\cap N$，都有一个 $N$-主条件 $q\le p$。注意 $q$ 本身不必在 $N$ 里，也不必属于每个 $D$；控制的是泛型滤子将来从 $N$ 里面取到见证。

**引理 28.1（保持第一个不可数序数）。** 适当迫使保持 $\kappa=\omega_1$。

**证明。** 若 $p$ 迫使 $\dot f:\omega\to\kappa$ 共尾，事先在基模型中为每个 $n$ 记下稠密集 $D_n$，包含与 $p$ 不相容的条件及在 $p$ 下决定 $\dot f(n)$ 的条件。另将后者所决定的序数记作部分函数 $b_n$ 的值。取含 $p,\mathbb P,(D_n,b_n)_n$ 的可数初等子结构 $N$，再取主条件 $q\le p$。任何含 $q$ 的泛型都遇到 $D_n\cap N$；相容性排除第一种条件，且在选中的条件 $s$ 上，$b_n(s)$ 由初等性落在 $N\cap\kappa=\delta$ 中。因此 $q$ 迫使 $\dot f$ 的所有值都小于 $\delta<\kappa$，与共尾矛盾。较小序数原来的可数枚举不会消失，而若 $\kappa$ 变为可数便会有这样的共尾列，故 $\omega_1$ 不变。$\square$

## 28.2　用一个极限点保住驻性

**定理 28.2（主条件的驻集检验）。** 设 $\mathbb P$ 保持 $\kappa=\omega_1$，$T\subseteq\kappa$ 是旧驻集。若对每个条件 $p$ 和每个在 $p$ 下命名闭无界集的 $\dot C$，都能找到下述子结构 $N$ 及主条件 $q\le p$：$N$ 含全部证明所需参数且 $\delta=N\cap\kappa\in T$，则 $T$ 在扩展中仍驻。特别地，每个适当迫使都保持旧驻集。

**证明。** 固定 $p,\dot C$。对每个 $\alpha<\kappa$，定义稠密集 $D_\alpha$，由与 $p$ 不相容的条件及满足以下要求的 $s\le p$ 组成：$s$ 迫使某个旧序数 $\beta>\alpha$ 属于 $\dot C$。第二类条件的存在性来自 $\dot C$ 的无界性和真值引理，故该集合确实稠密。为第二类条件将最小的此类 $\beta$ 记作 $b_\alpha(s)$；把整个序列 $(D_\alpha,b_\alpha)_{\alpha<\kappa}$ 放入选取 $N$ 的参数中。对每个 $\alpha<\delta$，有 $\alpha\in N$，故这对函数和集合在 $N$ 中。含 $q$ 的泛型遇到某个 $s\in D_\alpha\cap N$，它不能与 $p$ 不相容；由元素和函数都在 $N$，取值 $b_\alpha(s)$ 也在 $N\cap\kappa$。因此 $\dot C$ 在 $\delta$ 以下共尾；$\dot C$ 的闭性使 $\delta\in\dot C\cap T$。从任意试图迫使命名 club 的 $p$ 都可这样找到加强条件，因此没有条件迫使出现一条避开 $T$ 的 club。对于适当迫使，引理 28.1 给 $\kappa$ 保持，引理 27.1 结合 $T$ 的驻性提供所需的 $\delta$，适当性提供主条件。$\square$

此处用基模型里的稠密集合与见证函数核对取值，所以不需要另行假设 $N$ 自己能计算整个基模型的迫使关系。

## 28.3　穿入迫使的精确边界

**定理 28.3（截断点与主条件）。** 在[第二十七章](27_countable_elementary_hulls_and_club_shooting.md)的 $\mathbb C(S)$ 中，设 $N$ 含 $S,\kappa,\mathbb C(S)$。对任意 $p\in N\cap\mathbb C(S)$，存在加强 $p$ 的 $N$-主条件，当且仅当 $\delta=N\cap\kappa$ 属于 $S$。

**证明。** 若 $\delta\in S$，在基模型中把 $N$ 中所有稠密集依次列出。仿照定理 27.3，在 $N$ 内使下降链遇到各 $D\cap N$，并使条件最大元共尾于 $\delta$。稠密即可，不需要开放，因为封顶条件 $q$ 加强每个被选中的见证，所以在 $q$ 以下任意条件都与该见证相容。这给主条件。

反过来，设已有这样的 $q$。对每个 $\alpha<\delta$，最大元大于 $\alpha$ 的稠密集由 $\alpha$ 与 $\mathbb C(S)$ 定义，故在 $N$ 中。泛型遇到的 $N$ 内见证的最大元仍小于 $\delta$。由此 $C_G\cap\delta$ 共尾于 $\delta$，而 $C_G$ 闭且包含在 $S$ 内，因此 $\delta\in S$。$\square$

**推论 28.4（哪些旧驻集保留）。** 对任意基模型中的 $T\subseteq\kappa$，$\mathbb C(S)$ 迫使 $T$ 驻，当且仅当 $T\cap S$ 在基模型里驻。并且 $\mathbb C(S)$ 适当，当且仅当 $S$ 包含一条旧闭无界集。

**证明。** 若 $T\cap S$ 驻，按引理 27.1 选 $\delta\in T\cap S$，用定理 28.3 得主条件，再用定理 28.2 保存 $T$。若 $T\cap S$ 不驻，取旧 club $D$ 与它不交。$D$ 在 $\kappa$ 保持不变的扩展里仍闭且无界：这两条性质只检验旧序数和它们在 $D$ 中的次序与归属。于是 $D\cap C_G$ 是一条避开 $T$ 的 club。若 $S$ 包含旧 club，任何含 $S,\kappa$ 的相关 $N$ 都可由初等性包含一个这样的 club；其在 $\delta$ 以下的点共尾于 $\delta$，故 $\delta\in S$，得到适当性。若 $S$ 不含旧 club，$\kappa\setminus S$ 是驻集，刚证过它会失去驻性，与定理 28.2 给出的适当性推论冲突。$\square$

因此驻且余集也驻的 $S$ 给出一个可数分配、保持 $\omega_1$、却不适当的迫使。适当迫使的进一步背景见 [Asaf Karagila, Forcing lecture notes，Proper forcing](https://karagila.org/files/Forcing-2023.pdf#page=44)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 证明若 $q$ 是 $N$-主条件，所有 $q'\le q$ 也都是。反之，证明一个条件若加强了每个稠密集 $D\in N$ 中的某个 $N$ 内成员，就一定是 $N$-主条件。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 从定义证明可数闭迫使是适当迫使。下降列是否必须作为一个对象留在用于初等性的 $N$ 里面？

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 设 $S=\kappa\setminus\{\omega\}$。证明 $\mathbb C(S)$ 适当而不在整个偏序上可数闭，但有一个可数闭的稠密子偏序。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 将 $\kappa$ 分成两个驻集 $S_0,S_1$，令 $S=S_0$。分别判断旧驻集 $S_0,S_1$ 的驻性和 $\omega_1$ 在扩展中的命运。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 找一个基模型中的 $T\subseteq\kappa$，使 $T$ 既不包含于 $S$ 也不与 $S$ 不交，但在 $\mathbb C(S)$ 扩展中变为不驻。假定 $S$ 与其补集都是驻集，并给出避开 $T$ 的闭无界集的明确写法。

</div>
