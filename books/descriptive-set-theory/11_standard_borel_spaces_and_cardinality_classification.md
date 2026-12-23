# 第十一章　标准 Borel 空间与基数分类

闭区间 $[0,1]$ 连通，Cantor 空间 $2^{\mathbb N}$ 却有许多开闭集，二者不能同胚。如果只保留哪些集合可用开集作可数运算得到，它们反而没有区别。本章要构造此意义下的同构；单凭“点一样多”并不能保证一个任意选取的双射是 Borel 的。

## 11.1　只记住可测结构

**定义 11.1（标准 Borel 空间）。** 若 $(X,\mathscr S)$ 是可测空间，且存在一个 Polish 拓扑 $\tau$ 使 $\mathscr S=\mathcal B(\tau)$，称其为标准 Borel 空间，称 $\tau$ 为一个相容拓扑。若双射 $f:X\to Y$ 与 $f^{-1}:Y\to X$ 都对各自的 $\sigma$-代数可测，称 $f$ 为 **Borel 同构**。

Polish 空间忘掉具体拓扑后自动给出一个标准 Borel 空间。再设 $A$ 是某个 Polish 空间 $X$ 的 Borel 子集。相对 Borel 集恰为 $A\cap B$，其中 $B$ 在 $X$ 中 Borel：这些迹构成包含全部相对开集的 $\sigma$-代数，而“迹为相对 Borel”的 $B$ 也形成包含全部开集的 $\sigma$-代数。由[定理 10.4](10_polish_topology_refinement_and_borel_observables.md)先细化 $X$ 使 $A$ 开闭，再限制到 $A$，得到诱导这个迹 $\sigma$-代数的 Polish 拓扑。所以一个 Borel 子集即使继承的拓扑不 Polish，仍是标准 Borel 空间。比如通常的 $\mathbb Q$ 没有孤立点，又是可数个单点的并，因此是自身里的稀少集，不能满足非空 Polish 空间的 Baire 定理；改用离散拓扑可得到相同的 Borel 集，即它的所有子集。

## 11.2　用可数个地址把点编码成闭集

由第十章，一个标准 Borel 空间总可选零维的相容 Polish 拓扑。以下把“零维”变成可以逐坐标回读的地址。写 $\mathcal N=\mathbb N^{\mathbb N}$、$\mathcal C=2^{\mathbb N}$，均取离散因子的积拓扑。

**定理 11.2（闭的 Baire 模型）。** 零维 Polish 空间与 $\mathcal N$ 的某个闭子集同胚。因此每个标准 Borel 空间都与 $\mathcal N$ 的一个闭子集 Borel 同构。

**证明。** 空间为空时取空模型。否则在 $X$ 上固定一个兼容的完备度量 $d$，可用 $\min(1,d)$ 保证直径不超过 $1$。从 $P_{\varnothing}=X$ 开始，递归地把每个深度为 $n$ 的非空开闭集 $P_s$ 分成至多可数个互不相交的非空开闭子块，各直径不超过 $2^{-n-1}$。做法是用开闭基的元素覆盖 $P_s$，挑选的元素都应包含于 $P_s$ 且足够小。可取可数子覆盖：第二可数空间任意开覆盖有可数子覆盖，因为对每个被某覆盖集包含的基元素选择一个这样的覆盖集，已能覆盖全空间。随后把所选的第 $i$ 个开闭集减去更早的有限并，舍掉空集。每个差仍开闭且不变大，所有差组成所需的划分。

给同一 $P_s$ 下的子块用互异自然数编号，子块地址是在 $s$ 后添一项。设 $T$ 是所有已出现的有限地址，$[T]\subseteq\mathcal N$ 是每个有限前缀都在 $T$ 中的无限地址集。$[T]$ 闭，因为不在其中的序列有一个无效的有限前缀。每个 $x\in X$ 在各层有唯一子块，给出一个地址。反过来对任意 $\alpha\in[T]$，沿 $P_{\alpha|n}$ 每层取一点；嵌套和直径界说明点列 Cauchy，完备性给极限，闭性使极限位于所有子块。直径趋零保证交中至多一个点。于是点与地址一一对应。

某个地址柱集的原像正是相应的开闭块，故地址映射连续。对地址前缀越来越长，对应点都落入直径越来越小的块；更准确地说，某点的任意度量球包含一个足够深的含该点的块，故逆映射连续。最后，在标准 Borel 空间上先选零维相容 Polish 拓扑，所得同胚便给出所述 Borel 同构。

另一个有用的模型是 Cantor 空间里的一个 $G_\delta$ 集。自然数 $a$ 记录为 $a$ 个零后接一个 $1$，定义
$$
\kappa(a_0,a_1,\ldots)=0^{a_0}1\,0^{a_1}1\,0^{a_2}1\cdots .
\tag{11.1}
$$
像正好是 $Q=\{b\in\mathcal C:b(n)=1\text{ 对无穷多个 }n\text{ 成立}\}$；按每两个分隔符之间的零数唯一回读，包括第一个 $1$ 前的零。产生指定长度的输出前缀，只需读有限个完整自然数；回读指定个数的自然数，只需看到相应个数的 $1$，所以 $\kappa$ 与逆都连续。$Q=\bigcap_{k\ge0}\bigcup_{n\ge k}\{b:b(n)=1\}$ 为 $G_\delta$。若 $D$ 在 $\mathcal N$ 中闭，$\kappa(D)$ 在 $Q$ 中相对闭，故可写成 $Q$ 与 $\mathcal C$ 中的某闭集之交。度量空间中闭集 $F$ 是各个开邻域 $\{b:d(b,F)<1/k\}$（$k\ge1$）的交（空集直接处理），所以 $\kappa(D)$ 仍是 $G_\delta$ 集。这里仅断言“同胚到子空间”，并不把整个 $\mathcal N$ 误作 $\mathcal C$ 的闭子集。

## 11.3　把两条可测嵌入拼成双射

**引理 11.3（Borel 版 Schröder–Bernstein）。** 设 $f:X\to Y$、$g:Y\to X$ 是单射，都是到各自像的 Borel 同构，且 $f(X)$ 在 $Y$ 中 Borel、$g(Y)$ 在 $X$ 中 Borel。则 $X,Y$ Borel 同构。

**证明。** 因为两个像都 Borel，而两个逆都相对 Borel，$f$ 与 $g$ 分别把定义域中的 Borel 子集送为整个目标里的 Borel 集。置
$$
A_0=X\setminus g(Y),\qquad A_{n+1}=g(f(A_n)),\qquad A=\bigcup_{n\ge0}A_n .
$$
它们均 Borel，且 $g(f(A))=A\setminus A_0$，因为 $g(f(A_n))\subseteq g(Y)$ 与 $A_0$ 不交。定义
$$
h(x)=
\begin{cases}
f(x), &x\in A,\\
g^{-1}(x), &x\notin A.
\end{cases}
\tag{11.2}
$$
后一部分有定义，因为 $X\setminus A\subseteq g(Y)$。若 $x\notin A$，则 $g^{-1}(x)\notin f(A)$，否则 $x\in g(f(A))\subseteq A$。反过来若 $y\notin f(A)$，则 $g(y)\notin A$：它不在 $A_0$，也不能在 $g(f(A))$，因为 $g$ 单射。于是 $h$ 的两个分支分别双射到 $f(A)$ 与 $Y\setminus f(A)$。$h$ 在 Borel 划分上由两个 Borel 映射拼成；$h^{-1}$ 在 $f(A)$ 用 $f^{-1}$、在其补集用 $g$，也 Borel。

**定理 11.4（标准 Borel 同构的分类）。** 两个标准 Borel 空间 Borel 同构当且仅当它们基数相同。特别地，每个不可数标准 Borel 空间都与 $\mathcal C$ Borel 同构。

**证明。** 同构必然给出同基数。可数标准 Borel 空间的一切子集都是单点闭集的可数并（包括空集），所以基数相等时任意双射都可用。现在设 $X$ 不可数，按定理 11.2 先把它识别为 $\mathcal N$ 的不可数闭子集 $D$。[第九章的完美集定理](09_perfect_set_theorem_and_continuous_witnesses.md)给出 $\mathcal C$ 到 $D$ 的同胚嵌入，像因紧性闭于 $D$。另一方向使用 $\kappa|_D:D\to\mathcal C$，它是同胚到一个 Borel 像。两条嵌入都满足引理 11.3 的假设，故 $D$ 与 $\mathcal C$ Borel 同构。两个不可数标准 Borel 空间分别与 $\mathcal C$ 同构，即彼此同构。

特别是 $[0,1]$、$\mathbb R$、$\mathcal N$ 与 $\mathcal C$ 的作为 Borel 空间的区别，不能靠 Borel 结构本身辨认。若另外指定拓扑、测度或群作用，就得到不同的同构问题；这里未要求双射保连续、保测度或保运算。一般的 Borel 同构定理见 [Anush Tserunyan，讲义第 14 节](https://www.math.mcgill.ca/atserunyan/Teaching_notes/dst_lectures.pdf#page=55)。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 在 $\mathcal N$ 中取集合 $D$：首项为 $0$ 时后续每项只能取 $0$ 或 $1$；首项为 $n\ge1$ 时后续各项全为 $0$。证明 $D$ 闭，列出恰为孤立点的分支，并判断 $D$ 与 $\mathcal C$ 能否同胚或 Borel 同构。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 写出 (11.1) 对输入前缀 $(2,0,3)$ 给出的完整前三段。证明 $Q$ 在 $\mathcal C$ 中既稠密又有稠密补集。再证明若把域限制为 $D=\{a\in\mathcal N:0\le a_n\le n+1\ \forall n\}$，则 $\kappa(D)$ 在整个 $\mathcal C$ 中闭。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 在 $\mathcal C$ 的两个副本 $X,Y$ 间，取 $f(x)=0x$、$g(y)=1y$，其中数字放在序列开头。求引理 11.3 中的 $A_n,A$，并给出拼接双射的逆。判断以下输入分别走哪个分支（前添 $0$ 或去掉开头的 $1$）：$00\ldots$、$10100\ldots$、$111\ldots$ 和无限交替的 $101010\ldots$。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 令 $X,Y$ 为标准 Borel 空间，$f:X\to Y$ 是 Borel 单射。用本章的闭模型及[定理 5.3](05_borel_injections_and_lusin_souslin.md)证明 $f(X)$ 在 $Y$ 中 Borel，且 $f^{-1}:f(X)\to X$ 相对 Borel 可测。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 对任意 Polish 空间 $X$ 的子集 $A$，在 $A$ 上取迹 $\sigma$-代数。证明这个可测空间是标准 Borel 当且仅当 $A$ 在 $X$ 中 Borel。说明为什么“$A$ 是解析集”不足以替代后一个条件。

</div>
