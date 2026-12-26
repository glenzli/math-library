# 第一章　把相交族移向小标号，再数它的大小

从五个标号中选择若干二元集，要求任意两个所选集合都有公共元素。一种排法是选四个含标号 $1$ 的二元集。也有把三个标号构成的三条边全选进来的排法，虽然两两相交，却没有一个所有集合都含有的标号。本章用位移把集合族整理到便于计数的形状，再判断这两种排法中哪一种能放入更多集合。

## 1.1 相交条件与单星

令 $n,k$ 为整数，$1\le k\le n$，记 $[n]=\{1,\ldots,n\}$，$\binom{[n]}{k}$ 为 $[n]$ 的所有 $k$ 元子集组成的集合。若 $\mathcal F\subseteq\binom{[n]}{k}$ 中任意两个成员都相交，称 $\mathcal F$ 是 **$k$-一致相交族**。空族也满足这个条件。对 $c\in[n]$，记
$$
\mathcal S_c(n,k)=\{A\in\textstyle\binom{[n]}{k}:c\in A\}.
$$
这个族称为以 $c$ 为中心的**单星**，其大小为 $\binom{n-1}{k-1}$。

当 $n<2k$ 时，任意两个 $k$ 元集 $A,B$ 有 $|A\cap B|=2k-|A\cup B|\ge2k-n>0$。所以全部 $\binom{[n]}{k}$ 就是相交族，最大大小为 $\binom nk$。以下的上界关心 $n\ge2k$ 的情形。

## 1.2 只在目标集合尚未出现时移动

对 $1\le i<j\le n$，若 $j\in A,i\notin A$，记 $A^{ij}=(A\setminus\{j\})\cup\{i\}$。对给定族 $\mathcal F$，把每个满足 $j\in A,i\notin A$ 且 $A^{ij}\notin\mathcal F$ 的成员 $A$ 换成 $A^{ij}$，其余成员保留。判断目标是否已出现时始终查看操作前的 $\mathcal F$。将输出族记为 $S_{ij}\mathcal F$，称该操作为 **$(i,j)$ 位移**。

**引理 1.1（位移的保持性质）。** 位移保持一致度 $k$ 和族的大小。若原族相交，位移后的族也相交。

**证明。** 替换过程删去一个标号并添入另一个，保持每个集合的大小。移走的成员的像不在原族，因此不会与保留的成员重合。从一个被移得的集合可通过把 $i$ 换回 $j$ 唯一找回原成员，所以两个不同成员不会移到同一集合。故族的大小不变。

设原族相交，而位移后的两个成员不相交。若二者都保留，则它们原来就不相交。若二者都移动，则二者都含 $i$，也不可能不相交。因此可写成一个移得的 $A^{ij}$ 和一个保留的 $B$。原来 $A$ 与 $B$ 相交，而 $A^{ij}$ 与 $B$ 不相交，故 $A\cap B=\{j\}$，并且 $i\notin B$。所以 $B$ 具有可替换的标号。但 $B$ 没有移动，只可能是因为 $B^{ij}\in\mathcal F$。由于原来的 $A$ 不含 $i$，又有 $A\cap B=\{j\}$，可得 $A\cap B^{ij}=\varnothing$，与原族相交矛盾。

称 $\mathcal F$ **已位移**，若对每个 $i<j$ 和每个有 $j\in A,i\notin A$ 的成员，均有 $A^{ij}\in\mathcal F$。若尚未达到这个条件，就选一个确实会改变族的位移施加。量
$$
W(\mathcal F)=\sum_{A\in\mathcal F}\ \sum_{a\in A}a
$$
是非负整数，每次实际移动一个成员就减少 $j-i$，所以这种选择只能执行有限次。终止时族已位移。由引理 1.1，从相交族出发，所得族仍相交且大小相同。关于位移法的标准构造，可参阅 [Péter Frankl，〈The Shifting Technique in Extremal Set Theory〉](https://www.renyi.hu/~pfrankl/1987-4.pdf)。

## 1.3 按是否含有最后一个标号分裂

对 $\mathcal F\subseteq\binom{[n]}k$，分别记
$$
\mathcal F_0=\{A\in\mathcal F:n\notin A\},\qquad
\mathcal F_1=\{A\setminus\{n\}:A\in\mathcal F,\ n\in A\}.
$$
它们都是 $[n-1]$ 上的族，分别有一致度 $k$ 与 $k-1$，并且 $|\mathcal F|=|\mathcal F_0|+|\mathcal F_1|$。

**引理 1.2（分裂保相交）。** 设 $k\ge2$、$n\ge2k$，且 $\mathcal F$ 已位移并相交，则 $\mathcal F_0,\mathcal F_1$ 均相交。

**证明。** $\mathcal F_0$ 是原族的子族，所以相交。若 $\mathcal F_1$ 有两个不相交的成员 $B,C$，则 $B\cup C$ 有 $2(k-1)$ 个元素。$[n-1]$ 中还有 $n-1-2(k-1)=n-2k+1\ge1$ 个元素可选，取其中一个 $h$。$B\cup\{n\}\in\mathcal F$，由于 $\mathcal F$ 已位移，将 $n$ 换为 $h$ 得 $B\cup\{h\}\in\mathcal F$。该集合与 $C\cup\{n\}\in\mathcal F$ 不相交，矛盾。

**定理 1.3（Erdős–Ko–Rado 上界）。** 若 $n\ge2k$，每个 $k$-一致相交族 $\mathcal F\subseteq\binom{[n]}k$ 都有
$$
|\mathcal F|\le\binom{n-1}{k-1}.
\tag{1.1}
$$
单星达到此界。

**证明。** 对 $n$ 归纳，同时允许所有满足 $n\ge2k$ 的正整数 $k$。若 $k=1$，两个不同单点不相交，故最多取一个。若 $n=2k$，将每个 $k$ 元集与其补集配对。每一对由两个不同集合组成，且相交族每对最多取一个，所以
$$
|\mathcal F|\le\frac12\binom{2k}k=\binom{2k-1}{k-1}.
$$

剩下 $n>2k$ 且 $k\ge2$ 的情形。由引理 1.1，先把族移到已位移，大小不变。引理 1.2 给出两个相交族。因为 $n-1\ge2k$ 且 $n-1\ge2(k-1)$，两者都能应用归纳上界，故由 Pascal 恒等式，
$$
|\mathcal F|\le\binom{n-2}{k-1}+\binom{n-2}{k-2}
=\binom{n-1}{k-1}.
$$
单星各成员都含中心，且大小恰好是右端。

上界的原始来源是 [Paul Erdős、Chao Ko 与 Richard Rado，〈Intersection Theorems for Systems of Finite Sets〉，1961 年，第 313–320 页](https://doi.org/10.1093/qmath/12.1.313)。下一章用同一次分裂研究哪些族达到这个大小。

## 习题

[本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**1.1。** 在 $[4]$ 上对 $\mathcal F=\{\{1,2\},\{2,3\},\{2,4\}\}$ 作 $S_{12}$，并计算位移前后的 $W$。对 $\mathcal G=\{\{1,3\},\{2,3\}\}$ 作同一操作，说明为什么两个集合都保留。

</div>

<div data-mb-exercise="ch01-ex02">

**1.2。** 给出一个不是相交族的二元集族，使作一次 $S_{12}$ 后变成相交族。这与引理 1.1 的相交性结论怎样对应？

</div>

<div data-mb-exercise="ch01-ex03">

**1.3。** 在 $[4]$ 上把所有二元集分成互补对。数出所有最大相交族，其中多少个是单星？举一个达到最大大小且不是单星的例子。

</div>

<div data-mb-exercise="ch01-ex04">

**1.4。** 固定一致度 $k=3$，分别求 $n=5,6,7$ 时相交族的最大大小。对三个答案各给出达到上界的构造。

</div>

<div data-mb-exercise="ch01-ex05">

**1.5。** 在 $[6]$ 上取 $\mathcal F=\{\{1,2,6\},\{3,4,6\}\}$。检验它相交，再计算 $\mathcal F_1$。给出一次确实改变 $\mathcal F$ 的位移，说明引理 1.2 的哪项假设在原族中不满足。

</div>
