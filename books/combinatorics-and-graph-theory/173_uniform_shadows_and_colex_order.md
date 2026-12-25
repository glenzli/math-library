# 第一百七十三章　集合族的下影与余字典序：把大集合的公共边界尽量叠在一起

一本图册若记录七个三角形，允许不同三角形共用边，那么总共能少到多少条边？逐个三角形数三条边会反复计算重合部分。把一个三角形看成三元顶点集，所有出现过的边就是这些三元集的二元下影。我们先给出容易算出的比例界，再找出一种特别紧凑的排列，让下影的大小可以精确计算。

## 173.1 下影与相邻层双重计数

记 $[n]=\{1,\ldots,n\}$，$\binom{[n]}{k}$ 为所有 $k$ 元子集。对 $1\le k\le n$ 和族 $\mathcal A\subseteq\binom{[n]}{k}$，定义**下影**
$$
 \partial\mathcal A
 =\{B\in\textstyle\binom{[n]}{k-1}:\exists A\in\mathcal A,\ B\subset A\}.
$$
例如 $\mathcal A=\{\{1,2,3\},\{1,2,4\}\}$ 的下影是 $\{12,13,23,14,24\}$，这里 $ij$ 表示 $\{i,j\}$。两块三元集共用了一条边，所以共有五条而不是六条。

**命题（局部 LYM 界）。** 下沉一层时，占整层的比例不会变小：
$$
 \frac{|\partial\mathcal A|}{\binom n{k-1}}
 \ge \frac{|\mathcal A|}{\binom n k}.
 \tag{173.1}
$$

**证明。** 数满足 $B\subset A$ 的对 $(B,A)$，其中 $A\in\mathcal A$、$|B|=k-1$。每个 $A$ 被数 $k$ 次；每个 $B\in\partial\mathcal A$ 最多可从 $[n]\setminus B$ 添入 $n-k+1$ 种元素。因此
$$
 k|\mathcal A|\le (n-k+1)|\partial\mathcal A|.
$$
两层大小满足 $k\binom n k=(n-k+1)\binom n{k-1}$，除过去即得式 (173.1)。证毕。

它在各层的密度上说得很清楚，但对稀疏的族未必紧。例如在六个顶点上记录七个三角形，只推出至少 $\lceil 21/4\rceil=6$ 条边。六条边却未必足以围出七个三角形；还要追踪哪些大集合会共用哪些小集合。

## 173.2 余字典序让最大的标签最后出现

在不同的同层集合 $A,B$ 之间规定：若对称差 $A\mathbin{\triangle}B$ 的最大元素在 $B$，就记 $A<_{\rm colex}B$，称为**余字典序**（colex）。这确实是全序：把集合成员位从大标签向小标签排列，再按二进制词的字典序比较，便是这条规则。所有不含最大标签的集合先出现；在固定最大标签后，去掉该标签，剩下的部分仍按余字典序排。

记 $\mathcal C_k(n,m)$ 为 $\binom{[n]}k$ 中该序的前 $m$ 个。三元集的开头是
$$
 123,\ 124,\ 134,\ 234,\quad 125,\ 135,\ 235,\ 145,\ 245,\ 345,\quad 126,\ \ldots .
$$
前四项先用完 $\binom{[4]}{3}$；接下来的六项以 $5$ 为最大元素，去掉 $5$ 后正好依次跑完 $[4]$ 中的二元集。和按最小标签排序不同，这个做法会尽量先把较小的顶点集用足。

## 173.3 初段的下影仍是初段，可以直接计算

**定理。** 给 $1\le k\le n$ 和 $1\le m\le\binom n k$。存在唯一表示
$$
 m=\binom{a_k}{k}+\binom{a_{k-1}}{k-1}+\cdots+\binom{a_t}{t},
 \qquad a_k>a_{k-1}>\cdots>a_t\ge t\ge1.
 \tag{173.2}
$$
其中 $a_k\le n$。下影 $\partial\mathcal C_k(n,m)$ 是 $(k-1)$ 层的余字典初段，且
$$
 |\partial\mathcal C_k(n,m)|
 =\binom{a_k}{k-1}+\binom{a_{k-1}}{k-2}+\cdots+\binom{a_t}{t-1}.
 \tag{173.3}
$$
$m=0$ 时，下影为空，不用展开。

**证明。** 先说明表示。取最大的 $a=a_k$ 满足 $\binom a k\le m$，余数 $s=m-\binom a k$ 满足
$$
 0\le s<\binom{a+1}{k}-\binom a k=\binom a{k-1}.
$$
若 $s>0$，再对 $s$ 作下一层的同样选择，得 $a_{k-1}<a$，如此直到余数为零。到第 $1$ 层若仍有正余数，它本身就是 $\binom{a_1}{1}$。唯一性也跟着同一递推：可归纳假设第 $k-1$ 层里，所有合法展开的首指标是其贪心指标。若任意一个第 $k$ 层展开首指标为 $a$，其余数非零时，归纳假设给 $s<\binom{a_{k-1}+1}{k-1}\le\binom a{k-1}$。余数为零同样满足严格上界，故 $\binom a k\le m<\binom{a+1}k$，首项只能是贪心选出的首项。第 $1$ 层的唯一性直接成立。

再证明下影结论。$k=1$ 时，非空族的下影只有空集，数量恰为 $\binom{a_1}{0}=1$。对 $k\ge2$，由余字典序的分块，$\mathcal C_k(n,m)$ 先包含 $[a]$ 的所有 $k$ 元集；若 $s>0$，还包含把 $a+1$ 添进 $\mathcal C_{k-1}(a,s)$ 的各集合，此时 $a<n$。不含 $a+1$ 的下影部分正是 $\binom{[a]}{k-1}$：其中每个集合都可在 $[a]$ 添一元素，后来加入的集合若丢掉 $a+1$，也只会得到这层中已有的成员。含 $a+1$ 的下影部分，是把 $a+1$ 添入 $\partial\mathcal C_{k-1}(a,s)$ 所得。按归纳，后一部分在含 $a+1$ 的块内靠前，因此整个下影仍是初段，其大小为 $\binom a{k-1}+|\partial\mathcal C_{k-1}(a,s)|$。将这个递推展开正是式 (173.3)。证毕。

例如 $k=3,m=13$ 时，$13=\binom53+\binom32$。前十项用完五个顶点上的三元集，再用第六个顶点配 $12,13,23$，对应的边只有新添的 $16,26,36$。所以边数为 $\binom52+\binom31=13$。本章只计算这个构造；[下一章](174_kruskal_katona_coordinate_compressions.md)解释为什么换任何别的十三个三元集都不能更少。

## 习题

<div data-mb-exercise="ch173-ex01">

把 $\binom{[6]}3$ 的前七个余字典序集合列出来，直接写出它们的全部二元下影，并用式 (173.3) 核对。

</div>

<div data-mb-exercise="ch173-ex02">

在 $[8]$ 上，求大小为 $41$ 的四元层余字典初段的二项式展开和三元下影大小，写出每一步的余数。

</div>

<div data-mb-exercise="ch173-ex03">

令 $\mathcal A=\mathcal C_3(6,13)$，求 $\partial\mathcal A$ 和 $\partial^2\mathcal A$ 的大小。分两次用初段公式计算，并解释这些单元素从哪里来。

</div>

<div data-mb-exercise="ch173-ex04">

对 $0\le k<n$，令 $\nabla\mathcal A=\{B\in\binom{[n]}{k+1}:\exists A\in\mathcal A,\ A\subset B\}$。用取补和式 (173.1) 推出上影界 $|\nabla\mathcal A|\ge\frac{n-k}{k+1}|\mathcal A|$，并给一个取等的例子。

</div>

<div data-mb-exercise="ch173-ex05">

证明非空的余字典初段 $\mathcal C_k(n,m)$ 所使用的标签恰是 $[b]$，其中 $b$ 为满足 $\binom b k\ge m$ 的最小整数。取 $k=3,m=8$，求 $b$ 和二重下影大小。

</div>
