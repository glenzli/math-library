# 第二十三章　把几乎全部见证放进一张紧图

知道某个存在性事件可测，并不等于知道怎样连续地选出见证。考虑一个闭关系，它的投影甚至可能不是 Borel 集；在整个投影上强求一张 Borel 图，仍然有第十二章所指出的障碍。不过固定一份概率或有限测度以后，可以丢掉很小一部分参数，再把见证限制到一个紧集上连续变化。小部分究竟允许丢掉多少，由一列可以实际分配的误差界控制。最后把一列紧片拼起来，便能在不要求处处成功的前提下恢复一个 Borel 选择。

## 23.1　有限 Borel 测度下怎样从里面取紧集

设 $X$ 为 Polish 空间，固定完备相容度量 $d$、有限 Borel 测度 $\mu$ 及其完备化 $\bar\mu$。

**引理 23.1（完备测度的紧内逼近）。** 如果 $A$ 对 $\bar\mu$ 可测，则对任意 $\varepsilon>0$，存在紧集 $K\subseteq A$，满足 $\bar\mu(A\setminus K)<\varepsilon$。

**证明。** 先给出对整个空间的紧逼近。令 $(a_j)$ 是可数稠密列；空空间取 $K=\varnothing$ 即可。对每个 $n\ge1$，半径为 $2^{-n}$ 的开球覆盖 $X$，由测度对递增并的连续性，可选有限多个球覆盖除了不足 $\varepsilon 2^{-n-2}$ 测度的部分。把选中的球换成闭球，令其并为 $T_n$。交集 $T=\bigcap_{n\ge1}T_n$ 闭且全有界：每个 $n$ 都有一个半径为 $2^{-n}$ 的有限覆盖，因此任意小尺度都有有限网。$T$ 继承完备性，故紧；并且 $\mu(X\setminus T)<\varepsilon/2$。

再证 Borel 集可在任给测度误差内从内部用闭集、外部用开集逼近。开集 $U\ne X$ 可由 $\{x:d(x,X\setminus U)\ge 1/n\}$ 递增穷尽，外部就取 $U$；$U=X$ 自己是闭的。具有双侧逼近的集合对取补封闭。对可数并 $\bigcup_j A_j$，外侧可用开逼近的并，逐项误差各取 $\eta 2^{-j-2}$ 即可；内侧先选有限个 $A_j$ 使有限并与总并的测度差小于 $\eta/2$，再对这个有限并各项取误差总和小于 $\eta/2$ 的闭子集。于是这些集合形成包含开集的 $\sigma$-代数，覆盖全体 Borel 集。

对完备可测的 $A$，先取 Borel 下夹逼 $B^-\subseteq A$，满足 $\bar\mu(A\setminus B^-)=0$；再取闭 $F\subseteq B^-$，使 $\mu(B^-\setminus F)<\varepsilon/2$。最后令 $K=F\cap T$，它是紧集的闭子集，丢掉的测度小于 $\varepsilon$。

## 23.2　给坐标分配误差，得到连续的紧限制

**引理 23.2（Baire 值函数的紧 Lusin 逼近）。** 若 $A$ 对 $\bar\mu$ 可测，且 $u:A\to\mathcal N$ 对完备化在 $A$ 上的迹可测，则任意 $\varepsilon>0$ 都有紧集 $K\subseteq A$，使 $\bar\mu(A\setminus K)<\varepsilon$，且 $u|_K$ 连续。

**证明。** 先用引理 23.1 取 $K_*\subseteq A$ 紧，使 $\bar\mu(A\setminus K_*)<\varepsilon/2$。对每个坐标 $n\ge0$，可测纤维 $E_{n,j}=\{x\in K_*:u(x)(n)=j\}$ 随 $j$ 分割 $K_*$。有限多个纤维便可覆盖除不足 $\varepsilon 2^{-n-3}$ 测度的部分。对这些有限个纤维各取紧子集 $K_{n,j}\subseteq E_{n,j}$，使这一坐标的进一步损失总和小于 $\varepsilon 2^{-n-3}$。令 $L_n$ 是这些紧子集的有限并，则
$$
\mu(K_*\setminus L_n)<\varepsilon\,2^{-n-2}.
$$
取 $K=\bigcap_{n\ge0} L_n$，它是 $K_*$ 内的闭集，故紧。将各坐标误差相加，不超过 $\varepsilon/2$，与最初损失合计小于 $\varepsilon$。在 $K$ 上，每个坐标的取值区域就是某个 $K\cap K_{n,j}$，有限多个这样的区域彼此不交且并为 $K$；它们相对闭，所以也相对开。于是每个坐标到离散自然数的映射连续，乘积拓扑给出 $u|_K$ 连续。

关键不是给输出序列的所有位同时找到一个有限的取值总表。第 $n$ 位和第 $m$ 位可以使用完全不同的划分；给每个位分一个小的损失预算，预算可求和，就能逼出同一个紧域。

## 23.3　紧图、容量公式和几乎处处 Borel 选择

**定理 23.3（紧见证逼近）。** 设 $C\subseteq X\times\mathcal N$ 闭，$A=\pi_X(C)$。则
$$
\mu^*(A)=\sup\{\mu(\pi_X L):L\subseteq C,\ L\text{ 紧}\}.
\tag{23.1}
$$
实际上，右边已经可以只用连续函数 $u:K\to\mathcal N$ 在紧集 $K\subseteq A$ 上的图来逼近，且这张图包含于 $C$。

**证明。** 定理 22.3 允许在完备化里测量 $A$ 及所有「见证有指定前缀」的解析集 $A_s$。对每个 $x\in A$，从空前缀起，选择满足 $x\in A_{s^\frown j}$ 的最小 $j$，正如[第十二章](12_analytic_uniformization_by_prefixes.md)。由 $A_s=\bigcup_j A_{s^\frown j}$ 每步可做；闭截面 $C_x$ 含任意长前缀的延伸，因而含最终选出的 $u(x)$。令 $D_s$ 是选出前缀 $s$ 的参数集，有
$$
 D_{s^\frown j}
     =(D_s\cap A_{s^\frown j})\setminus\bigcup_{i<j}A_{s^\frown i}.
$$
从 $D_\varnothing=A$ 归纳，使所有柱集原像在完备化中可测，所以 $u$ 满足引理 23.2 的假设。在其给出的紧域 $K$ 上，$x\mapsto(x,u(x))$ 连续，图 $L$ 就是 $K$ 的紧像，且 $L\subseteq C$、$\pi_X L=K$、$\mu(K)>\bar\mu(A)-\varepsilon$。反过来，任意紧 $L\subseteq C$ 的投影是 $X$ 中紧的 Borel 子集并包含于 $A$，故 $\mu(\pi_X L)\le\bar\mu(A)$。再用定理 22.3 识别 $\bar\mu(A)=\mu^*(A)$，得到式（23.1）。

例如取上一章 $x\ge 1/(u(0)+1)$ 的闭关系，$\mu$ 为 $[0,1]$ 上勒贝格测度。令 $K_m=[1/m,1]$（$m\ge1$），在 $K_m$ 上取常值 $u=(m-1,0,0,\ldots)$，图在关系中而投影测度为 $1-1/m$。但没有一个紧图覆盖整个 $(0,1]$；事实上，任何非空紧 $L\subseteq C$ 的投影都离 $0$ 有正距离，测度严格小于 $1$。这里要的是上确界，而不保证最大值。

**推论 23.4（固定测度下的几乎处处成功）。** 存在定义在整个 $X$ 上的 Borel 函数 $g:X\to\mathcal N$，使
$$
\mu\bigl(\{x:(x,g(x))\in C\}\bigr)=\bar\mu(A).
\tag{23.2}
$$
这样的成功集一定在 $A$ 内，故在 $A$ 中只漏掉 $\bar\mu$ 零集。

**证明。** 逐个使用 $\varepsilon=1/m$ 得紧片 $K_m\subseteq A$ 及相应的连续选择 $u_m$，其中 $\bar\mu(A\setminus K_m)<1/m$。令 $H=\bigcup_m K_m$。则 $H$ 为 Borel，且 $\bar\mu(A\setminus H)=0$。在 $H$ 上，令 $g(x)=u_m(x)$，其中 $m$ 为含 $x$ 的最小片编号；在 $X\setminus H$ 上取固定的零序列。分段域 $K_m\setminus\bigcup_{i<m}K_i$ 为 Borel，$u_m$ 在 $K_m$ 上连续，故 $g$ 的开集原像是可数个 Borel 集的并。映射 $x\mapsto(x,g(x))$ 为 Borel（检查乘积的可数开矩形基），所以成功集为 Borel，且夹在 $H$ 与 $A$ 之间，得到式（23.2）。

式（23.1）谈的是连续的紧限制，式（23.2）谈的是全域 Borel 函数。前者只需近似就能让各片保持紧；后者可以恰好达到测度上界，却未承诺在所有有解参数都选对。这里证明的是有限 Borel 测度的结论，不用把一般容量的 Choquet 定理作为前提。

## 习题

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 在离散空间 $\mathbb N$ 上令 $\mu(\{j\})=2^{-j-1}$。对任意 $A\subseteq\mathbb N$，给出一个有限紧子集 $K\subseteq A$，使 $\mu(A\setminus K)\le 2^{-N}$，并指出何时等号成立。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 给定 $[0,1]$ 中任意一列阈值 $r_n$，令 $u(x)(n)=\mathbf1_{\{x>r_n\}}$。直接构造一个损失不足 $\varepsilon$ 的紧集 $K$，使 $u|_K$ 连续。用勒贝格测度，并对各阈值显式安排删去的区间半径。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 对 $x\ge 1/(u(0)+1)$ 的闭关系，若紧集 $L\subseteq C$ 在 $\mathcal N$ 上的投影所能取的最大首位是 $J$，证明 $\mu(\pi_X L)\le 1-1/(J+1)$，并构造取等的 $L$。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 取非 Borel 的解析集 $A$，以及一个以它为投影的闭关系 $C$。证明不可能有全域 Borel 函数 $g$ 在每个 $x\in A$ 都满足 $(x,g(x))\in C$。为什么推论 23.4 仍成立？

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 对练习 23.3 中的闭关系，直接写出定义于 $[0,1]$ 上、成功集恰为 $(0,1]$ 的 Borel 函数，并验证其 Borel 性。比较这个函数达到的测度与单张紧图可达到的测度。

</div>

[核对本章题解](SOLUTIONS.md#第二十三章)
