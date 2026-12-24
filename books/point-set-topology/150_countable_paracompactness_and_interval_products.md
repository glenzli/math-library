# 第一百五十章　可数仿紧性与闭区间积的正规性

仿紧性要求任意开覆盖都存在局部有限开细化，而有些问题只涉及可数个逐步增大的邻域，因此可以提出更专门的覆盖条件。本章定义可数仿紧性，把它化成递增开覆盖的闭集缩小条件，再研究它与正规性之间的一个精确联系：正规空间与闭区间相乘后仍正规，当且仅当原空间可数仿紧。这一结果显示，即便新增的积因子只有紧致的一维区间，控制可数个尺度上的邻域仍然不可少。

## 150.1 可数开覆盖的闭集缩小

称空间 $X$ 可数仿紧，若每个可数开覆盖都具有局部有限开细化。细化仍应覆盖空间，但不预先要求细化的指标集可数。

**定理150.1。** 下列条件等价：

1. $X$ 可数仿紧。
2. 对每个递增开覆盖 $U_1\subseteq U_2\subseteq\cdots$，存在递增闭集列 $P_n\subseteq U_n$，使 $\bigcup_n\operatorname{int}P_n=X$。
3. 对每个递减闭集列 $F_1\supseteq F_2\supseteq\cdots$ 且 $\bigcap_n F_n=\varnothing$，存在递减开集列 $G_n\supseteq F_n$，使 $\bigcap_n\overline{G_n}=\varnothing$。

**证明。** 先设第一条，给递增开覆盖 $(U_n)$，取局部有限开细化 $(W_a)_{a\in J}$，为每个 $a$ 选正整数 $n(a)$ 使 $W_a\subseteq U_{n(a)}$。令
$$
P_n=X\setminus\bigcup_{n(a)>n}W_a.
$$
这些集合闭且递增。若 $x\in P_n$，则任一含 $x$ 的细化成员（至少存在一个）都有 $n(a)\le n$，故 $x\in U_n$。此外每个点有开邻域只遇到有限个 $W_a$，选整数 $N$ 不小于这有限个成员的全部编号，邻域便避开所有 $n(a)>N$ 的成员，因而包含于 $P_N$。这证明第二条。

反向设第二条，给任意可数开覆盖 $(O_i)_{i\ge1}$（有限覆盖可以重复成员），令 $U_n=\bigcup_{i=1}^n O_i$。取第二条给出的 $P_n$，并设 $P_0=\varnothing$。定义开集
$$
V_n=U_n\setminus P_{n-1}.
$$
任一点首次落入某个 $U_n$ 时（取最小这样的 $n$）不属于 $P_{n-1}\subseteq U_{n-1}$，所以 $V_n$ 覆盖空间。若 $x\in\operatorname{int}P_N$，这一邻域避开所有 $V_n$（$n>N$），因为 $P_{n-1}\supseteq P_N$。故 $(V_n)$ 局部有限。每个 $V_n$ 包含于 $U_n$，可将它进一步分成有限个开集 $V_n\cap O_i$（$1\le i\le n$），这些集合合起来覆盖空间，自然细化 $(O_i)$，也仍局部有限（每个点邻域只遇到有限个 $V_n$ 及其有限子族）。因此第一条成立。

第二条和第三条互为补集表述：若 $U_n=X\setminus F_n$，用 $G_n=X\setminus P_n$；反过来令 $P_n=X\setminus G_n$。此时包含、单调性和覆盖、空交条件分别互换，最后一步利用 $X\setminus\overline{G_n}=\operatorname{int}P_n$。$\square$

特别要注意第二条要求闭集的内部覆盖全空间，而不只是闭集本身覆盖；内部条件提供了证明局部有限所需要的稳定邻域。

## 150.2 正规空间上的可数局部有限覆盖缩小

下面令 $X$ 为正规 $T_1$ 空间。

**引理150.2。** 对可数局部有限开覆盖 $(W_j)_{j\ge1}$，存在开覆盖 $(V_j)$ 使 $\overline{V_j}\subseteq W_j$。

**证明。** 递归构造 $V_j$，要求
$$
X=\bigcup_{i\le j}V_i\ \cup\bigcup_{i>j}W_i.
\tag{150.1}
$$
开始时原覆盖满足 $j=0$ 的条件。第 $j$ 步，令
$$
K_j=X\setminus\left(\bigcup_{i<j}V_i\cup\bigcup_{i>j}W_i\right).
$$
由上一步的覆盖条件，$K_j$ 闭且包含于 $W_j$。正规性给开集 $V_j$ 使 $K_j\subseteq V_j\subseteq\overline{V_j}\subseteq W_j$。这样 (150.1) 仍成立。最后对任意点 $x$，由局部有限性可取 $N$ 使没有编号大于 $N$ 的 $W_i$ 含它，由 (150.1) 可知已被编号不大于 $N$ 的 $V_i$ 覆盖。因此全部 $V_j$ 确为开覆盖。$\square$

由 Urysohn 引理，选连续函数 $f_j:X\to[0,1]$，在 $\overline{V_j}$ 上等于1，在 $X\setminus W_j$ 上等于0。因为每个点邻域只遇到有限个 $W_j$，函数和 $S(x)=\sum_j f_j(x)$ 在每点邻域均为有限和，故连续；又 $(V_j)$ 覆盖，使 $S(x)\ge1$。令
$$
\varphi_j(x)=\frac{f_j(x)}{S(x)}.
$$
于是 $\varphi_j$ 连续且非负、在 $X\setminus W_j$ 上为零，局部只有有限个非零，且 $\sum_j\varphi_j(x)=1$。这是一组由可数局部有限覆盖得到的权重函数。

## 150.3 充分性：从可数仿紧性到积空间正规

**定理150.3。** 若 $X$ 正规 $T_1$ 且可数仿紧，则 $X\times[0,1]$ 正规。

**证明。** 记 $I=[0,1]$，给积空间中的不交闭集 $A,B$。对固定的 $x\in X$，截面 $A_x=\{t\in I:(x,t)\in A\}$、$B_x=\{t\in I:(x,t)\in B\}$ 是不交闭集，故为不交紧集。可找由有限个有理端点开区间与 $I$ 的交组成的相对开集 $J,K$，满足
$$
A_x\subseteq J\subseteq\overline J\subseteq K,\qquad
\overline K\cap B_x=\varnothing .
$$
这是因为 $I$ 度量、两不交非空紧集距离正；先在 $A_x$ 附近取有限个小有理区间，再稍放大得到 $K$，同时保持避开 $B_x$。闭包在 $I$ 中取。若 $A_x=\varnothing$，可取 $J=K=\varnothing$；若 $B_x=\varnothing$，可取 $J=K=I$。这种有理端点的有限并总共可数，故全部满足 $\overline J\subseteq K$ 的候选对也可数，记为 $(J_j,K_j)_{j\ge1}$。

对每一候选定义
$$
T_j=X\setminus
\left(\pi_X(A\cap(X\times(I\setminus J_j)))
\cup\pi_X(B\cap(X\times\overline{K_j}))\right).
$$
由于 $I$ 紧，闭投影定理（第100章）表明两个投影均闭，故 $T_j$ 开。若 $x\in T_j$，则有 $A_x\subseteq J_j$、$B_x\cap\overline{K_j}=\varnothing$。上一段的逐点选择保证 $(T_j)$ 是可数开覆盖。

由可数仿紧性取局部有限开细化，为每个成员选择包含它的某个 $T_j$。将选择同一 $T_j$ 的细化成员取并，得到可数开覆盖 $(W_j)$，每个 $W_j\subseteq T_j$。它仍局部有限，因为任一点邻域只遇到原细化中的有限个成员，故只遇到有限个分组后的并。利用引理150.2 后的构造得到权重 $\varphi_j$。另一方面对每个 $j$，在区间 $I$ 中利用正规性与 $\overline{J_j}\subseteq K_j$，选择连续函数 $h_j:I\to[0,1]$，在 $\overline{J_j}$ 上为零、在 $I\setminus K_j$ 上为1。

现在定义
$$
H(x,t)=\sum_{j\ge1}\varphi_j(x)h_j(t).
$$
局部只有有限个非零权重，所以在积空间上是局部有限的连续函数和，因而连续。又所有权重非负且和为1，故 $0\le H\le1$。若 $(x,t)\in A$ 且 $\varphi_j(x)>0$，则 $x\in W_j\subseteq T_j$，于是 $t\in A_x\subseteq J_j$，故 $h_j(t)=0$。由此 $H|_A=0$。若 $(x,t)\in B$ 且 $\varphi_j(x)>0$，则 $t\notin\overline{K_j}$，特别 $t\notin K_j$，故 $h_j(t)=1$，从而 $H|_B=1$。因此 $H^{-1}([0,1/3))$ 和 $H^{-1}((2/3,1])$（区间值域的相对开集）是不交开邻域，分别包含 $A,B$。积空间也是 $T_1$，正规性成立。$\square$

## 150.4 必要性：利用趋向零的区间高度

**定理150.4。** 若 $X\times[0,1]$ 正规 $T_1$，则 $X$ 正规且可数仿紧。

**证明。** 闭子空间 $X\times\{0\}$ 同胚于 $X$，故 $X$ 正规 $T_1$。为了验证定理150.1 的第三条，给递减闭集列 $F_n$ 且交为空，定义积中的集合
$$
A=\bigcup_{n\ge1} F_n\times\{1/n\},\qquad
B=X\times\{0\}.
$$
$B$ 闭且与 $A$ 不交。证明 $A$ 闭：对高度 $t>0$，若 $t$ 不是任何 $1/n$，可选高度邻域避开这些离散于 $(0,1]$ 内的点；若 $t=1/n$ 且 $(x,t)\notin A$，就用 $X\setminus F_n$ 与只含该高度的高度邻域组成开矩形避开 $A$。对高度 $0$ 上的任意点 $(x,0)$，因全交为空，选 $N$ 使 $x\notin F_N$。邻域 $(X\setminus F_N)\times[0,1/N)$ 避开 $A$，因为落在该高度范围的 $1/n$ 均要求 $n>N$，而此时 $F_n\subseteq F_N$。这证明 $A$ 闭。

正规性给不交开集 $O,Q$，分别包含 $A,B$。定义
$$
G_n=\bigcup_{k\ge n}\{x\in X:(x,1/k)\in O\}.
$$
每个截面开，故 $G_n$ 开；这列集合递减，并因 $F_n\times\{1/n\}\subseteq O$ 而包含 $F_n$。对于任意 $x\in X$，由于 $(x,0)\in Q$，存在开邻域 $D$ 含 $x$ 与 $\varepsilon>0$ 使 $D\times[0,\varepsilon)\subseteq Q$（可将 $\varepsilon$ 取小于1）。选 $N$ 使 $1/N<\varepsilon$，则对所有 $k\ge N$，$D\times\{1/k\}$ 与 $O$ 不交，故 $D\cap G_N=\varnothing$。所以 $x\notin\overline{G_N}$。任意 $x$ 都如此，得全部闭包交为空，定理150.1 给可数仿紧性。$\square$

定理150.3 和150.4 合称闭区间积的正规性判据（通常称 Dowker 判据）：对正规 $T_1$ 空间，$X\times[0,1]$ 正规恰等价于 $X$ 可数仿紧。它明确区分了原空间的闭集分离能力和可数覆盖的统一缩小能力。

## 习题

<div data-mb-exercise="ch150-ex01">

**150.1** 证明每个紧空间都是可数仿紧的，并解释若一个空间只有可数紧性（每个可数开覆盖有有限子覆盖），同一证明是否仍然适用。

</div>

<div data-mb-exercise="ch150-ex02">

**150.2** 在通常实线上令 $F_n=[n,\infty)$（$n\ge1$），显式构造定理150.1 第三条所需的开集列，再给对应的递增闭集列 $P_n$。

</div>

<div data-mb-exercise="ch150-ex03">

**150.3** 给定正规空间中可数局部有限开覆盖 $(W_j)$，说明为什么把相同编号的一组局部有限开集取并仍可保持局部有限，并验证引理150.2 后归一化权重在每个点都定义良好。

</div>

<div data-mb-exercise="ch150-ex04">

**150.4** 对 $X=\mathbb R$ 及上一题150.2中的递减闭集，写出积空间中定理150.4 使用的闭集 $A$，直接证明它没有高度零上的闭包点。

</div>

<div data-mb-exercise="ch150-ex05">

**150.5** 若正规可数仿紧空间 $X$ 与 $[0,1]$ 的积正规，证明对其任意闭子集 $L\subseteq[0,1]$，$X\times L$ 也正规，并指出这对 Cantor 集的适用性。

</div>
