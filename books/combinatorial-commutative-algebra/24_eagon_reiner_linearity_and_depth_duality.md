# 第二十四章　用对偶的局部链接判定线性分解

一个理想由同次数的单项式生成，并不保证它们之间的关系也只多用一次。有哪些关系会比预期更晚出现？第七章已用取补集把 Betti 数换到另一张复形的链接上；第十章又用同样的链接检测深度。把两份公式放在一起，就能精确定位第一次局部上同调怎样变成最晚的代数关系。本章建立这条对应，再用连通图和在一点相接的两张三角形检验：有时整个复形没有洞，真正坏掉的只是一个点的链接。

## 24.1　链接的次数如何变成分解的次数

设 $V$ 有 $n\ge1$ 个标签，$\Delta$ 含空面、不是全单纯形（允许有幽灵标签）。令 $S=\mathbb k[x_v:v\in V]$，$R=\mathbb k[\Delta]$，$J=I_{\Delta^\vee}$。对 $W\subseteq V$ 记 $\chi_W$ 为其平方自由多次数，记 $\beta_{i,a}(J)=\dim_{\mathbb k}\operatorname{Tor}_i^S(J,\mathbb k)_a$。若改用通常总次数，写 $\beta_{i,j}(J)$。

**命题 24.1。** 对 $W\ne\varnothing$、$i\ge0$，令 $F=V\setminus W$。则有
$$
\beta_{i,\chi_W}(J)
=\dim_{\mathbb k}\widetilde H^{\,i-1}(\operatorname{lk}_{\Delta}F;\mathbb k).
\tag{24.1}
$$
若 $F$ 不是面，按第七章约定右边用空族，群为零；若 $F$ 是极大面，链接只有空面，恰在 $-1$ 次有一维群。

**证明。** $J$ 的极小生成元由 $\Delta$ 的极大面的补集给出，全都具有正次数。对短正合列 $0\to J\to S\to S/J\to0$ 取 $\operatorname{Tor}$，在非零多次数上得到
$$
\operatorname{Tor}_i^S(J,\mathbb k)_a
\cong\operatorname{Tor}_{i+1}^S(S/J,\mathbb k)_a
\qquad(a\ne0).
$$
当 $i\ge1$ 时两旁的自由模高次 $\operatorname{Tor}$ 为零；当 $i=0$ 时还需用 $\operatorname{Tor}_0^S(S,\mathbb k)=\mathbb k$ 只在多次数零非零。将[第七章推论 7.7](07_alexander_duality_and_squarefree_ideals.md)用于 $S/J=\mathbb k[\Delta^\vee]$，并用双重取补回到 $\Delta$，得次数 $(i+1)-2=i-1$。在多次数零没有 $J$ 的 Betti 数；其余非平方自由次数已由[第五章 Hochster 公式](05_hochster_formula_and_induced_cohomology.md)排除。$\square$

这一步必须区分商环和理想：例如极大面只提供 $-1$ 次链接群，而它应给理想的第零步生成元，不是第一条关系。

## 24.2　同一个链接同时计算深度和正则度

记 $d=\max_{F\in\Delta}|F|$，$p=\operatorname{depth}R_{\mathfrak m}$，其中 $\mathfrak m$ 是齐次极大理想。记 $\operatorname{reg}J=\max\{j-i:\beta_{i,j}(J)\ne0\}$。因 $\Delta$ 非全单纯形，$J$ 是非零真理想，所以这个最大值不是空集的最大值。

**定理 24.2（深度与对偶正则度）。** 有
$$
\operatorname{reg} I_{\Delta^\vee}=n-\operatorname{depth}\mathbb k[\Delta]_{\mathfrak m}.
\tag{24.2}
$$
且 $I_{\Delta^\vee}$ 有线性分解，当且仅当 $R_{\mathfrak m}$ 是 Cohen–Macaulay；在线性情形中分解从次数 $n-d$ 开始。

**证明。** [第十章的局部上同调计算](10_cech_local_cohomology_and_reisner.md)给 $p=\min\{|F|+q+1:F\in\Delta,\ \widetilde H^q(\operatorname{lk}_\Delta F;\mathbb k)\ne0\}$。集合非空，因为极大面提供 $q=-1$；取最小等价于取第一个非零局部上同调次数。另一方面，每个这样的 $F,q$ 由 (24.1) 正好给一份非零理想 Betti 数，其中 $W=V\setminus F$、$i=q+1$。由于 $\Delta$ 不含全标签集 $V$，这里总有 $W\ne\varnothing$；又 $q\ge-1$，所以 $i\ge0$。对这份 Betti 数，其总次数减同调次数为
$$
|W|-i=n-(|F|+q+1).
$$
两边分别取最大和最小就得 (24.2)。

理想最小生成次数是 $r=n-d$，由最大面取补集得到。在 Koszul 复形的第 $i$ 步，若总次数 $j<r+i$，系数项在 $J$ 的次数 $j-i<r$，所以为零。故可出现的 Betti 数全部满足 $j-i\ge r$。若 $p=d$，(24.2) 又给 $j-i\le r$，于是全部落在同一条 $j=r+i$ 的线上，正是 $r$-线性分解。反过来，线性分解只能从最小生成次数 $r$ 开始，故正则度为 $r$，迫使 $p=d$。$\square$

后一条是 [Eagon 与 Reiner 的原定理](https://www-users.cse.umn.edu/~reiner/REU/REU2019notes/EagonReiner.pdf)。这里在已证的两份链接公式上比较次数，不另假设壳化或移位。

## 24.3　图的全表与坏掉的一条链接

若 $\Delta$ 是由 $n\ge3$ 个实际顶点、$e$ 条边组成的纯图，记连通分量数为 $c$，顶点度数为 $d_v$。极大面均为边，故 $J$ 的生成元都在次数 $n-2$，数量 $e$。对顶点 $v$，其链接是 $d_v$ 个孤立点，所以 $\beta_{1,\chi_{V\setminus\{v\}}}=d_v-1$。空面的链接是整图，其约化零次上同调维数 $c-1$，一次上同调维数 $e-n+c$（树边的边界矩阵秩为 $n-c$，每条剩边闭合一条圈）。因此全部可能非零的总次数 Betti 数为
$$
\beta_{0,n-2}=e,\quad
\beta_{1,n-1}=2e-n,\quad
\beta_{1,n}=c-1,\quad
\beta_{2,n}=e-n+c.
\tag{24.3}
$$
它线性恰当且仅当 $c=1$。圈只增加最后一项，该项仍在正确的线上；不连通才产生一条晚到的第一关系。

再看标签集 $[5]$ 上两个三角面 $123$、$145$。整座复形是顶点 $1$ 上的锥，不会给非零约化上同调；但 $1$ 的链接是两条孤立于彼此的边 $23$、$45$，其约化零次群一维。代入 (24.1) 得 $\beta_{1,\chi_{\{2,3,4,5\}}}(J)=1$。实际 $J=(x_4x_5,x_2x_3)$ 的唯一极小关系正发生在这四个变量齐备的次数。二次生成、本应三次出现的关系被推到四次，这是一个可以直接在图形上指出坏链接的非线性见证。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 对 $n\ge2$ 个标签上全单纯形的边界 $\Delta$，写出 $J$。用 (24.1) 计算所有多次数及总次数的 Betti 数，并与 Koszul 分解核对。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 在本章两三角面 $123,145$ 的例子中，计算 $\operatorname{reg}J$ 和 $\operatorname{depth} R_{\mathfrak m}$，并在链接中分别指出最早的局部上同调和晚到的极小关系。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 以四边形的边为极大面，写出对偶理想的生成元、所有非零的标准分次 Betti 数、深度和正则度。解释为什么一维圈不妨碍线性。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 比较四顶点路径和由两条不相交边组成的复形。各写出其对偶理想的所有非零标准分次 Betti 数，并指出哪一个出现非线性的关系。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 在 $[4]$ 上令 $\Delta$ 的极大面为 $123$、$4$。从极大面的补集得到理想并算其 Betti 数，核对 (24.2)，同时指出最小生成次数为何不等于线性分解的判据右侧正则度。

</div>
