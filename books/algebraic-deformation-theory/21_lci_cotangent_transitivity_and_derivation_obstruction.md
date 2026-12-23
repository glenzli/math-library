# 第二十一章　两层完全交之间：一个导子为什么过不了方程

底代数和总代数都可以光滑，底上的一个导子却不一定能沿给定态射延伸。例如将参数 $t$ 写成 $y^2$ 后，若想沿 $\partial_t$ 移动，就需要一个能被 $2y$ 乘成一的 $y$ 方向；过临界点时没有这样的方向。两层方程的余切复形把这个失败放在一个明确的余核中。我们把两层 Jacobian 写成分块矩阵，证明连接映射不依赖选用哪条多项式提升，并用一个非正则例子说明这条短正合列不能无条件使用。

## 21.1　两套方程怎样组合而不丢关系

设 $R$ 为交换环，$P=R[x_1,\ldots,x_n]$。取 $P$ 上的正则序列 $f_1,\ldots,f_r$，令 $A=P/(f)$；在 $A[y_1,\ldots,y_m]$ 中再取正则序列 $g_1,\ldots,g_s$，令 $B=A[y]/(g)$。空序列允许，所以也可让第一步本身就是多项式环。将每个 $g_j$ 抬成 $\widetilde g_j\in P[y]$。因增添多项式变量保持逐步乘 $f_i$ 的单射，且按定义后续 $g_j$ 在先取 $f$ 的商上仍是正则序列，所以
$$
B=P[y]/(f_1,\ldots,f_r,\widetilde g_1,\ldots,\widetilde g_s)
$$
也由拼接所得的正则序列给出呈示。

当理想 $I=(h_1,\ldots,h_\ell)$ 由正则序列生成时，$I/I^2$ 以 $[h_i]$ 为 $P/I$ 的自由基。为见独立性，若 $\sum_i a_i h_i\in I^2$，可从每个 $a_i$ 减去一个属于 $I$ 的元素，使总和成为零。正则序列的 Koszul 复形在正次无同调：逐项添 $h_i$，复形是旧复形上乘 $h_i$ 的锥，长正合列用乘 $h_i$ 在上一步的零次商上单射作归纳。于是原关系的系数向量来自 Koszul 二次微分，由 $h_u e_v-h_v e_u$ 生成，每项系数都落在 $I$ 内。这给所需独立性。参见 [Stacks Project，Koszul 正则序列](https://stacks.math.columbia.edu/tag/062D)。

记 $C_{A/R},C_{B/R},C_{B/A}$ 为[上章](20_square_zero_extensions_and_naive_cotangent_complex.md)的两项余切复形，使用以上呈示，不先忘掉方程。它们有一条逐次分裂的短正合列
$$
0\longrightarrow C_{A/R}\otimes_A B
\longrightarrow C_{B/R}
\longrightarrow C_{B/A}
\longrightarrow0.
\tag{21.1}
$$
证明可以直接看基：次数 $-1$ 里第一次包含取方程 $f$ 的各基向量，商取 $\widetilde g$ 对应于 $g$ 的各基向量；次数零里包含取 $dx$，商取 $dy$。微分把 $f$ 的基向量送到仅含 $dx$ 的 $df$，把 $\widetilde g$ 送到含 $dx,dy$ 两部分的 $d\widetilde g$；取商后恰为相对 $A$ 的 $dg$。以上各部分在相应次数都是自由模，所以短列确实逐次分裂，但 $d\widetilde g$ 的 $dx$ 部分一般使它不作为复形分裂。

## 21.2　连接映射就是把底导子代入新方程

给任意 $B$-模 $M$。按上章用 $\operatorname{Hom}_B(-,M)$ 对偶后，(21.1) 因逐次分裂而得到反向的短正合列。角标仍按 $T^0=\operatorname{Der}$ 与 $T^1$ 为对应余核。记 $J_f$ 为 $\partial_x f$ 在 $B$ 中的矩阵，$J_x,J_y$ 分别为 $\partial_x\widetilde g,\partial_y\widetilde g$ 在 $B$ 中的矩阵；矩阵在 $M$ 值列向量上作用。总代数的对偶微分是
$$
(u,w)\longmapsto (J_f u,\ J_x u+J_y w).
\tag{21.2}
$$
于是普通上同调长正合列在这里化为
$$
\begin{aligned}
0&\longrightarrow T^0(B/A;M)\longrightarrow T^0(B/R;M)
\longrightarrow T^0(A/R;M)\\
&\xrightarrow{\ \partial\ }T^1(B/A;M)
\longrightarrow T^1(B/R;M)\longrightarrow T^1(A/R;M)
\longrightarrow0 .
\end{aligned}
\tag{21.3}
$$
其中 $T^i(A/R;M)$ 把 $M$ 沿 $A\to B$ 视为 $A$-模；Hom 的张量伴随把它等同于 $C_{A/R}\otimes_A B$ 的对偶同调。

**定理 21.1（延伸障碍）。** 给一个 $R$-导子 $\delta:A\to M$，令 $u$ 为它在 $x_j$ 的像上的取值列。则
$$
\partial(\delta)=[J_xu]\in M^s/J_yM^m.
\tag{21.4}
$$
这个类为零，恰当 $\delta$ 能延伸为某个 $R$-导子 $B\to M$。若能延伸，延伸的全体是相对导子 $\operatorname{Der}_A(B,M)$ 的一个仿射陪集。

**证明。** 取连接映射的标准构造：$J_fu=0$，将 $u$ 提升成 $(u,0)$，微分为 $(0,J_xu)$，所以相对余核的类就是 (21.4)。换另一组 $\widetilde g$，差写为 $Hf$。模掉 $B$ 中已为零的 $f$ 后，$x$ 方向的矩阵改为 $J_x+HJ_f$，$y$ 方向不变，故 (21.4) 不变。直接延伸时，只需指定 $w$ 为各 $y_j$ 上的导子值，旧关系已被杀掉，新关系要求 $J_xu+J_yw=0$。这在且仅在相对余核中的类为零时有解。两组解之差正是 $J_y$ 的核，即相对导子。$\square$

## 21.3　光滑的两个代数，中间仍可能有障碍

令 $k$ 为特征不为二的域，$A=k[t]$，$B=A[y]/(y^2-t)\simeq k[y]$，系数 $M=B$。$A$ 和 $B$ 对 $k$ 都是多项式代数，所以绝对的 $T^1$ 均为零；但相对 $T^1(B/A;B)$ 是 $B/(2y)B\simeq k$。底上的导子 $u=\delta(t)$ 通过连接映射送到 $[-u]$。因此，$\partial_t$ 的障碍为非零的 $[-1]$，不能延伸到 $B$；若将 $y$ 局部化为单位，取 $\delta(y)=1/(2y)$ 即能延伸。障碍来自所给态射在这个点的相对行为，不是任何一个绝对代数自身不光滑。

(21.1)–(21.3) 是**在这里的两套正则序列呈示下**得到的。对一般代数，朴素余切复形只截取低阶信息，不能用它无条件拼出这个短正合列，也不能据这两项证明高阶形变无障碍。更广的余切传递与局部完全交模型见 [Stacks Project，局部完全交的余切复形](https://stacks.math.columbia.edu/tag/08SH)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 令 $A=k[t]$、$B=A[y]/(y^3-t)$、$M=B$。分别在特征三与非特征三时计算 $T^1(B/A;B)$ 和连接映射。找出能延伸的 $u=\delta(t)$ 的全部取值，并指出两种情形下绝对的 $T^1(B/k;B)$。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 假设 $\operatorname{char}k\ne2$，令 $A=k[t]/(t^2)$、$B=A[y]/(y^2-t)\simeq k[y]/(y^4)$、$M=B$。计算三种 $T^1$ 与连接映射，并用方程基说明 $T^1(B/A;B)$ 到 $T^1(B/k;B)$ 的具体嵌入。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 在上一题的共同多项式呈示中，用 $\widetilde g'=y^2-t+(y+1)t^2$ 替代原提升。把两次 (21.2) 的差写成余项坐标的剪切，核对连接映射保持。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 令 $A=k[x]/(x^2)$，$B=A/(x)=k$。在共同的多项式呈示下算出三个朴素余切复形，并说明 (21.1) 的第一支箭头在次数 $-1$ 已经不是单射。这里哪一个正则序列假设失败了？

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 取 $\operatorname{char}k\ne2$，$A=k[s,t]$，$B=A[u,v]/(u^2-s,v^2-t)$，$M=B$。计算两个相对障碍分量；给定 $\delta(s)=a,\delta(t)=b$，写出导子能延伸的充要条件及延伸值。

</div>
