# 第四章　解析分离与 Souslin 定理

设 $X=\mathbb N^{\mathbb N}$。要判断一个序列是不是「从某一项起全为零」，只需找到起点并检查余下的坐标。把「零」换成「一」，便得到另一类序列。这两类各自稠密：任何有限前缀之后都可以接全零，也可以接全一。但它们不相交，因此有一个 Borel 集能收下前一类、排除后一类，例如前一类本身。开集却做不到：任何非空开集都含有后一类的点。

上一章允许用任意闭关系作见证，得到严格大于 Borel 集的解析集。现在问：如果两类解析集不相交，是否总能用 Borel 集区分它们？答案是肯定的，即使两类各自都不是 Borel 集。

## 4.1 从每一对的分离得到整体的分离

**定义 4.1（Borel 分离）。** 对 $A,B\subseteq X$，若有 Borel 集 $H\subseteq X$ 满足 $A\subseteq H$ 且 $H\cap B=\varnothing$，就称 $A,B$ 可 Borel 分离，称 $H$ 为从 $B$ 分离 $A$ 的集合。这个关系是对称的，因为取补可把方向反过来；但写具体分离集时，需说清它包含哪一方。

**引理 4.2（可数分解下的分离）。** 设 $A=\bigcup_{i\in I} A_i$、$B=\bigcup_{j\in J}B_j$，两个指标集至多可数。若对每个 $(i,j)\in I\times J$，$A_i,B_j$ 都可 Borel 分离，则 $A,B$ 可 Borel 分离。

**证明。** 对每一对取一个 Borel 集 $H_{ij}$，使 $A_i\subseteq H_{ij}$ 且 $H_{ij}\cap B_j=\varnothing$。对固定的 $i$，集合 $H_i=\bigcap_{j\in J}H_{ij}$ 仍包含 $A_i$，并排除每个 $B_j$：$B_j$ 中的点不在第 $j$ 个因子里。再取
$$
H=\bigcup_{i\in I}H_i=\bigcup_{i\in I}\bigcap_{j\in J}H_{ij}.
$$
它包含 $A$，且与 $B$ 不交。由 Borel 集对可数并及交的封闭性，$H$ 是 Borel 集。空交约定为 $X$，空并约定为 $\varnothing$，所以某一方分解为空时结论也成立。这里同第三章一样，在经典集合论中作可数个选择。$\square$

这个引理也能反过来用：如果整体不可分离，那么至少有一对分块不可分离。只在第一边取并时，找一块仍不能与第二边分离就够了；两边都分块时，必须挑一对。

## 4.2 前缀、见证与共同极限

**定理 4.3（Lusin 解析分离定理，Baire 空间情形）。** 对任意两个不相交的解析集 $A,B\subseteq X$，存在 Borel 集 $H$ 使 $A\subseteq H\subseteq X\setminus B$。

**证明。** 取闭集 $C,D\subseteq X\times X$，使其第一坐标投影分别为 $A,B$。对有限串 $s,t,u$ 定义
$$
A_{s,t}=\pi_1\bigl(C\cap([s]\times[t])\bigr),
\qquad
B_{s,u}=\pi_1\bigl(D\cap([s]\times[u])\bigr),
$$
其中 $[s]$ 为所有以 $s$ 开头的序列组成的柱集。用 $s^\frown k$ 表示在有限串 $s$ 末尾添一项 $k$。由每个序列都有唯一的下一项，
$$
A_{s,t}=\bigcup_{k,\ell\in\mathbb N} A_{s^\frown k,t^\frown \ell},
\qquad
B_{s,u}=\bigcup_{k,m\in\mathbb N} B_{s^\frown k,u^\frown m}.
$$

反设 $A,B$ 不可 Borel 分离。由空串开始，归纳构造长度都是 $n$ 的 $s_n,t_n,u_n$，使 $A_{s_n,t_n}$ 与 $B_{s_n,u_n}$ 不可分离。在第 $n$ 步，对两边按上述式子分解。引理 4.2 保证有一对不可分离的后继。两边若为 $s_n$ 接上不同的坐标值，第一边所在的柱集就是一个开闭分离集，矛盾。因此这对后继在第一坐标接上相同的值；它给出 $s_{n+1},t_{n+1},u_{n+1}$。可以事先固定三元组 $(k,\ell,m)$ 的自然数编号，在每一步取合格的最小编号。基例是空串对应原来的 $A,B$。

令 $x,y,z$ 分别由三列相互延长的前缀确定。每对不可分离的分块都非空，否则 $\varnothing$ 或 $X$ 能分离它们。因此对每个 $n$，
$$
C\cap([s_n]\times[t_n])\ne\varnothing,
\qquad
D\cap([s_n]\times[u_n])\ne\varnothing.
$$
这些柱集矩形分别构成 $(x,y)$ 与 $(x,z)$ 的邻域基。若 $(x,y)\notin C$，闭性给出一个避开 $C$ 的邻域，其中包含某一级的矩形，与上式矛盾；对 $D$ 同理。所以 $(x,y)\in C$、$(x,z)\in D$。于是 $x\in A\cap B$，与不交假设矛盾。$\square$

只缩小 $x$ 的前缀不够，因为两边的见证可以随层数改变，甚至连首项都稳定不下来。证明的关键是同时固定两个见证的前缀，但让两个见证共用同一个 $x$。前缀长度不断增长，闭性才把两个见证送回各自的闭关系。定理只保证存在 Borel 分离集，不保证它是开集或闭集。

## 4.3 同时有正反两类见证

**定理 4.4（Souslin 定理，Baire 空间情形）。** 集合 $A\subseteq X$ 是 Borel 集，当且仅当 $A$ 与 $X\setminus A$ 都解析。

**证明。** 正向是推论 3.3。反向用定理 4.3 分离两个解析集 $A$ 与 $X\setminus A$，得到 Borel 集 $H$ 满足
$$
A\subseteq H\subseteq X\setminus(X\setminus A)=A.
$$
于是 $H=A$。这里要求两边恰好互补；若它们只是不交，分离集可以在两者都未覆盖的区域作别的取舍。$\square$

对 $X^d$（正整数 $d$）也成立同样的定理。把 $d$ 个序列按坐标交错可得到同胚 $X^d\to X$；两个方向都只需读有限个坐标即可确定任意给定的输出前缀。Borel 性沿同胚在两个方向保持，而闭投影见证可对底空间用该同胚搬运，故解析性也保持。这同时把定理 4.3 推广到 $X^d$。

**推论 4.5（可数族的分离）。** 设 $(A_n)_{n\in\mathbb N}$ 为两两不交的解析子集。存在两两不交的 Borel 集 $(H_n)_{n\in\mathbb N}$ 使每个 $A_n\subseteq H_n$；不要求 $(A_n)$ 覆盖 $X$。

**证明。** 对每个 $n$，集合 $B_n=\bigcup_{m\ne n}A_m$ 解析（命题 3.2），且与 $A_n$ 不交。由定理 4.3 取 Borel 集 $D_n$，包含 $A_n$ 且与 $B_n$ 不交。设
$$
H_n=D_n\setminus\bigcup_{m<n}D_m.
$$
若 $m<n$，$H_n$ 与 $D_m$ 不交，故也与 $H_m$ 不交。由于原来的 $A_n$ 不进入任何一个 $D_m$（$m\ne n$），删掉这些交叠时不会删去 $A_n$。$\square$

**例题 4.6（奇偶分类）。** 令 $A$ 为恰有有限多个非零坐标且非零坐标数为偶数的序列组成的集合，令 $B$ 对应奇数。每个有限前缀后面都可全填零，也可以先添一个非零项再全填零；这两个续写的非零坐标数奇偶相反。因此两类都稠密。每类至多可数：所有有限前缀组成可数集，每个最终全零序列都由某个前缀再补零得到。故 $A,B$ 是 $F_\sigma$ 集，$H=A$ 是分离集。不存在开分离集，因为非空开集必遇到 $B$；也不存在闭分离集，因为任何包含稠密集 $A$ 的闭集都是 $X$。

分离集不必等于所区分的那一类。下一章只要求它在某个映射的像中辨认原像坐标，再通过图像条件检查所得坐标是否确实对应一个原像。更一般的 Polish 空间版本可见 [Anush Tserunyan, *Introduction to Descriptive Set Theory*，第 13.C 节](https://www.math.mcgill.ca/atserunyan/Teaching_notes/dst_lectures.pdf#page=49)。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 设两个可数分解中的每对 $(A_i,B_j)$ 都有 $F_\sigma$ 分离集。证明由引理 4.2 显式构造的 $H$ 属于 $\Sigma^0_4(X)$。若两边都只有有限块，再给出 $F_\sigma$ 分离集。无需证明层级估计最佳。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 证明开头两类（最终全零、最终全一）没有开分离集或闭分离集。给出一个包含前者、排除后者的 $F_\sigma$ 集，再给出一个 $G_\delta$ 集；要求后一种严格大于前者。构造一个点，说明两个分离集不相同。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 设 $E$ 是可数个两两不交的解析集 $A_n$ 的并。证明 $E$ 为 Borel 集当且仅当每个 $A_n$ 为 Borel 集。若只知道 $E$ 解析，构造一个反例，说明各块不一定 Borel。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 设 $f:X\to X$ 是任意映射，且对每个柱集 $[s]$，集合 $f^{-1}([s])$ 与 $f^{-1}(X\setminus[s])$ 都解析。证明 $f$ 为 Borel 可测。进一步证明，只要已知每个 $f^{-1}([s])$ 解析，就不需要单独假设补集的原像解析。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 能否把定理 4.3 改为分离一个解析集与一个不交的余解析集？用第三章的反例证明你的判断。再用单点集的例子说明，引理 4.2 也不能把「至多可数」直接改成「任意」。

</div>
