# 第二章　分裂、收割与交错区间

把一个无限集合的元素按大小排好，取交替的那些元素，就能把它分成两个无限部分。难点是让同一个选择同时分裂许多不同的无限集。本章用每个集合的下一点函数描述这种要求。若一个函数最终压住所有这些下一点函数，就可以用它决定一串半开区间，使每个集合遇到除有限个以外的所有区间。交替选入区间后，就能同时分裂整族集合。

## 2.1 分裂与收割是两个量词方向

记 $[\omega]^\omega$ 为 $\omega$ 的全部无限子集。若 $S\subseteq\omega$，$A\in[\omega]^\omega$，并且 $A\cap S$ 与 $A\setminus S$ 都无限，就称 $S$ **分裂** $A$。定义
$$
\begin{aligned}
\mathfrak s
 &= \min\bigl\{|\mathcal S|:\mathcal S\subseteq\mathcal P(\omega),
        \ \forall A\in[\omega]^\omega\ \exists S\in\mathcal S
          \ (S\text{ 分裂 }A)\bigr\},\\
\mathfrak r
 &= \min\bigl\{|\mathcal R|:\mathcal R\subseteq[\omega]^\omega,
        \ \forall S\subseteq\omega\ \exists A\in\mathcal R
          \ (S\text{ 无法分裂 }A)\bigr\}.
\end{aligned}
\tag{2.1}
$$
$\mathcal S$ 称为分裂族，相应基数 $\mathfrak s$ 称为**分裂数**。$\mathcal R$ 称为收割族，相应基数 $\mathfrak r$ 称为**收割数**。收割族的条件等价于没有一个 $S$ 能同时分裂其中每个成员。这里检查的 $S$ 可以是 $\omega$ 的任意子集。有限集和余有限集分裂不了任何无限 $A$，但这种取值也包含在量词范围内。

这两个最小值都存在。任给无限集合 $A=\{a_0<a_1<\cdots\}$，取 $S=\{a_{2j}:j\in\omega\}$ 就能分裂它，因此 $\mathcal P(\omega)$ 是分裂族。另一方面，任给 $S\subseteq\omega$，$S$ 和 $\omega\setminus S$ 至少有一侧是无限集，取该侧作为 $A$ 即知 $S$ 不能分裂 $A$。因此全体 $[\omega]^\omega$ 是一个收割族。特别地 $\mathfrak s,\mathfrak r\le\mathfrak c$。

**命题 2.1。** 分裂族不可数，即 $\aleph_1\le\mathfrak s$。

**证明。** 对一族可数的候选分裂集 $(S_n)_{n\in\omega}$，令 $B_0=\omega$。在 $B_n\cap S_n$ 与 $B_n\setminus S_n$ 中至少有一个无限，选取无限的那一侧为 $B_{n+1}$。得到一列递降的无限集。递归选严格递增的 $a_n\in B_{n+1}$，令 $A=\{a_n:n\in\omega\}$。固定 $i$ 时，对每个 $n\ge i$ 都有 $a_n\in B_{n+1}\subseteq B_{i+1}$。而 $B_{i+1}$ 全在 $S_i$ 的同一侧。因此 $A$ 除有限个点外也在这一侧，$S_i$ 不分裂 $A$。由于 $i$ 任意，原候选族不能分裂所有无限集。有限非空族可重复列举，空族已经不能分裂任何无限集。$\square$

## 2.2 从下一点函数造出共同分裂集

对无限集 $A\subseteq\omega$ 定义
$$
u_A(n)=\min\{a\in A:a\ge n\}.
$$
由于 $\omega$ 中有界的集合有限，每个 $n$ 都有这样的 $a$。若 $n$ 本身属于 $A$，这里允许 $u_A(n)=n$。

**引理 2.2（交错区间）。** 给定任意 $g\in\omega^\omega$，令 $t_0=0$、$t_{k+1}=1+\max\{t_k,g(t_k)\}$，并置
$$
S_g=\bigcup_{k\text{ 为偶数}}[t_k,t_{k+1}),\qquad
[t_k,t_{k+1})=\{n\in\omega:t_k\le n<t_{k+1}\}.
\tag{2.2}
$$
若 $u_A\le^*g$，则 $S_g$ 分裂 $A$。

**证明。** 递推式使 $t_{k+1}>t_k$，因此 $t_k\ge k$，区间两两不交且覆盖 $\omega$。当 $k$ 足够大时，$t_k$ 已达到 $u_A\le^*g$ 所需的阈值。这时
$$
t_k\le u_A(t_k)\le g(t_k)<t_{k+1}.
\tag{2.3}
$$
其中中间是不严格的最终比较，最后一个不等式来自递推式的加一。故 $A$ 在每个足够晚的半开区间里都有一个点 $u_A(t_k)$，包括所有足够晚的偶数区间和所有足够晚的奇数区间。区间两两不交，所以两类各自提供无限多个不同的点。一类属于 $S_g$，另一类属于其补集，结论成立。$\square$

**例 2.3（每两个整数为一段）。** 取 $g(n)=n+1$，则 $t_{k+1}=t_k+2$，所以 $t_k=2k$。$S_g$ 是模 $4$ 余 $0$ 或 $1$ 的整数。全体偶数的下一点和全体奇数的下一点都至多是 $n+1$，故 $S_g$ 同时分裂这两个集合。它不分裂 $4\omega$，因为 $4\omega\subseteq S_g$。后一个集合的下一点函数在每个 $4j+1$ 处取值 $4j+4$，因而没有被 $g$ 最终支配。

## 2.3 同一构造给出的两个基数不等式

**定理 2.4。** 对[第一章](01_eventual_domination_and_bounding.md)的 $\mathfrak b,\mathfrak d$ 与式 (2.1) 的 $\mathfrak s,\mathfrak r$，有
$$
\mathfrak s\le\mathfrak d,\qquad \mathfrak b\le\mathfrak r .
\tag{2.4}
$$

**证明。** 取一个大小为 $\mathfrak d$ 的支配族 $\mathcal D$。每个 $g\in\mathcal D$ 都用式 (2.2) 给出一个 $S_g$，因此得族 $\{S_g:g\in\mathcal D\}$，大小至多为 $\mathfrak d$。任给 $A\in[\omega]^\omega$，因为 $\mathcal D$ 是支配族，存在 $g\in\mathcal D$ 满足 $u_A\le^*g$。引理 2.2 给出 $S_g$ 分裂 $A$。这就是分裂族要求的量词顺序，从而 $\mathfrak s\le\mathfrak d$。

再取任意 $\mathcal R\subseteq[\omega]^\omega$，假设 $|\mathcal R|<\mathfrak b$。下一点函数族 $\{u_A:A\in\mathcal R\}$ 大小小于 $\mathfrak b$，所以存在单个 $g$ 最终支配所有这些函数。对每个 $A\in\mathcal R$，同一个 $S_g$ 由引理 2.2 分裂它。因此 $\mathcal R$ 不是收割族。任一收割族的大小便至少为 $\mathfrak b$，即 $\mathfrak b\le\mathfrak r$。$\square$

第一项不等式中，比较函数 $g$ 可以随待分裂的 $A$ 变化，所以得到的是一个分裂族。第二项通过小于 $\mathfrak b$ 的假设给整族找到同一个 $g$，因而得到一个同时分裂全部成员的集合。这两个结论都来自式 (2.3) 的同一个区间估计。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 设 $A,A'\subseteq\omega$ 都无限，且 $A,A'$ 的对称差有限。又设 $S,S'\subseteq\omega$ 的对称差有限。证明 $S$ 分裂 $A$ 当且仅当 $S'$ 分裂 $A'$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 对 $g(n)=2n+1$，计算引理 2.2 中的 $t_k$。令 $A=\{2^j:j\in\omega\}$，证明 $u_A\le^*g$，从而这一交错区间构造会分裂由 $2$ 的全部非负整数幂组成的无限集。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 直接证明任一可数族 $(A_i)_{i\in\omega}$ 的无限集都可被一个 $S$ 同时分裂。可在第 $n$ 阶段为每个 $i\le n$ 选两个未使用的不同点，一个进入 $S$，另一个留在其补集。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 如果把引理 2.2 的终点误写成 $t_{k+1}'=\max\{t_k'+1,g(t_k')\}$，仍令 $t_0'=0$，可能漏掉恰在终点的下一点。取 $A=2\omega$、$g=u_A$，计算这些 $t_k'$ 及错用递推得到的交错集合，并检验它是否分裂 $A$。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 在额外假设 $\mathfrak c=\aleph_1$ 下，分别求 $\mathfrak b,\mathfrak d,\mathfrak s,\mathfrak r$。写出对每个基数所用的上下界。

</div>
