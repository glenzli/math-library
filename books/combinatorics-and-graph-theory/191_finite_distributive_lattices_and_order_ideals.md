# 第一百九十一章　有限分配格的 Birkhoff 表示：把抽象的并与交，换成确切的下闭集合

一项任务做了以后，它的全部前置任务也应已完成。把合法的完成情况记为子集，两个合法情况的交与并仍然合法，便得到一个格。反过来，若只知道一个有限格的并、交满足分配律，能不能把它真正还原成这类「前置任务已经完成」的集合？决定答案的是格中不能再由两个更小元素拼出的那一批积木。

## 191.1 往下封闭的集合自成一个分配格

**格**是任意两点 $x,y$ 都有最大下界 $x\wedge y$ 与最小上界 $x\vee y$ 的偏序。有限非空格有最小元 $0$ 与最大元 $1$，分别为全体元素的交、并。有限格称为**分配的**，若两种运算满足
$$
 x\wedge(y\vee z)=(x\wedge y)\vee(x\wedge z),\qquad
 x\vee(y\wedge z)=(x\vee y)\wedge(x\vee z).
$$

给偏序 $P$，若 $I\subseteq P$ 且 $x\in I,\ y\le x\Rightarrow y\in I$，称 $I$ 为一个**序理想**（下闭集）。把全体序理想按包含排序，记为 $\mathcal J(P)$。任意两个理想的交和并依然下闭，因此就是它们的格交与格并。集合的交并满足分配律，故 $\mathcal J(P)$ 总是分配格。当 $P$ 只含 $a<b,a<c$ 时，合法理想为 $\varnothing,\{a\},\{a,b\},\{a,c\},\{a,b,c\}$；单独完成 $b$ 或 $c$ 都不合法。

## 191.2 分配律让不可再拼的元素具有可追踪性

若格元 $p\ne0$ 且 $p=u\vee v$ 时至少一个 $u,v$ 等于 $p$，称其**并不可约**。在任何有限格里，每个 $x$ 都等于不超过它的并不可约元的并：$0$ 用空并，遇到非零且可约的 $x$，可拆成两个严格更小的元素；对这两者归纳，有限步后只剩不可约元。

在分配格中，并不可约元还满足
$$
 p\le u\vee v\quad\Longrightarrow\quad p\le u\ \text{或}\ p\le v .
 \tag{191.1}
$$
确实，左边给 $p=p\wedge(u\vee v)=(p\wedge u)\vee(p\wedge v)$；不可约性迫使后一式某一项等于 $p$。反复应用式 (191.1)，若 $p$ 不超过一批元素的有限并，则它不超过其中某一个元素。这里用到的是分配律，不是不可约的定义本身。

## 191.3 Birkhoff 表示：格元是这些积木的一个理想

**定理。** 令 $L$ 为有限分配格，$P$ 为其并不可约元按原有次序组成的偏序。映射
$$
 \phi(x)=\{p\in P:p\le x\}
 \tag{191.2}
$$
给出 $L\cong\mathcal J(P)$。反过来，$\mathcal J(P)$ 的并不可约元正是各主理想 $\downarrow p=\{q:q\le p\}$，其偏序与 $P$ 同构。

**证明。** $\phi(x)$ 是下闭集，且 $\phi(x\wedge y)=\phi(x)\cap\phi(y)$。由式 (191.1)，$\phi(x\vee y)=\phi(x)\cup\phi(y)$。每个 $x$ 是 $\phi(x)$ 中元素的并，所以 $\phi$ 是单射。给任意理想 $I\subseteq P$，取 $x=\bigvee_{p\in I}p$，则 $I\subseteq\phi(x)$；若 $q\in\phi(x)$，由并不可约元的式 (191.1) 可找 $p\in I$ 使 $q\le p$，理想性推出 $q\in I$。$I=\varnothing$ 时取 $x=0$，像也确为空，故满射。

在理想格里，若 $\downarrow p=A\cup B$，至少一侧含 $p$；这一侧因下闭就含全部 $\downarrow p$，所以主理想不可约。反过来任一非空理想等于其各极大元主理想的并；若有多于一个极大元，可把其中一个主理想与其余的并拆开，双方都是真子集，故可约。不可约理想于是恰为主理想，其包含关系由 $p\le q$ 决定。证毕。

## 191.4 理想格的 Möbius 函数何时非零

**命题。** 对 $A\subseteq B$ 两个序理想，
$$
 \mu_{\mathcal J(P)}(A,B)=
 \begin{cases}
 (-1)^{|B\setminus A|},& B\setminus A\text{ 在 }P\text{ 中是反链},\\
 0,&\text{否则}.
 \end{cases}
 \tag{191.3}
$$

**证明。** 取差集 $B\setminus A$ 的诱导偏序 $R$。区间 $[A,B]$ 与 $\mathcal J(R)$ 同构：删去 $A$ 把中间理想变成 $R$ 中的理想；反之把 $A$ 加回，若 $x$ 是新加入的元素，任何 $y\le x$ 依 $B$ 的下闭性先在 $B$，要么已经在 $A$，要么也由 $R$ 的理想性被加进来。于是只需计算 $\mu_{\mathcal J(R)}(\varnothing,J)$。

对每个 $J\in\mathcal J(R)$ 定义 $g(J)$ 为右侧所给的符号或零（取差集为 $J$）。一个理想若也是反链，恰是 $R$ 的极小元的一部分：任何非极小元的严格前驱也必须在理想里，破坏反链。故
$$
 \sum_{I\subseteq J,\ I\in\mathcal J(R)}g(I)
 = \sum_{I\subseteq J\cap\operatorname{Min}(R)}(-1)^{|I|}.
$$
若 $J$ 非空，它包含一个全局极小元（沿前驱走且不能走出 $J$），右侧为零；若 $J$ 空则为一。这恰是[Möbius 函数的唯一递推](145_poset_mobius_inversion_and_incidence_convolution.md)，故取得所求。证毕。

在上面的三点例子里，$\mu(\varnothing,\{a,b,c\})=0$，因为差集含 $a<b$；而 $\mu(\{a\},\{a,b,c\})=+1$，因差集是两个不可比点，同一格的两个区间权值不同。

## 习题

<div data-mb-exercise="ch191-ex01">

对只有 $a<b,a<c$ 的三点偏序，画出或列出理想格的覆盖关系，求其并不可约元，再算 $\mu(\varnothing,\{a,b,c\})$ 与 $\mu(\{a\},\{a,b,c\})$。

</div>

<div data-mb-exercise="ch191-ex02">

五元格由底、顶和中间三个彼此不可比的原子构成，任意两个不同原子的并为顶、交为底。给一个分配律失败的等式，并说明式 (191.2) 的像缺少哪些序理想。

</div>

<div data-mb-exercise="ch191-ex03">

$P$ 是 $n$ 点全序。说明理想格的形状；从式 (191.3) 读出哪些区间的 Möbius 值非零，并列出其值。

</div>

<div data-mb-exercise="ch191-ex04">

若 $P,Q$ 为两个互不相交的偏序，且二者之间不加任何关系，证明 $\mathcal J(P\sqcup Q)\cong\mathcal J(P)\times\mathcal J(Q)$。用式 (191.3) 核对任一区间的 Möbius 值等于两个分量对应值之积。

</div>

<div data-mb-exercise="ch191-ex05">

对集合 $[n]$ 的子集格，直接找出并不可约元，并写出式 (191.2) 怎样恢复一个任意子集。解释为什么这个格中每个区间的 Möbius 值都不为零。

</div>
