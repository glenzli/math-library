# 第三十二章　一个句子能在每个小邻域成立，却不必选同一个见证吗

连续函数可以限制到更小的开集，也可以把彼此相容的局部函数拼起来。把句子解释成“在这个开集上成立”时，同样应有缩小和拼接两种性质。区别在于：拼接真值只要求各块都成立，并不要求各块用来证明存在性的见证相互吻合。这一区别使拓扑空间成为一类有自己量词规则的直觉主义模型。

## 32.1 取小一点的开集，资料随之限制

设 $X$ 是拓扑空间。集值层 $F$ 为每个开集 $U\subseteq X$ 给出一组截面 $F(U)$，对 $V\subseteq U$ 给出限制 $s\mapsto s|_V$。限制保持恒等并可复合。层的拼接性质说：对开覆盖 $U=\bigcup_i V_i$，若 $s_i\in F(V_i)$ 在每个重叠上相等，则恰有一个 $s\in F(U)$ 限制成这些 $s_i$。允许空覆盖，故 $F(\varnothing)$ 只有一个截面。各开集上的实值连续函数是例子。

一个原子关系由参数积层的子层表示：它的成员关系在限制下保持，并能从开覆盖上的成员关系复原。在固定的 $U$ 上，令参数元组为 $s\in F_1(U)\times\cdots\times F_k(U)$，记 $U\Vdash\phi(s)$ 表示在 $U$ 上迫使该式。原子关系按子层成员解释，等式按截面相等解释；$\top$ 总成立，$\bot$ 只在空开集成立，合取要求两项同在 $U$ 成立。析取要求一个开覆盖，在每块上至少有一项成立；不同块可以选不同项。

## 32.2 量词检查哪些截面

对蕴涵和量词，使用下列规则；每次缩小开集，旧参数一律随之限制：
$$
\begin{aligned}
 U\Vdash \phi(s)\to\psi(s)
 &\quad\Longleftrightarrow\quad
   \forall V\subseteq U\text{ 开},\
     (V\Vdash\phi(s|_V)\Longrightarrow V\Vdash\psi(s|_V)),\\
 U\Vdash \exists x:F\,\phi(s,x)
 &\quad\Longleftrightarrow\quad
   \exists (V_i)_i\text{ 开覆盖 }U,
   \forall i\ \exists a_i\in F(V_i):V_i\Vdash\phi(s|_{V_i},a_i),\\
 U\Vdash \forall x:F\,\phi(s,x)
 &\quad\Longleftrightarrow\quad
   \forall V\subseteq U\text{ 开},\ \forall a\in F(V): V\Vdash\phi(s|_V,a).
\end{aligned}
\tag{32.1}
$$
存在量词没有要求 $a_i$ 在重叠上相等。全称量词则不能只查 $F(U)$：缩小开集可能出现并非任何大截面限制的新对象。

**命题 32.1（限制与局部性）。** 对每个公式，迫使在缩小开集后保持；若在某个开覆盖每块都迫使（用的是原参数的限制），则在整个开集上迫使。

**证明。** 原子关系的两条性质属于子层的定义，等式的局部性由拼接唯一性给出。合取分别处理两项；析取与存在式缩小时用覆盖与小开集的交，拼接真值时把每块的见证覆盖再合并成一份覆盖。证明蕴涵的局部性时，固定任意 $V\subseteq U$，若 $V$ 迫使前件，则每个 $V\cap V_i$ 也迫使前件，因此由第 $i$ 块的蕴涵得到后件。由后件的归纳局部性，把它们合成 $V$ 上的后件。对全称式，固定任意 $V\subseteq U$ 和 $a\in F(V)$；在每个 $V\cap V_i$ 用限制后的 $a$ 得到子公式，再用子公式的局部性合回 $V$。蕴涵和全称式的限制性可直接缩小它们的子开集量化范围。空集与常量 $\top,\bot$ 的情形满足同样规则。$\square$

## 32.3 真值是开集，而非一串孤立的点

对固定 $U$ 与参数 $s$，定义
$$
 [\![\phi]\!]_s
   =\bigcup\{V\subseteq U:V\text{ 开且 } V\Vdash\phi(s|_V)\}.
 \tag{32.2}
$$
命题 32.1 说明这个并本身也迫使该式，所以 $V\Vdash\phi(s|_V)$ 当且仅当 $V\subseteq[\![\phi]\!]_s$。换用更小的参数定义域，只把这个真值开集与新定义域取交。

**命题 32.2。** 设 $A,B$ 是两个公式对同一个固定参数的真值开集，则合取、析取、蕴涵、否定的真值依次为
$$
 A\cap B,\qquad A\cup B,\qquad
 \operatorname{int}_U\bigl((U\setminus A)\cup B\bigr),\qquad
 \operatorname{int}_U(U\setminus A).
 \tag{32.3}
$$
固定参数 $s$ 但不固定被量化的 $x$ 时，存在式真值为
$$
 [\![\exists x:F\,\phi(s,x)]\!]
   =\bigcup_{\substack{V\subseteq U\ \text{开}\\ a\in F(V)}}
       [\![\phi]\!]_{(s|_V,a)}.
 \tag{32.4}
$$

**证明。** 合取直接用交；在并上可用 $A,B$ 提供析取覆盖，反向由每块至少落在一侧得包含。任意开 $V\subseteq U$ 迫使蕴涵，当且仅当 $V\cap A\subseteq B$：正向把蕴涵应用到子开集 $V\cap A$，反向检查每个迫使前件的子开集。最大的这样的开集正是 (32.3) 的内部。否定的后件为 $\bot$，取 $B=\varnothing$ 即得。对存在式，式 (32.4) 右边的每个开集有一个截面作实际见证，因而合起来有覆盖见证。反过来，任何存在式的覆盖见证都会给右边并的一组开子集，盖住所考察的开集。$\square$

例如令原子命题 $p$ 的真值为 $\mathbb R$ 中的 $(0,\infty)$，则 $\neg p$ 的真值为 $(-\infty,0)$，析取 $p\vee\neg p$ 漏掉边界点 $0$。这里不是给 $0$ 再添一个任意的真假选项：开值只能由整个小邻域内成立的事实决定。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1** 在 $X=\mathbb R$ 中令 $p,q$ 的真值分别为 $(-1,1)$ 与 $(-\infty,0)$。求 $p\to q$、$\neg p$、$p\vee\neg p$ 的真值，并指出蕴涵为何不包含端点 $1$。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2** 在实数轴令两个命题的真值为 $(-\infty,1)$ 与 $(-1,\infty)$。证明整个空间迫使它们的析取，却不迫使其中任何一个，明确指出所用开覆盖。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3** 在连续实函数层中，取定义在整个实数轴上的截面 $a(x)=0$ 与 $b(x)=\max\{x,0\}$。求 $a=b$ 的真值开集，比较它与逐点相等的点集为何不同。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4** 取非空真开集 $O\subsetneq X$，定义 $F(V)$ 当 $V\subseteq O$ 时为单点集，否则为空。验证它是层，求 $\forall x:F\,\bot$ 的真值开集。只查整个 $X$ 上的截面会得到什么错误结果？

</div>

<div data-mb-exercise="ch32-ex05">

**32.5** 证明若 $U$ 同时迫使 $\exists x:F\,\phi(x)$ 与 $\forall x:F\,(\phi(x)\to\psi(x))$，它就迫使 $\exists x:F\,\psi(x)$。在你的推导中指出哪里不需要让不同局部的见证相容。

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
