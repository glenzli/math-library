# 第十三章　框架上的核与正则开集

实直线上的两个开半轴，各自都是“先闭包、再取内部”的不动点。把它们直接并起来却漏掉 $0$，再做一遍闭包和内部便得到整条直线。若只保留不动点，不能假定它们的并还是原来的并。本章的问题是：哪些补全规则允许我们更改并的算法，却保留交，并使两者仍满足框架的分配律？

[第四章](04_galois_connections_and_closures.md)的闭包算子提供了“加进去且一次加完”的语言。[上一章](12_frames_and_heyting_implication.md)用右伴随给出了框架中的蕴含。现在把两者组合起来：先判断一个闭包与有限交是否相容，再看这种相容性何时正是一个满射产生的。

## 13.1　保交的闭包给出新的框架

**定义 13.1（核）。** 设 $L$ 是框架。一个**核**（nucleus）是单调、扩张且幂等的映射 $j:L\to L$，并满足
$$
j(a\wedge b)=j(a)\wedge j(b)\qquad(a,b\in L).
$$
扩张性 $a\le j(a)$ 已保证 $j(1)=1$，因此它保持含空交在内的全部有限交。这里既不要求 $j(0)=0$，也不要求它把任意并保持为**原框架**的并。一般的闭包未必是核。例如在 $\mathcal P(\{p,q\})$ 上，把空集固定、把所有非空集闭合成全体，是一个闭包，但两个单元素集先交再闭合给空集，先闭合再交却给全体。

记 $L^j=\{u\in L:j(u)=u\}$，继承原来的序。对每个 $a$，$j(a)$ 是大于等于 $a$ 的最小不动点：它本身不动，而若 $u$ 不动且 $a\le u$，单调性给 $j(a)\le j(u)=u$。

**命题 13.2（不动点框架）。** $L^j$ 是框架。对其中任意一族 $(u_\lambda)$，
$$
\bigwedge\nolimits_{L^j}u_\lambda=\bigwedge\nolimits_L u_\lambda,
\qquad
\bigvee\nolimits_{L^j}u_\lambda=j\!\left(\bigvee\nolimits_L u_\lambda\right).
\tag{13.1}
$$
底为 $j(0)$，顶为 $1$。映射 $L\longrightarrow L^j$，$a\mapsto j(a)$，是满射框架同态；若 $u,v\in L^j$，那么在 $L^j$ 中的 $u\Rightarrow v$ 仍是原框架的 $u\Rightarrow v$。

**证明。** 令 $m=\bigwedge_L u_\lambda$。由单调性，$j(m)\le u_\lambda$ 对所有 $\lambda$ 成立，故 $j(m)\le m$；又由扩张性有 $m\le j(m)$。于是交已经属于 $L^j$。给定族的最小不动上界则是其原并上面的最小不动点，正是 (13.1) 的右式。对任意不动点 $u$，用 $j$ 的保交性和 $L$ 的分配律，
$$
u\wedge j\!\left(\bigvee\nolimits_L u_\lambda\right)
=j\!\left(u\wedge\bigvee\nolimits_L u_\lambda\right)
=j\!\left(\bigvee\nolimits_L(u\wedge u_\lambda)\right).
$$
这就是 $L^j$ 中的分配律，并包含空族情形。

对 $L$ 中的一族**任意**元素 $(a_\lambda)$，记 $a=\bigvee_L a_\lambda$。有 $a_\lambda\le j(a_\lambda)\le j(a)$，故
$$
j(a)=j\!\left(\bigvee\nolimits_L j(a_\lambda)\right):
$$
第一组不等式给左边不超过右边，第二组给右边不超过 $j(j(a))$。这说明 $a\mapsto j(a)$ 的确保持任意并，目标用的是 (13.1) 的并。它保持有限交、满射，分别来自定义和对每个不动点取它自己作为原像。

最后令 $w=u\Rightarrow v$，在 $L$ 中由伴随有 $w\wedge u\le v$。于是 $j(w)\wedge u=j(w\wedge u)\le j(v)=v$，故 $j(w)\le w$，结合扩张性可知 $w$ 不动。在 $L^j$ 中对任一测试元 $x$，$x\wedge u\le v$ 与原框架里的比较相同，所以原来的 $w$ 在这个较小的框架里也满足 (12.2)，就是所要的蕴含。

## 13.2　从满射恢复核

用墙边的一张图比喻：把所有开区域限制到墙边的一部分，可能有很多开区域限过去一模一样。想在原图中表示这份局部信息，可以选“还不会多出局部点的最大开区域”。这就是一个右伴随；选择最大者，而不是随手挑一个原像，才给出有序且可重复的补全规则。

**命题 13.3（框架满射的右伴随）。** 若 $q:L\to M$ 是满射框架同态，则
$$
r(b)=\bigvee_L\{a\in L:q(a)\le b\}\qquad(b\in M)
\tag{13.2}
$$
满足 $q\dashv r$，且 $q\circ r=\operatorname{id}_M$。$j=r\circ q$ 是 $L$ 上的核，$q$ 限制在 $L^j$ 上给出和 $M$ 的框架同构，逆映射为 $r$。此外，对 $a,a'\in L$，
$$
q(a)=q(a')\quad\Longleftrightarrow\quad j(a)=j(a').
$$

**证明。** $q$ 保持任意并，由 (13.2) 得 $q(r(b))\le b$。故 $a\le r(b)$ 蕴含 $q(a)\le b$；反过来 $q(a)\le b$ 时 $a$ 本来就在取并的集合里。因 $q$ 满射，存在 $a$ 使 $q(a)=b$，所以 $a\le r(b)$ 又给 $b\le q(r(b))$。这就证得 $q r=\operatorname{id}_M$。

式 (13.2) 中的候选集随 $b$ 增大，故 $r$ 单调；伴随给出 $a\le r(q(a))$。由 $q r=\operatorname{id}_M$，$j$ 幂等。给定 $b,b'\in M$，$a\le r(b\wedge b')$ 等价于 $q(a)$ 同时不超过 $b,b'$，也等价于 $a\le r(b)\wedge r(b')$，所以 $r$ 保持二元交；$q$ 也保持二元交，故 $j$ 成为核。$r(b)$ 不动，而任一不动点 $a$ 都能写成 $r(q(a))$，故 $r$ 与 $q|_{L^j}$ 彼此为逆，且同为单调，是序同构。序同构把某族的最小上界、最大下界送到相应的确界，因而是框架同构。最后，$q$ 相等则复合 $r$ 也相等；若 $j$ 相等，应用 $q$ 并用 $q r=\operatorname{id}_M$ 反推 $q$ 相等。

这样，**核的等值类**就是“满射把哪些元素认作同一个”的信息，而最大不动代表还能告诉我们如何在原框架里比较它们。这里没有说 $r$ 必须保持 $L$ 里的并；要在 $L$ 里计算那组代表的并，仍可能需要 (13.1) 的补全。

## 13.3　两种由一个元素产生的核

固定 $c\in L$。映射 $a\mapsto c\vee a$ 是核：扩张与单调显然，重复并同一个 $c$ 不改变结果，并且分配律给出
$$
(c\vee a)\wedge(c\vee b)=c\vee(a\wedge b).
$$
不动点是区间 $[c,1]$，底为 $c$。这已经展示了底元在核下可以被抬高。

映射 $a\mapsto c\Rightarrow a$ 也是核：由 $a\wedge c\le a$ 得扩张；单调和保持交来自 (12.2)–(12.3)；又由同一组公式，
$$
c\Rightarrow(c\Rightarrow a)=(c\wedge c)\Rightarrow a=c\Rightarrow a.
$$
它所对应的满射可取 $q:L\to\downarrow c$，$q(a)=a\wedge c$。区间 $\downarrow c$ 的任意并和非空交沿用 $L$ 的运算，顶为 $c$；特别地空交是在这个区间中取。分配律给出 $q$ 保持任意并，二元交与顶也被保持；整个区间都是它的像。对 $b\le c$，右伴随是 $r(b)=c\Rightarrow b$，而
$$
r(q(a))=c\Rightarrow(a\wedge c)
=(c\Rightarrow a)\wedge(c\Rightarrow c)=c\Rightarrow a.
$$
第一种核的固定元素在 $c$ **上方**；第二种核的固定框架和 $c$ **下方**的区间同构，固定元素本身却不必在 $c$ 以下。例如第二种核总固定 $1$。在开集框架里，它们对应限制到闭子空间和开子空间，练习 13.4 给出不靠图形的证明。

## 13.4　双重伪补与 Boolean 化

**定理 13.4（双重伪补核）。** 在任意框架 $L$ 中，$j(a)=\neg\neg a$ 是核，且 $L^j$ 按 (13.1) 的运算是 Boolean 代数。对其中的 $u$，补元是在原框架计算的 $\neg u$。

**证明。** 伪补反单调，所以双重伪补单调。已知 $a\le\neg\neg a$；对这条不等式取伪补，得到 $\neg\neg\neg a\le\neg a$，而在扩张性中用 $a'=\neg a$ 给相反方向，故三重伪补等于单次伪补。再取一次伪补，就有 $\neg\neg\neg\neg a=\neg\neg a$。因此 $j$ 是闭包。

由单调性 $j(a\wedge b)\le j(a)\wedge j(b)$。为证反向，令 $w=\neg(a\wedge b)$，则 $(w\wedge a)\wedge b=0$，故 $w\wedge a\le\neg b$。再交上 $\neg\neg b$，得 $w\wedge a\wedge\neg\neg b=0$，也就是 $w\wedge\neg\neg b\le\neg a$。再与 $\neg\neg a$ 相交，得 $w\wedge\neg\neg b\wedge\neg\neg a=0$，因此 $\neg\neg a\wedge\neg\neg b\le\neg w=j(a\wedge b)$。二元交被保持，$j$ 是核。

$\neg\neg0=0$，所以底仍为 $0$。若 $u$ 不动，则 $\neg u$ 也不动（三重伪补等于单次），二者在 $L^j$ 中的交仍为 $0$。由命题 12.5 的证明，$\neg(u\vee\neg u)=0$，于是它们在 $L^j$ 中的并为 $j(u\vee\neg u)=1$。这给出补元；命题 13.2 已给出分配性，故 $L^j$ 是 Boolean 代数。

在 $\Omega(X)$ 里，$\neg U=\operatorname{int}(X\setminus U)=X\setminus\overline U$，所以 $j(U)=\operatorname{int}(\overline U)$。这对任意拓扑空间成立，不需假定分离性。满足 $U=\operatorname{int}\overline U$ 的开集称为**正则开集**。在实直线中，两个开半轴已经正则，原来的开集并是 $\mathbb R\setminus\{0\}$，但正则开集的并为 $\mathbb R$。这个区别正回答了开头的问题：两个框架保留了同一包含序中的比较，却允许“合并信息”的结果不同。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1（三个不同的补全规则）。** 用四元链 $0<a<b<1$，逐点计算 $x\mapsto b\vee x$、$x\mapsto b\Rightarrow x$ 和 $x\mapsto\neg\neg x$，分别列出不动点与不动点框架的底。分别指出哪些不同的元素被识别成同一个值。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2（有限偏序的正则下闭集）。** 设 $P$ 是有限偏序，记 $\operatorname{Min}(P)$ 为其全部极小元，$M_p=\{m\in\operatorname{Min}(P):m\le p\}$。在 $\mathcal D(P)$ 证明 $\neg\neg U=\{p:M_p\subseteq U\}$，再证明不动点框架同构于 $\mathcal P(\operatorname{Min}(P))$。空偏序也要包括在内。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3（核可逐点取交，复合却不总是核）。** 证明任意一族核的逐点下确界仍为核，空族也包括。再取三元链 $0<c<1$，写出两种核 $a\mapsto c\vee a$ 和 $a\mapsto c\Rightarrow a$ 的两个方向复合，指出哪个不幂等。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4（限制到子空间的最大代表）。** 对拓扑空间 $X$ 及任意子空间 $Y\subseteq X$，说明 $U\mapsto U\cap Y$ 给出满射框架同态 $\Omega(X)\to\Omega(Y)$。求它的右伴随，并证明在 $Y$ 本身是开集时，复合的核为 $U\mapsto Y\Rightarrow U$；在 $Y$ 是闭集时，复合的核为 $U\mapsto (X\setminus Y)\cup U$。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5（正则并跨过一个点）。** 在实直线上令 $U=(-2,0)$、$V=(0,2)$。验证它们正则，求正则开集框架里的 $U\wedge V$、$U\vee V$、$U$ 的补以及 $U\vee\neg U$。再求正则开集族 $(-1/n,1/n)$ 的下确界，并说明哪个运算需要补全、哪个不需要。

</div>
