# 第十章　双重否定怎样把 Heyting 代数变成布尔代数

第八章从证明看，经典结论有时只能在加上双重否定后由直觉主义逻辑推出。现在从真值代数看同一现象：把每个值送到它的双重否定，哪些运算会保留下来？如果只挑出那些不被双重否定改变的值，它们的「或」仍是旧代数原来的「或」吗？本章先分清一般闭合算子能做什么，再找出双重否定为什么特别。

## 10.1 核的不动点怎样继承运算

沿用第四章的 Heyting 蕴涵伴随关系：$c\le a\to b$ 当且仅当 $c\wedge a\le b$。定义 $\neg a=a\to0$。一个**核** $j:H\to H$ 是单调、扩张、幂等且保二元合取的映射，即 $a\le ja$、$j(ja)=ja$、$j(a\wedge b)=ja\wedge jb$。写 $H_j=\{a:ja=a\}$，使用继承的序。

**命题 10.1（固定元素有一套新的逻辑运算）。** 对 $a,b\in H_j$，以
$$
0_j=j0,\quad 1_j=1,\quad
a\wedge_j b=a\wedge b,\quad
a\vee_j b=j(a\vee b),\quad
a\to_j b=a\to b
\tag{10.1}
$$
给出 Heyting 代数。映射 $j:H\to H_j$ 保上下界与有限格运算，但一般的核未必保蕴涵。

**证明。** 任意 $a$，$ja$ 是在 $a$ 之上的最小不动点：若 $a\le b=jb$，单调性得 $ja\le jb=b$。因此固定点的最小元素、最小上界分别为 $j0,j(a\vee b)$；保合取使 $a\wedge b$ 仍固定，最大元素 $1$ 固定。若 $b$ 固定，则
$$
j(a\to b)\wedge a\le j(a\to b)\wedge ja
=j((a\to b)\wedge a)\le jb=b .
$$
由伴随关系，$j(a\to b)\le a\to b$；扩张性给反向，所以 $a\to b$ 也固定。把原伴随关系限制到固定点，就得到新格上的蕴涵。这个伴随关系也保证分配律：对每个 $a$，$a\wedge_j(-)$ 有右伴随，因而保二元并。最后 $j(ja\vee jb)=j(a\vee b)$，一向由 $a\le ja,b\le jb$ 得，另一向由 $ja,jb\le j(a\vee b)$ 再用幂等性得；其余格运算由核的性质直接给出。一般蕴涵可能不保，见练习 10.2。

## 10.2 双重否定不仅是核，还保蕴涵

**定理 10.2（布尔化）。** 令 $j(a)=\neg\neg a$。则 $j$ 是核，$H_j$ 是布尔代数，并且 $j:H\to H_j$ 保蕴涵。任一进入布尔代数的 Heyting 同态 $f:H\to B$ 都唯一分解为 $H\xrightarrow{j} H_j\xrightarrow{\bar f}B$。

**证明。** 由伴随关系，$\neg$ 反序，且 $a\le\neg\neg a$。把后式用在 $\neg a$，再把原后式取一次否定，合并成 $\neg\neg\neg a=\neg a$。因此 $j$ 单调、扩张且幂等。单调性给 $j(a\wedge b)\le ja\wedge jb$。为证反向，令 $c=\neg(a\wedge b)$，有 $c\wedge a\le\neg b$，故 $c\wedge a\wedge jb=0$，从而 $c\wedge jb\le\neg a$。再与 $ja$ 相交得到 $c\wedge jb\wedge ja=0$，即 $ja\wedge jb\le\neg c=j(a\wedge b)$。故双重否定确为核。

它有 $j0=0$。对不动点 $a$，$\neg a$ 仍是不动点，且 $a\wedge\neg a=0$。此外 $\neg(a\vee\neg a)=\neg a\wedge\neg\neg a=0$，所以新并 $a\vee_j\neg a=j(a\vee\neg a)=1$。因此每个不动点都有布尔补。旧并本身未必固定，不能把这个结论读成在原代数内部已经有排中律。

还需证明保蕴涵这个额外性质。注意
$$
\neg(a\to b)=ja\wedge\neg b .
\tag{10.2}
$$
一向来自 $b,\neg a$ 都小于等于 $a\to b$，取否定即得 $\neg(a\to b)\le\neg b,\ ja$。另一向由 $(a\to b)\wedge\neg b\le\neg a$（再与 $a$ 相交为零）推出 $ja\wedge\neg b\wedge(a\to b)=0$。因此取否定、再用 $u\to\neg v=\neg(u\wedge v)$，得到
$$
j(a\to b)=\neg(ja\wedge\neg b)=ja\to jb=ja\to_j jb .
$$
最后，$B$ 中双重否定恒等且 $f$ 保蕴涵与零，所以 $f(ja)=f(a)$。限制到 $H_j$ 便给 $\bar f$，由 (10.1) 及 $f(ja)=f(a)$ 核验它保所有运算；因 $j$ 满射，分解唯一。这里的普遍性质是对**布尔代数作靶**而言，并未断言 $j$ 单射。

这种代数布尔化也可参照 [Mac Lane 与 Moerdijk 的 Heyting 代数章节](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/Toposes/Mac_Lane%2BMoerdijk1999SheavesInGeometry%2BLogic.AFirstIntroductionToToposTheory.pdf#page=66)。下一章将把抽象的新并运算放到普通开集上实际计算。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 在三元链 $0<a<1$ 上确定 Heyting 蕴涵和双重否定，给出布尔化，并指出两个不同的原值何时被合并成同一个值。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 在上述三元链上定义 $j0=a,\ ja=a,\ j1=1$，证明它是核。比较 $j(a\to0)$ 与 $ja\to_j j0$，说明一般核不保蕴涵。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 对双重否定的 $j$，证明 $ja=jb$ 当且仅当 $\neg a=\neg b$，并解释这种等价关系为什么可用于替换 $\wedge,\vee,\to$ 中的任一参数。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 有限偏序由根 $r$ 与两个互不可比的极大点 $m,n$ 组成，$r<m,r<n$。在上闭集代数中算 $U=\{m\}$、$V=\{n\}$ 的双重否定、原并及布尔化中的并，验证固定点集合不一定沿用原并。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 若一个核 $k$ 满足 $k(0)=0$，证明对所有 $a$ 有 $k(a)\le\neg\neg a$。由此说明双重否定在满足这个条件的核中有什么极值性质。

</div>
