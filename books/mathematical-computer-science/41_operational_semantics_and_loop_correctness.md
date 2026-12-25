# 第四十一章　怎样证明一段循环会停在正确的状态

要把 $1$ 到 $n$ 加起来，可以从 $k=n$、$s=0$ 出发，每次先把 $k$ 加进 $s$，再把 $k$ 减一。取 $n=3$ 时，纸上的四个状态是 $(3,0),(2,3),(1,5),(0,6)$。这张表能核对一次计算。要覆盖任意输入，还须解释进入循环时保存了什么等式，每轮执行为何维持这个等式，以及为什么某一轮必定遇到 $k=0$。

## 41.1 从命令到有限执行树

**定义 41.1（状态、表达式与命令）。** 固定有限变量集 $V$，状态是映射 $\sigma:V\to\mathbb N$，这里 $\mathbb N$ 含 $0$。写 $\sigma[x\mapsto a]$ 表示只把 $x$ 的值改为 $a$ 的状态。算术表达式由变量、自然数常量以及加法、乘法和截断减法生成，截断减法为 $a\mathbin{\dot-}b=\max(a-b,0)$。记 $\llbracket e\rrbracket_\sigma$ 为递归代入得到的值。布尔表达式由真假常量、算术表达式之间的等号与小于号以及否定、合取和析取生成。它们的值 $\llbracket b\rrbracket_\sigma$ 取真或假。两种表达式都有限，在每个状态都有值，求值保持状态。

命令是由下列构造形成的有限树。这里 $c,d$ 是子命令，$x\in V$，$e$ 是算术表达式，$b$ 是布尔表达式。

$$
\mathsf{skip},\qquad x:=e,\qquad c;d,\qquad
\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d,\qquad
\mathsf{while}\ b\ \mathsf{do}\ c .
$$

**定义 41.2（大步求值）。** 判断 $\langle c,\sigma\rangle\Downarrow\tau$ 表示从 $\sigma$ 执行 $c$ 后于 $\tau$ 结束，前提是有一棵有限的树由下面的规则构成。

- $\mathsf{skip}$ 从 $\sigma$ 到 $\sigma$。赋值 $x:=e$ 从 $\sigma$ 到 $\sigma[x\mapsto\llbracket e\rrbracket_\sigma]$。右式先在当前状态求值。
- 若 $\langle c,\sigma\rangle\Downarrow\rho$ 且 $\langle d,\rho\rangle\Downarrow\tau$，则 $\langle c;d,\sigma\rangle\Downarrow\tau$。
- 条件命令先求 $\llbracket b\rrbracket_\sigma$。值为真时，从 $\sigma$ 执行 $c$ 的结果就是整个命令的结果。值为假时，执行的是 $d$。
- 记 $W=\mathsf{while}\ b\ \mathsf{do}\ c$。若 $\llbracket b\rrbracket_\sigma$ 为假，则 $\langle W,\sigma\rangle\Downarrow\sigma$。若其为真，则需要 $\langle c,\sigma\rangle\Downarrow\rho$ 和 $\langle W,\rho\rangle\Downarrow\tau$ 两个前提，方可得到 $\langle W,\sigma\rangle\Downarrow\tau$。

当循环条件为真时，执行树右侧的前提又出现了同一个命令 $W$。这条规则只是说明如何组合两份有限证据，本身没有断言循环一定有这样的树。

**命题 41.3（结果唯一）。** 对任意命令 $c$ 与状态 $\sigma$，若 $\langle c,\sigma\rangle\Downarrow\tau$ 且 $\langle c,\sigma\rangle\Downarrow\tau'$，则 $\tau=\tau'$。

**证明。** 对第一棵执行树归纳，归纳命题量化同一命令与初始状态的所有第二棵执行树。$\mathsf{skip}$ 和赋值的结果由各自规则直接确定。顺序执行时，第二棵树也先执行 $c$ 的第一个子命令，由归纳假设得到同一个中间状态。对两个第二子命令的执行再用归纳假设，得到同一结果。对于条件命令，同一初始状态给出相同的布尔值，所以两棵树选中同一条支路，并由所选子树的归纳假设得到相同结果。

对循环，若条件为假，两棵树都直接返回 $\sigma$。若条件为真，两棵树都有循环体和余下循环这两个子推导。先用归纳假设比较循环体的结果，它们相同。再比较从这个共同中间状态执行余下循环的结果，也相同。虽然余下执行对应的命令仍为 $W$，第一棵树中的对应子树更小，可以使用归纳假设。

## 41.2 把状态断言接到执行规则上

**定义 41.4（部分正确与总正确）。** 断言是关于状态的谓词。给定断言 $P,Q$，写 $\{P\}\,c\,\{Q\}$ 表示部分正确。对所有满足 $P$ 的 $\sigma$，只要 $\langle c,\sigma\rangle\Downarrow\tau$，就有 $Q(\tau)$。总正确还要求对每个这样的 $\sigma$ 都存在一个 $\tau$ 使执行判断成立。命题 41.3 保证存在时输出唯一。

例如，要证明赋值 $x:=e$ 后断言 $Q$ 成立，只须在赋值前验证 $Q(\sigma[x\mapsto\llbracket e\rrbracket_\sigma])$。要接上两条命令，若第一条把满足 $P$ 的终止运行送到满足 $I$ 的状态，第二条把满足 $I$ 的终止运行送到满足 $Q$ 的状态，则顺序规则把整个推导拆成这两段，可以在中间状态依次用两条保证。若两条保证都是总正确，还能先后得到两个执行判断，从而构造顺序命令的执行树。

对于断言 $I$ 和布尔式 $b$，以 $I\wedge b$ 表示同时满足 $I$ 且使 $b$ 为真的状态谓词，以 $I\wedge\neg b$ 表示满足 $I$ 且使 $b$ 为假的状态谓词。

**定理 41.5（不变式与自然数下降量）。** 设 $W=\mathsf{while}\ b\ \mathsf{do}\ c$，且 $\{I\wedge b\}\,c\,\{I\}$ 成立。则 $\{I\}\,W\,\{I\wedge\neg b\}$ 部分正确。进一步，若 $c$ 从每个满足 $I\wedge b$ 的状态都能结束，并且有函数 $v:\{\sigma:I(\sigma)\}\to\mathbb N$ 满足
$$
I(\sigma),\quad \llbracket b\rrbracket_\sigma=\mathsf{true},
\quad \langle c,\sigma\rangle\Downarrow\rho
\quad\Longrightarrow\quad v(\rho)<v(\sigma),
$$
则该循环总正确。$v(\rho)$ 有定义，因为循环体的部分正确性给出 $I(\rho)$。

**证明。** 先假定从满足 $I$ 的 $\sigma$ 有一棵有限的循环执行树，并对该树归纳。条件为假时，输出是 $\sigma$，已经满足 $I\wedge\neg b$。条件为真时，循环体的第一棵子推导给出 $\rho$，由保持性知道 $I(\rho)$。将归纳假设用于从 $\rho$ 开始的第二棵子推导，其输出即满足 $I\wedge\neg b$。这证明部分正确。

再按自然数 $v(\sigma)$ 强归纳证明存在终止树，归纳命题量化所有满足 $I$ 且具有该值的状态。条件为假时直接得到一棵树。若条件为真，循环体的终止假设给出从 $\sigma$ 到 $\rho$ 的树，下降条件给出 $v(\rho)<v(\sigma)$。因此归纳假设提供从 $\rho$ 开始的循环树。把两棵树接到循环的真条件规则上，就得到了从 $\sigma$ 开始的执行树。$v(\sigma)=0$ 时真条件不可能出现，因为若出现就会得到自然数 $v(\rho)<0$。存在性与第一部分的结果保证合起来即为总正确。

## 41.3 一份和式的执行与证明

**例题 41.6（求和循环）。** 设 $n,k,s$ 是不同变量，初始状态满足 $n=N$，其中 $N\in\mathbb N$。先执行 $s:=0$ 与 $k:=n$，再执行
$$
\mathsf{while}\ 0<k\ \mathsf{do}\ (s:=s+k;\ k:=k\mathbin{\dot-}1).
$$
证明程序总能结束，并确定结束时的 $s,k$。

**解。** 用不变式
$$
I:\qquad n=N,\qquad k\le N,\qquad 2s+k(k+1)=N(N+1).
$$
初始化之后 $s=0$、$k=N$，满足 $I$。在循环头若 $k>0$，两次赋值都能结束，新的 $s,k$ 分别是 $s+k$ 和 $k-1$，$n$ 不变。仍有 $k-1\le N$，而
$$
2(s+k)+(k-1)k=2s+k(k+1)=N(N+1).
$$
因此 $I$ 保持。取下降量 $v(\sigma)=\sigma(k)$，每次循环体执行后它都减少 $1$。由定理 41.5，循环执行结束，结束时条件为假，故 $k=0$，不变式给出 $2s=N(N+1)$。$N=0$ 时初始化后立刻退出，也满足这个公式。$N=3$ 时，代入三个正的 $k$ 就逐步得到章首的 $s=3,5,6$。

**反例 41.7（只有不变式时）。** 考虑 $\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}$。断言 $I(\sigma)=\mathsf{true}$ 在循环体中保持。若循环有有限执行树，末条规则只能是真条件规则，其第二棵子树从同一状态执行同一个循环，且严格较小。在所有此类有限树中选高度最小的一棵，便得到矛盾。因此它满足从真断言到任意后置条件的部分正确性，原因是没有终止执行可与后置条件冲突。总正确性还需要终止证据。

第 31、32 章的区间近似可用于提出状态断言。本章的执行规则说明了断言如何约束每一次具体运行，下降量则单独给出了终止树的构造。

## 习题

[查看本章题解](SOLUTIONS.md#第四十一章)

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 各自执行 $x:=x+1;\ x:=2x$ 和 $x:=2x;\ x:=x+1$。对要求结束时 $x=6$ 的情形，分别求出恰好允许程序满足该要求的初始状态，写出每次赋值的中间值。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 设 $x,y$ 是不同变量，输入值分别为 $a,b\in\mathbb N$。考虑 $\mathsf{if}\ x<y\ \mathsf{then}\ y:=y\mathbin{\dot-}x\ \mathsf{else}\ x:=x\mathbin{\dot-}y$。写出两个分支的执行结果，证明总正确，后置条件为 $x+y=\max(a,b)$。单独核对 $a=b$。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 固定三个不同变量 $n,p,k$，输入 $n=N$。先置 $p:=1$ 与 $k:=n$，再执行 $\mathsf{while}\ 0<k\ \mathsf{do}\ (p:=p k;\ k:=k\mathbin{\dot-}1)$。用不变式 $p k!=N!$ 和自然数下降量证明输出 $p=N!$。用 $0!=1$ 核对 $N=0$ 和退出状态。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 置 $D=\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}$，$W=\mathsf{while}\ 0<x\ \mathsf{do}\ D$。令 $I$ 恒真、$v(\sigma)=\sigma(x)$。核对定理 41.5 的部分正确性和下降条件，再写出任意输入下 $W$ 是否有终止树，指出哪个终止前提缺失。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 对 $W=\mathsf{while}\ 0<x\ \mathsf{do}\ x:=x+1$，证明从 $x\ge1$ 的任何状态出发没有终止树。固定其他变量的值，证明在这些状态上不存在每次循环体运行后都严格减少的自然数值函数。

</div>
