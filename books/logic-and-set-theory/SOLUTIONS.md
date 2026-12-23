# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** $3$ 没有对应的值，违反全定义性；$1$ 同时对应 $p,q$ 两个不同的值，违反单值性。为了给 $3$ 一个值，补入的对只能是 $(3,p)$ 或 $(3,q)$。为了让 $1$ 只剩一个值，删去的对只能是 $(1,p)$ 或 $(1,q)$ 之一。这样 $(2,q)$ 总被保留，且两项修改完成后，每个输入恰有一个值。

按输入 $1,2,3$ 的次序，全部结果如下。第一项表明为 $1$ 保留了哪个值，第三项表明为 $3$ 补入了哪个值。

- $(p,q,p)$：取到了 $p,q$，是满射；$1,3$ 同值，不是单射。
- $(p,q,q)$：取到了 $p,q$，是满射；$2,3$ 同值，不是单射。
- $(q,q,p)$：取到了 $p,q$，是满射；$1,2$ 同值，不是单射。
- $(q,q,q)$：没有取到 $p$，不是满射；三个输入同值，不是单射。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 若 $x\in S$，则 $f(x)\in f[S]$，所以 $x\in f^{-1}[f[S]]$，这就证明了第一个包含。若 $f$ 单射且 $x\in f^{-1}[f[S]]$，则存在 $s\in S$ 满足 $f(s)=f(x)$，由单射性得 $x=s\in S$。所以此时反向包含也成立。反过来，若对每个 $S$ 都有等号，任取满足 $f(x)=f(x')$ 的 $x,x'\in A$。取 $S=\{x\}$，有 $x'\in f^{-1}[f[S]]=S$，故 $x'=x$。因此第一个包含对每个 $S$ 都是等式，当且仅当 $f$ 单射。

对任意 $b\in B$，属于 $f[f^{-1}[T]]$ 意味着存在 $x\in A$，使得 $f(x)=b$ 且 $f(x)\in T$。这样的 $x$ 存在，恰好说明 $b$ 一方面是某个函数值，另一方面属于 $T$。反过来，如果 $b\in f[A]\cap T$，选取一个满足 $f(x)=b$ 的 $x\in A$，就有 $f(x)\in T$，从而 $x\in f^{-1}[T]$，且 $b\in f[f^{-1}[T]]$。因此 $f[f^{-1}[T]]=T\cap f[A]$。

若 $f$ 满射，则 $f[A]=B$，所以上式对每个 $T\subseteq B$ 都等于 $T$。反过来，若左边对每个 $T$ 都等于 $T$，取 $T=B$，得到 $B=B\cap f[A]=f[A]$，所以 $f$ 满射。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 若 $g\circ f$ 单射，任取 $x,x'\in A$ 且 $f(x)=f(x')$。对两边作用 $g$，得到 $(g\circ f)(x)=(g\circ f)(x')$，故 $x=x'$。因此 $f$ 单射。

若 $g\circ f$ 满射，则对任意 $z\in C$，集合 $(g\circ f)^{-1}[\{z\}]$ 非空。由合成公式，它等于 $f^{-1}[g^{-1}[\{z\}]]$。空集沿 $f$ 的逆像仍是空集，故 $g^{-1}[\{z\}]$ 必非空，即有某个 $y\in B$ 满足 $g(y)=z$。因此 $g$ 满射。

取 $A=\{1,2\}$、$B=\{a,b,c\}$、$C=\{u,v\}$，令
$$
f(1)=a,\quad f(2)=b,\qquad
g(a)=u,\quad g(b)=v,\quad g(c)=v.
$$
合成把 $1$ 送到 $u$、把 $2$ 送到 $v$，两个输入取值不同，且取到了 $C$ 的全部元素，因此是双射。但 $g(b)=g(c)$ 而 $b\ne c$，所以 $g$ 不是单射；$c$ 不在 $f[A]$ 中，所以 $f$ 不是满射。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 由传递性，$1R2$ 和 $2R3$ 推出 $1R3$，所以 $1,2,3$ 在同一块中。因为 $1$ 与 $4$ 不相关，$4$ 必须在另一个块中。剩下的 $5$ 要么进入含 $1,2,3$ 的块，要么进入含 $4$ 的块，要么独自成块。因而所有可能的划分是
$$
\begin{gathered}
\bigl\{\{1,2,3,5\},\{4\}\bigr\},\\
\bigl\{\{1,2,3\},\{4,5\}\bigr\},\\
\bigl\{\{1,2,3\},\{4\},\{5\}\bigr\}.
\end{gathered}
$$
每一族都由互不相交的非空块覆盖 $A$，各自给出一个等价关系，判据是两个元素属于同一块。三个划分中，$1,2,3$ 始终同块，$1,4$ 始终不同块，故对应关系均满足要求。由于 $5$ 的归属已穷尽，而划分唯一确定关系，没有其他答案。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 每个 $x\in A$ 都满足 $f(x)=f(x)$，故 $R$ 自反。如果 $f(x)=f(y)$，则 $f(y)=f(x)$，故 $R$ 对称。如果 $f(x)=f(y)$ 且 $f(y)=f(z)$，则 $f(x)=f(z)$，故 $R$ 传递。对任意 $x\in A$，
$$
[x]_R=\{y\in A:f(y)=f(x)\}=f^{-1}[\{f(x)\}].
$$
因此各个类正是那些非空的 $f^{-1}[\{b\}]$（$b\in B$）：如果这个逆像非空，取其中任意 $x$，它就是 $[x]_R$；空逆像不是类。

给定划分 $\mathcal D$，定义 $q(x)$ 为包含 $x$ 的块。覆盖性保证这个值存在，块互不相交保证它唯一，所以 $q:A\to\mathcal D$ 是函数。每个 $D\in\mathcal D$ 非空，取 $x\in D$ 就有 $q(x)=D$，故 $q$ 满射。按定义，$q(x)=q(y)$ 当且仅当 $x,y$ 同块。若某块含两个不同元素，它们就同值，$q$ 不是单射；若每块只含一个元素，同值便推出是同一个元素，$q$ 是单射。

若 $A=\varnothing$，同值关系为空，没有等价类。此时 $\mathcal D$ 只能是空族，$q$ 是从空集到空集的唯一函数，也是双射。“每块只含一个元素”在没有块时仍成立。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 由命题 2.7，$c(3,4)=T_7+3=28+3=31$。又 $T_9=45\le 47<T_{10}=55$，所以编号 $47$ 对应的点坐标和为 $9$，第一坐标为 $47-45=2$，第二坐标为 $9-2=7$。故 $c^{-1}(47)=(2,7)$。

若存在题设单射 $g$，令 $m=g(1,0)$。所有 $g(0,j)$ 都小于 $m$。当 $j$ 在 $I_{m+1}$ 中取值时，不同的 $j$ 给出不同的点，因而也给出不同的 $g(0,j)$。于是 $j\mapsto g(0,j)$ 是单射 $I_{m+1}\to I_m$，与引理 2.3 矛盾。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 由命题 2.6，取单射 $u:A\to\mathbb N$ 和 $v:B\to\mathbb N$。用命题 2.7 的双射 $c$ 定义编号
$$
(a,b)\longmapsto c\bigl(u(a),v(b)\bigr).
$$
若两对元素得到相同的编号，$c$ 的单射性保证两个坐标上的号码分别相等，$u,v$ 的单射性又保证两个坐标分别相等。因此这是从 $A\times B$ 到 $\mathbb N$ 的单射，由命题 2.6，$A\times B$ 可数。

若 $A$ 可列，由定义 2.2 取双射 $e:\mathbb N\to A$。再从非空的 $B$ 中取 $b_0$，则 $n\mapsto(e(n),b_0)$ 是从 $\mathbb N$ 到 $A\times B$ 的单射：两个像相同就有第一坐标相同，进而有输入相同。由命题 2.4，$A\times B$ 不有限，故它可列。若 $B=\varnothing$，则 $A\times B=\varnothing$，即使 $A$ 可列，乘积也只是有限集。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 若 $a\ge b$，没有数同时满足 $a<x<b$，所以 $R_{a,b}=\varnothing$，是有限集。若 $a<b$，由命题 2.10 和命题 2.6，存在单射 $\mathbb Q\to\mathbb N$。把定义域限制到 $R_{a,b}$，仍是单射，因而 $R_{a,b}$ 可数。对每个 $n\in\mathbb N$，令
$$
x_n=a+\frac{b-a}{n+2}.
$$
因为 $0<(b-a)/(n+2)<b-a$，所以 $x_n\in R_{a,b}$。随着 $n$ 增加，正的分数项严格减小，故 $n\mapsto x_n$ 是单射。由命题 2.4，$R_{a,b}$ 不有限，故它可列。

但在 $a<b$ 时，不存在严格递增的双射 $\mathbb N\to R_{a,b}$。若有这样的双射，它在 $0$ 处的值 $x$ 就是 $R_{a,b}$ 的最小元，因为双射列尽了所有元素，且之后的值都更大。可是 $(a+x)/2$ 是有理数，满足 $a<(a+x)/2<x<b$，与 $x$ 最小矛盾。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 若 $A=\varnothing$，由定义 2.11，$\mathcal P(A)=\{\varnothing\}$。其唯一元素在空集中没有可取的像，因此不存在函数 $\mathcal P(A)\to A$。

若 $A\ne\varnothing$，取 $a_0\in A$。定义 $v:\mathcal P(A)\to A$：若 $S=\{a\}$，令 $v(S)=a$；若 $S$ 不是单元素集，令 $v(S)=a_0$。单元素集中的元素唯一，所以定义没有歧义。对每个 $a\in A$，都有 $v(\{a\})=a$，故 $v$ 是满射。定理 2.12 排除的是从 $A$ 到 $\mathcal P(A)$ 的满射；这里的方向正好相反。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 把形如 $3n$ 的数预留给 $D$，把形如 $3n+2$ 的数预留给补集，再用 $3n+1$ 与名单中的第 $n$ 项比较。具体地，令
$$
D=\{3n:n\in\mathbb N\}\cup\{3n+1:n\in\mathbb N,\ 3n+1\notin S_n\}.
$$
三类数除以 $3$ 的余数不同。对每个 $n$，$3n+1$ 不在第一部分，在第二部分也只有下标 $n$ 能产生它。因此 $3n+1\in D$ 当且仅当 $3n+1\notin S_n$，所以 $D\ne S_n$。

函数 $n\mapsto 3n$ 是 $\mathbb N\to D$ 的单射，$n\mapsto 3n+2$ 是 $\mathbb N\to\mathbb N\setminus D$ 的单射。由命题 2.4，这两个集合都不有限。它们又都是 $\mathbb N$ 的子集，包含函数给出到 $\mathbb N$ 的单射，由命题 2.6 都可数。因此二者都可列。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 按定义 3.1，两式最外层的连接词都是 $\to$。$F$ 的左、右直接子式分别为 $p\lor q$ 和 $p\land q$，所以 $\operatorname{Var}(F)=\{p,q\}$。$G$ 的两个直接子式都是常元，所以 $\operatorname{Var}(G)=\varnothing$。

由命题 3.3，$F$ 的表有四行。按定义 3.2 计算如下：

| $p$ | $q$ | $p\lor q$ | $p\land q$ | $F$ |
|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 1 |
| 1 | 0 | 1 | 0 | 0 |
| 0 | 1 | 1 | 0 | 0 |
| 0 | 0 | 0 | 0 | 1 |

$G$ 的字母集为空，命题 3.3 仍给出一行；行标是空函数，而不是给某个字母取了 $0$。

| 行对应的函数 $s$ | $\top$ | $\bot$ | $G$ |
|---|---|---|---|
| 空函数 | 1 | 0 | 0 |

按定义 3.4，$F$ 可满足但不是重言式；$G$ 不可满足，也不是重言式。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 按命题 3.8，若 $A\to B$ 有反例，则该赋值使 $A$ 真而 $B$ 假。但 $B=(p\land r)\to q$ 为假要求 $v(p)=v(r)=1$ 且 $v(q)=0$；这又使 $A=p\to q$ 为假，矛盾。所以 $A\to B$ 没有反例，是重言式。

逆命题 $B\to A$ 的反例必须使 $A$ 假，故 $v(p)=1$、$v(q)=0$。在这两个值已经确定时，要使 $B$ 真，前件 $p\land r$ 必须为假，故 $v(r)=0$。反过来，这三个值确实使 $B$ 真而 $A$ 假。因此逆命题不是重言式，唯一的反例行是 $(1,0,0)$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 先按命题 3.8 把 $p\to q$ 换成 $\neg p\lor q$。再用命题 3.10 的第二个等价式把两处括号外的否定移进去。每次在较大公式中替换子式，都用到命题 3.7 的替换结论。定义 3.2 的否定表在两个输入下都给出 $\neg\neg A\equiv A$。因而
$$
\begin{aligned}
F
&\equiv \neg((\neg p\lor q)\lor\neg r)\\
&\equiv \neg(\neg p\lor q)\land\neg\neg r\\
&\equiv (\neg\neg p\land\neg q)\land\neg\neg r\\
&\equiv (p\land\neg q)\land r.
\end{aligned}
$$
最后一式满足题设要求。取 $v(p)=v(q)=0$，$v(r)=1$，最后一式为假，故 $F$ 为假；但 $(p\lor\neg q)\land r$ 为真。按定义 3.6，后者与 $F$ 不等价。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 定义 3.11 不改变出现的命题字母，所以同一个 $S$ 也包含 $\operatorname{Var}(A^d)$。对表中的一行 $s:S\to\{0,1\}$，令 $\bar s(x)=1-s(x)$。取 $s$ 的任一全赋值延伸 $v$，则 $\bar v$ 在 $S$ 上的限制恰为 $\bar s$。由命题 3.3 和 3.12，$A^d$ 在 $s$ 行取 $1$，当且仅当 $A$ 在 $\bar s$ 行取 $0$。

把一行取反两次会回到原行，因此 $s\mapsto\bar s$ 是表中行的一一对应。$A^d$ 取 $1$ 的行数就等于 $A$ 取 $0$ 的行数，即 $2^n-m$。当 $n=0$ 时，唯一的空函数行取反后仍是自身；$A^d$ 在该行的值与 $A$ 相反，所以取 $1$ 的行数为 $1-m$。

真行各占一半不意味着逐行相同。取 $S=\{p,q\}$，令
$$
A=(p\land q)\lor(\neg p\land\neg q),\qquad
A^d=(p\lor q)\land(\neg p\lor\neg q).
$$
按定义 3.2 计算：

| $p$ | $q$ | $A$ | $A^d$ |
|---|---|---|---|
| 1 | 1 | 1 | 0 |
| 1 | 0 | 0 | 1 |
| 0 | 1 | 0 | 1 |
| 0 | 0 | 1 | 0 |

两列各有两行取 $1$，但已在第一行不同，故 $A\not\equiv A^d$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 所求推导如下：

| 行 | 公式 | 理由 |
|---|---|---|
| 1 | $p$ | 前提 |
| 2 | $p\to q$ | 前提 |
| 3 | $q$ | 对第 1、2 行用肯定前件规则 |
| 4 | $q\to r$ | 前提 |
| 5 | $r$ | 对第 3、4 行用肯定前件规则 |

不能用同样的前提和规则得到 $\neg p$。取 $v(p)=v(q)=v(r)=1$，其余字母任意赋值。按定义 3.2，三个前提都真，$\neg p$ 却为假。若有这样的推导，命题 3.15 会保证每个使前提全真的赋值都使 $\neg p$ 为真，这个赋值正好反驳了该结论。

对于 $\Delta$，常元 $\bot$ 在每个赋值下都为假，因而没有赋值使 $\Delta$ 的前提全真。按定义 3.14，$\Delta\models r$ 成立。但仅用肯定前件规则无法从 $\Delta$ 推导出 $r$。如果有一行不是 $\bot$，考虑第一条这样的行：此前的公式全是 $\bot$，没有一个形如 $A\to B$，所以规则不能得到这一行；它也不是前提。这是矛盾。因此这样的推导只能写出 $\bot$，不能以 $r$ 结尾。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解**

按定义 4.2 检查符号的种类、元数和参数，再按定义 4.3 检查变元的出现位置。

1. $f(c)$ 是项。$c$ 是项，正好可以填入一元函数符号 $f$ 的参数位置。它不是公式。
2. $R(f(c),x)$ 是原子公式。$R$ 的两个参数都是项。自由变元集为 $\{x\}$，没有受约束的出现。
3. $R(f(c))$ 两者都不是。二元关系符号 $R$ 少了一个参数，且关系符号也不构造项。
4. $f(R(x,c))$ 两者都不是。内层的 $R(x,c)$ 是公式而不是项，不能作为 $f$ 的参数；整个表达式也不符合任何公式构造规则。
5. 最后一式是蕴涵公式。左边的量词作用域是 $R(f(x),y)$，其中 $f(x)$ 里的 $x$ 受 $\forall x$ 约束，$y$ 自由。右边等式里的 $x$ 不在这个作用域内，因而自由。整个公式的自由变元集为 $\{x,y\}$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解**

按定义 4.5，从 $s(x)=2$ 出发，应用一次 $f^{\mathcal M}$ 得 $0$，再应用一次得 $1$。因此 $\operatorname{val}_s(f(f(x)))=1$。

按定义 4.6，判断 $\varphi$ 要尝试用 $a\in\{0,1,2\}$ 更新 $x$。两个等式要求 $f^{\mathcal M}(a)$ 等于当前的 $y$ 值，并且 $f^{\mathcal M}(f^{\mathcal M}(a))=0$。列出候选值：
$$
\begin{array}{c|ccc}
a&0&1&2\\\hline
f^{\mathcal M}(a)&1&2&0\\
f^{\mathcal M}(f^{\mathcal M}(a))&2&0&1
\end{array}
$$
只有 $a=1$ 能使第二个等式成立，此时 $f^{\mathcal M}(a)=2$。在 $s$ 下，$y$ 的值是 $1$，所以没有见证，$\varphi$ 不满足；在 $s[y:=2]$ 下，$y$ 的值是 $2$，所以 $a=1$ 是见证，$\varphi$ 满足。

按定义 4.3，合取式的自由变元集是 $\{x,y\}$，外层量词去掉 $x$，故 $\operatorname{FV}(\varphi)=\{y\}$。每次检验都用候选值 $a$ 覆盖了初始的 $x$ 值。这也符合命题 4.9：只改初始的 $x$ 值，不改变 $\varphi$ 的真假。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解**

**证明。** 记底集为 $A$，取任意赋值 $s$。因 $x\notin\operatorname{FV}(\varphi)$，对每个 $a\in A$，定义 4.4 中的 $s[x:=a]$ 和 $s$ 都在 $\operatorname{FV}(\varphi)$ 上相同。由命题 4.9，
$$
\mathcal M,s[x:=a]\models\varphi
\quad\Longleftrightarrow\quad
\mathcal M,s\models\varphi.
$$
若 $\varphi$ 在 $s$ 下满足，则每次更新后都满足，故由定义 4.6，$\forall x(\varphi)$ 满足；又因 $A$ 非空，至少有一次这样的更新，所以 $\exists x(\varphi)$ 也满足。若 $\varphi$ 在 $s$ 下不满足，则没有任何更新使它满足，故 $\exists x(\varphi)$ 不满足；取一个 $a\in A$，这次更新就使全称检验失败，故 $\forall x(\varphi)$ 也不满足。非空条件用在需要选取这个见证或反例的时候。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解**

**证明。** 设 $\mathcal M$ 的非空底集为 $A$。若 $\exists y\,\forall x\,R(x,y)$ 为真，取任一初始赋值，依定义 4.6 可取到一个 $b\in A$，使对每个 $a\in A$ 都有 $(a,b)\in R^{\mathcal M}$。这里 $x,y$ 是不同变元，依定义 4.4，两次更新分别保留各自的值。现在对任意 $a\in A$，都可以用同一个 $b$ 作为 $\exists y$ 的见证。这个判断不需要初始赋值的任何值，故 $\forall x\,\exists y\,R(x,y)$ 为真。

如果 $A=\{a\}$，两句都恰在 $(a,a)\in R^{\mathcal M}$ 时为真，因为两个量词都只有 $a$ 可取。因此单元素底集上没有反例。

在 $\{0,1\}$ 上，要使逆向推断失败，必须是 $\forall x\,\exists y\,R(x,y)$ 真而 $\exists y\,\forall x\,R(x,y)$ 假。按定义 4.6，前者要求每一行至少有一个属于关系的有序对，后者要求每一列至多有一个。两行至少贡献两个有序对，两列合起来至多容纳两个，所以关系恰有两个有序对，且每行每列恰有一个。若第 $0$ 行用第 $0$ 列，第 $1$ 行就只能用第 $1$ 列；若第 $0$ 行用第 $1$ 列，则第 $1$ 行只能用第 $0$ 列。全部可能是
$$
\{(0,0),(1,1)\},\qquad \{(0,1),(1,0)\}.
$$
这两个关系都满足每行有一个对而没有一列全满，因而都给出反例。最小底集大小为 $2$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解**

**证明。** 任取非空结构 $\mathcal M$ 和一个赋值 $s$，记底集为 $A$。若第一式满足，由定义 4.6，有 $a\in A$ 使 $\varphi,\psi$ 在 $s[x:=a]$ 下都满足。用同一个 $a$ 分别为第二式中的两个存在量词作见证，两个合取支都满足，故第二式满足。

反向不总成立。取只有逻辑等号的语言，底集为 $\{0,1\}$，令 $\varphi$ 为 $x=y$，$\psi$ 为 $\neg(x=y)$，并取 $s(y)=0$。更新 $x$ 为 $0$ 可以见证 $\exists x(\varphi)$，更新 $x$ 为 $1$ 可以见证 $\exists x(\psi)$，所以第二式满足。但按定义 4.6，没有一个更新后的赋值能使等式及其否定同时满足，故第一式不满足。

现在加上条件 $x\notin\operatorname{FV}(\psi)$，并假设第二式满足。由定义 4.6，分别取见证 $a,b\in A$，使 $s[x:=a]$ 满足 $\varphi$，$s[x:=b]$ 满足 $\psi$。这两个更新只可能在 $x$ 上不同，因而在 $\psi$ 的全部自由变元上相同。命题 4.9 给出 $s[x:=a]$ 也满足 $\psi$。于是 $a$ 是第一式的共同见证。结合已证的正向推断，两式在此条件下同真同假。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 按定义 5.1，只替换 $u$ 原有的两个 $x$，不再替换新放进去的 $f(x,y)$ 内部的 $x$。所以
$$
u[t/x]=f(f(x,y),f(y,f(x,y))).
$$
在 $s$ 下，每个 $f(x,y)$ 的值都是 $1+2\cdot 2=5$。内层的 $f(y,f(x,y))$ 取值 $2+2\cdot 5=12$，整个项取值 $5+2\cdot 12=29$。

另一种算法先求出 $t$ 的值 $5$，再用 $s[x\mapsto 5]$ 计算原项。此时 $f(y,x)$ 的值为 $12$，$f(x,f(y,x))$ 的值为 $29$。两次计算符合引理 5.2。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 三个量词式的自由变元集从左到右分别为 $\{x\}$、$\{y\}$、$\{x\}$，所以 $\mathrm{FV}(\varphi)=\{x,y\}$。按定义 5.3，要检查的是第一个和第三个量词辖域中的自由 $x$；中间的 $\exists x$ 辖域没有要换的位置。

- $t=y$ 不可自由代入：第一个自由 $x$ 位于 $\forall y$ 的辖域内。
- $t=z$ 不可自由代入：第三个量词 $\forall z$ 的辖域内有一个自由 $x$。
- $t=f(x)$ 可自由代入：两个要换的位置分别受 $\forall y$ 和 $\forall z$ 管辖，这两个名字都不在 $\mathrm{FV}(f(x))=\{x\}$ 中。结果是
  $$
  (\forall y\,R(f(x),y))\land
  \bigl((\exists x\,R(x,y))\lor(\forall z\,R(z,f(x)))\bigr).
  $$

对于 $t=y$，取异于 $x,y,z$ 的新名 $w$。按命题 5.7，把第一支换为 $\forall w\,R(x,w)$。现在两个自由 $x$ 所在位置的量词都不绑定 $y$，故可代入，结果是
$$
(\forall w\,R(y,w))\land
\bigl((\exists x\,R(x,y))\lor(\forall z\,R(z,y))\bigr).
$$

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 令 $b=\operatorname{val}_{\mathcal M,s}(t)$，它是论域中的对象。若 $\mathcal M,s\models\forall x\,\varphi$，按全称量词的满足条件，特别有 $\mathcal M,s[x\mapsto b]\models\varphi$。由于 $t$ 可自由代入，定理 5.6 给出 $\mathcal M,s\models\varphi[t/x]$。反过来用定理 5.6，从 $\mathcal M,s\models\varphi[t/x]$ 得到 $\mathcal M,s[x\mapsto b]\models\varphi$，所以 $b$ 正好是 $\exists x\,\varphi$ 所需的见证。

两个逆命题可用同一个结构检验。取 $D=\{0,1\}$，一元关系符号 $P$ 的解释为 $\{0\}$，令 $\varphi=P(x)$，$t=y$，其中 $x,y$ 不同。原子式没有量词，故代入合法，实例是 $P(y)$。若 $s(y)=0$，则实例为真，但 $\forall x\,P(x)$ 为假，因为 $1$ 不满足 $P$。若 $s(y)=1$，则 $\exists x\,P(x)$ 为真，因为有见证 $0$，但实例 $P(y)$ 为假。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 内层公式 $\psi=\exists z\,(z\ne y)$ 的自由变元集是 $\{y\}$，所以 $z\notin\mathrm{FV}(\psi)$。但把外层量词及它原先绑定的那一次 $y$ 直接改为 $z$，会得到
$$
\forall z\,\exists z\,(z\ne z).
$$
新改出的那一次 $z$ 被内层的 $\exists z$ 捕获了。改后的公式为假，而原式在两元素论域上为真：对外层 $y$ 取的任一对象，都能给内层 $z$ 取另一个对象。问题是 $z$ 虽不在 $\psi$ 中自由出现，却已被用作内层量词的变元。

取不同于 $y,z$ 的新名 $w$。它不在 $\psi$ 中出现，满足命题 5.7 的条件。正确的外层改名结果是 $\forall w\,\exists z\,(z\ne w)$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 若 $x\notin\mathrm{FV}(\varphi)$，按定义 5.3 没有位置被替换，公式及其自由变元集都不变。

若 $x\in\mathrm{FV}(\varphi)$，被换掉的恰是原来所有自由的 $x$。对任何没有被换掉的旧位置，替换前后管辖它的量词相同，因此原先自由的还是自由的，原先受约束的也不会变成自由的。这些保留下来的自由出现贡献的变元集是 $\mathrm{FV}(\varphi)\setminus\{x\}$。

此外，至少有一个位置放入了 $t$。项 $t$ 内没有量词，且按可自由代入的条件，覆盖插入位置的量词都不绑定 $t$ 中的变元。因此每个副本恰好贡献 $\mathrm{FV}(t)$ 中的全部变元作为自由变元。合并两部分便得第二种情形的等式。当 $x$ 原来自由时，代入后仍有自由的 $x$，当且仅当 $x\in\mathrm{FV}(t)$；此时留下的自由 $x$ 来自新插入的项，而不是原来的位置。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1**　取 $a:p\to q$、$b:q\to r$、$c:p$。按规则 6.3，两次使用蕴涵消去，先由 $p\to q$ 和 $p$ 得 $q$，再由 $q\to r$ 和 $q$ 得 $r$。记这棵树为 $T$：
$$
T=\dfrac{
 [q\to r]^b
 \qquad \dfrac{[p\to q]^a\qquad[p]^c}{q}\;(\to\mathrm{E})
}{r}\;(\to\mathrm{E}).
$$
这里 $O(T)=\{a,b,c\}$。依次解除 $c,b,a$：
$$
\dfrac{
 \dfrac{
  \dfrac{T:r}{p\to r}\;(\to\mathrm{I}^{c})
 }{(q\to r)\to(p\to r)}\;(\to\mathrm{I}^{b})
}{(p\to q)\to((q\to r)\to(p\to r))}\;(\to\mathrm{I}^{a}).
$$
开放标签集依次成为 $\{a,b\}$、$\{a\}$ 和 $\varnothing$，所以最后得到的是闭合推导。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2**　记 $H=(p\lor\bot)\land(p\to q)$，用标签 $h$。从 $H$ 取出 $p\lor\bot$ 作主前提。左支假定 $p$，从 $H$ 取出 $p\to q$ 后得到 $q$；右支假定 $\bot$，由 $\bot$ 消去得到相同的结论 $q$。按规则 6.3，整棵树为
$$
\dfrac{
 \dfrac{[H]^h}{p\lor\bot}\;(\land\mathrm{E}_1)
 \qquad
 \dfrac{\dfrac{[H]^h}{p\to q}\;(\land\mathrm{E}_2)\qquad[p]^i}
       {q}\;(\to\mathrm{E})
 \qquad
 \dfrac{[\bot]^j}{q}\;(\bot\mathrm{E})
}{q}\;(\lor\mathrm{E}^{i,j}).
$$
左支开放标签是 $\{h,i\}$，右支是 $\{j\}$，主前提子树是 $\{h\}$。合并时只从左支去掉 $i$、从右支去掉 $j$，所以最后只剩 $\{h\}$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3**　题给的合取树有开放标签 $\{a,b\}$。按规则 6.3，使用 $\to\mathrm{I}^b$ 得 $p\to(p\land p)$，只剩开放标签 $\{a\}$。使用 $\to\mathrm{I}^c$ 则得 $q\to(p\land p)$；因为 $c$ 不在原开放标签集中，所以仍开放 $\{a,b\}$。

第一个结论有另一棵闭合推导。把两片 $p$ 假设叶标上同一个标签 $d$，就可以用一次蕴涵引入同时解除它们：
$$
\dfrac{
 \dfrac{[p]^d\qquad[p]^d}{p\land p}\;(\land\mathrm{I})
}{p\to(p\land p)}\;(\to\mathrm{I}^{d}).
$$
第二个结论没有闭合推导。令 $v(q)=1$、$v(p)=0$，其他原子的值任意。按定义 6.1，$p\land p$ 为假，故 $q\to(p\land p)$ 为假。闭合推导的结论按定理 6.6 必须在每个赋值下为真，这个赋值排除了闭合推导。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4**　规则 6.3 的析取消去要求两支得到同一个结论。拟议推导的左支得到 $p$，右支得到 $q$，不能合并成以 $p$ 为结论的树。取 $v(p)=0$、$v(q)=1$，其他原子的值任意，则 $p\lor q$ 真而 $p$ 假。由定理 6.6，在只允许开放假设 $p\lor q$ 时，不存在推出 $p$ 的合法推导。

加入 $q\to p$ 后，可在右支使用蕴涵消去，把 $q$ 接到 $p$。这使两个分支的结论一致：
$$
\dfrac{
 [p\lor q]^h
 \qquad [p]^i
 \qquad \dfrac{[q\to p]^k\qquad[q]^j}{p}\;(\to\mathrm{E})
}{p}\;(\lor\mathrm{E}^{i,j}).
$$
左支的开放标签是 $\{i\}$，右支的是 $\{k,j\}$，主前提子树的是 $\{h\}$。解除 $i,j$ 后，整树的开放标签为 $\{h,k\}$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5**　在 $A=\exists y\,R(x,y)$ 中，$x$ 的自由出现位于 $\exists y$ 的作用域内。用项 $y$ 替换它，会使新插入的 $y$ 被该量词绑定，所以 $y$ 不可自由替换 $A$ 中的 $x$。

取论域 $\{0,1\}$，解释 $R$ 为 $\{(0,1),(1,0)\}$。按量词语义，全称公式要求每个 $x$ 的取值都满足其内层公式，而内层存在公式只需一个 $y$ 的取值作见证。若 $x$ 取 $0$，可取 $y=1$；若 $x$ 取 $1$，可取 $y=0$。故 $\forall x\,\exists y\,R(x,y)$ 为真。关系中没有形如 $(a,a)$ 的有序对，所以不存在使 $R(y,y)$ 为真的 $y$，结论 $\exists y\,R(y,y)$ 为假。

若 $z$ 不同于 $x,y$，则 $\exists y$ 不绑定 $z$，故 $z$ 可自由替换 $A$ 中的 $x$。按命题 6.8，合法实例是 $\exists y\,R(z,y)$，其中 $z$ 自由出现。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 全称量词的内式是 $A=\exists yR(x,y)$。$x$ 在 $R(x,y)$ 中自由出现，但这个位置在 $\exists y$ 的辖域内。用项 $y$ 替换时，新放进去的 $y$ 会被绑定，所以它不满足定义 7.1。取 $z$ 时没有这个问题；按定义 7.2 合法得到的是 $\exists yR(z,y)$。

取 $M=\{0,1\}$，令 $R^{\mathcal M}=\{(0,1),(1,0)\}$。对 $x$ 的每个取值，用另一个元素作 $y$ 的见证，故 $\forall x\exists yR(x,y)$ 为真。两个元素都不与自身满足 $R$，故 $\exists yR(y,y)$ 为假。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 因为 $x$ 不在 $A$ 中自由出现，按定义 7.1，$A[t/x]=A$，且不存在会捕获项中变元的替换位置。

- 从 $A$ 推出 $\forall xA$：以 $A$ 为唯一未解除假设。$x\notin\mathrm{FV}(A)$，可按定义 7.4 使用 $\forall I$。
- 从 $\forall xA$ 推出 $A$：以 $x$ 自身为项，按定义 7.2 使用 $\forall E$，所得 $A[x/x]$ 就是 $A$。
- 从 $A$ 推出 $\exists xA$：同样以 $x$ 自身为项，把 $A$ 看成 $A[x/x]$，按定义 7.2 使用 $\exists I$。
- 从 $\exists xA$ 推出 $A$：选取不同于 $x$ 且不在 $\mathrm{FV}(A)$ 中的变元 $y$。右支暂设 $[A[y/x]]^i$，这就是 $[A]^i$，右支直接以 $A$ 为结论。没有其他右支假设，$y$ 也不在 $\exists xA$ 或结论 $A$ 中自由出现。按定义 7.6 使用 $\exists E$，解除 $i$。

语义上，由引理 7.8，$A$ 在 $s$ 与每个 $s[x\mapsto a]$ 下同真同假。从 $\forall xA$ 得到 $A$ 时，要取一个 $a\in M$ 来实例化全称前提；从 $A$ 得到 $\exists xA$ 时，要取一个 $a\in M$ 作见证。这两个方向用到了非空性。另两个方向不需要另外选取元素：从 $A$ 推全称式是逐一检查，从存在式推 $A$ 则是利用前提已经给出的见证。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。**

**（a）** 以 $\exists xP(x)$ 作左支。右支暂设 $[P(y)]^i$，并使用另一个未解除假设 $Q(y)$。按前文的合取引入，从两个合取项得到 $P(y)\land Q(y)$，再依定义 7.2 用 $\exists I$ 得到 $\exists x(P(x)\land Q(x))$。若此时错误地使用 $\exists E$，就会解除 $i$，留下所列两个前提。代入没有捕获变元，$y$ 也不在存在前提或结论中自由出现；漏掉的是 $y\notin\mathrm{FV}(\Delta)$，因为 $Q(y)$ 仍在 $\Delta$ 中。

取 $M=\{0,1\}$，$P^{\mathcal M}=\{0\}$，$Q^{\mathcal M}=\{1\}$，令 $s(y)=1$。两个前提都真，但没有一个元素同时满足 $P$ 和 $Q$，所以结论为假。

**（b）** 以 $\exists xR(x,y)$ 作左支。它的内式是 $A=R(x,y)$，直接代入得 $A[y/x]=R(y,y)$，不存在捕获。右支暂设 $[R(y,y)]^i$，按定义 7.2 用 $\exists I$ 得到 $\exists xR(x,x)$。右支没有其他假设，结论也没有自由的 $y$；若错误地解除 $i$，漏掉的正是 $y\notin\mathrm{FV}(\exists xR(x,y))$。

取 $M=\{0,1\}$，$R^{\mathcal M}=\{(0,1)\}$，令 $s(y)=1$。存在前提可用 $0$ 作见证；结论要求一个与自身满足 $R$ 的元素，并没有这样的元素。在这个例子里，若把 $y$ 从原来的 $1$ 改为见证 $0$，也就改掉了内式第二个位置上原有的自由参数。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 记 $C=\exists xP(x)\lor\exists xQ(x)$。以题设的存在式作左支，在右支暂设 $[P(y)\lor Q(y)]^i$。在这条见证支路中再开两个分支：

- 从 $[P(y)]^j$ 依定义 7.2 用 $\exists I$ 得到 $\exists xP(x)$，再由左析取项引入 $C$。
- 从 $[Q(y)]^k$ 依定义 7.2 用 $\exists I$ 得到 $\exists xQ(x)$，再由右析取项引入 $C$。

按前文自然演绎的析取消去规则，已有析取式，且从两个析取项各自暂设出发都得到了同一个 $C$，便可解除 $j,k$，得到 $C$。这一步没有解除 $i$，因为 $P(y)\lor Q(y)$ 是此次析取消去所用的析取式。

接着按定义 7.6 使用 $\exists E$。$y$ 可代入 $P(x)\lor Q(x)$ 中的 $x$，在存在前提和 $C$ 中都不自由出现；见证支路中除 $i$ 外也没有未解除的假设。解除 $i$ 后，唯一留下的假设是 $\exists x(P(x)\lor Q(x))$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 取不同于 $x,y$ 的变元 $z$，在见证支路中使用暂设 $[\forall yR(z,y)]^i$。$z$ 可代入 $\forall yR(x,y)$ 中的 $x$，因为它不会被 $\forall y$ 绑定。按定义 7.2，支路内先从 $\forall yR(z,y)$ 以 $y$ 作项用 $\forall E$ 得到 $R(z,y)$，再以 $z$ 作见证项用 $\exists I$ 得到 $\exists xR(x,y)$。

用原假设 $\exists x\forall yR(x,y)$ 作左支。$z$ 不在左支结论或 $\exists xR(x,y)$ 中自由出现，右支也没有其他未解除的假设。按定义 7.6 解除 $i$，得到 $\exists xR(x,y)$。此时唯一留下的假设是闭公式 $\exists x\forall yR(x,y)$，其中没有自由的 $y$，故可按定义 7.4 使用 $\forall I$，得到 $\forall y\exists xR(x,y)$。

反向取 $M=\{0,1\}$，$R^{\mathcal M}=\{(0,0),(1,1)\}$。对任意 $y$ 的取值，都可让 $x$ 取同一个值，所以 $\forall y\exists xR(x,y)$ 为真。但无论先把 $x$ 取成哪个元素，$y$ 取另一个元素时 $R(x,y)$ 就为假，故 $\exists x\forall yR(x,y)$ 为假。由定理 7.9，反向不可能有自然演绎推导。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 外层量词约束的是 $x\ne z$ 中的 $x$。在第二个合取支里，$x=z$ 中的 $x$ 由内层量词约束。由命题 8.4，依次得到
$$
\exists u\,\bigl((u\ne z)\land\exists x\,(x=z)\bigr),
\qquad
\exists u\,\bigl((u\ne z)\land\exists v\,(v=z)\bigr).
$$
第二次改名用在子式上；由定义 8.2 后的替换性质，整个公式仍等价。两步的自由变元集都是 $\{z\}$。

若直接改用 $z$，所得公式是 $\exists z\,((z\ne z)\land\exists x\,(x=z))$，在每个非空结构中都为假，因为 $z\ne z$ 不能成立。原式在论域 $\{0,1\}$、赋值 $s(z)=0$ 时为真：外层见证可取 $1$，内层见证可取 $0$。所以两式不等价。这次错误改名把原来自由的 $z$ 也约束了起来。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 两个反例均取论域 $\{0,1\}$，使 $P$ 只对 $0$ 成立。左边的 $\exists x\,P(x)$ 为真。由引理 8.3，闭句 $B$ 的真值不随 $x$ 的赋值而变。

- 若选 $Q=\exists$，令 $R$ 为空，则 $B$ 为假，原式为假。改写后的辖域 $P(x)\leftrightarrow B$ 在 $P(x)$ 为假时成立，故 $1$ 是存在量词的见证，改写式为真。
- 若选 $Q=\forall$，令 $R$ 只对 $0$ 成立，则 $B$ 为真，原式为真。此时改写后的辖域与 $P(x)$ 同真值，在 $x$ 取 $1$ 时为假，故改写式为假。

$B$ 为真时，双条件保留另一支的真值；$B$ 为假时，双条件否定另一支的真值。前一种情形应保留存在量词，后一种情形则要像命题 8.6 那样换成全称量词，不能固定选用同一个量词。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 取互不相同的三个新名 $u,v,w$。用命题 8.4 将左支的两个约束变元 $x,y$ 改为 $u,v$，右支的约束变元 $z$ 改为 $w$。原式等价于
$$
\bigl(\neg(\forall u\,\exists v\,R(u,v,z))\bigr)\land(\exists w\,S(x,w)).
$$
命题 8.6 先把左支改为 $\exists u\,\neg(\exists v\,R(u,v,z))$，再在 $\exists u$ 的辖域内使用一次，得到 $\exists u\,\forall v\,\neg R(u,v,z)$。接下来用命题 8.7：
$$
\begin{aligned}
&(\exists u\,\forall v\,\neg R(u,v,z))\land(\exists w\,S(x,w))\\
&\quad\equiv\exists u\,\bigl((\forall v\,\neg R(u,v,z))\land(\exists w\,S(x,w))\bigr)\\
&\quad\equiv\exists u\,\forall v\,\bigl(\neg R(u,v,z)\land(\exists w\,S(x,w))\bigr)\\
&\quad\equiv\exists u\,\forall v\,\exists w\,\bigl(\neg R(u,v,z)\land S(x,w)\bigr).
\end{aligned}
$$
前两次移位的条件是 $u,v$ 都不在右支自由出现；最后一次的条件是 $w$ 不在左矩阵自由出现。末式的矩阵不含量词，自由变元集为 $\{x,z\}$，与原式相同。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 若 $A\equiv B$，则每个结构和赋值都给出 $A\land C$ 与 $B\land C$ 的同一真值，因此两式等可满足。反过来，若某个结构和赋值使 $A$ 真而 $B$ 假，就取 $C=A\land\neg B$。这组结构与赋值使 $A\land C$ 为真，而 $B\land C$ 在任何结构、任何赋值下都为假。若反例使 $B$ 真而 $A$ 假，则改取 $C=B\land\neg A$。所以题设的等可满足性排除了两种真假不一致。

具体地，取例 8.14 中的 $A=P(x)$、$B=\exists x\,P(x)$。它们等可满足；加上同一条件 $C=\neg P(x)$ 后，$A\land C$ 不可满足，$B\land C$ 却在例 8.1 的两元素结构和赋值下为真。共同出现的自由 $x$ 用同一个赋值检验，不能为两个合取支分别挑值。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 固定一个非空结构 $\mathcal M$，任选一个基准赋值 $s$；非空性保证可取常值赋值。由于 $E$ 是闭句，引理 8.3 保证其真值不依赖这项选择。展开 $E$ 的存在量词，它为真恰好是有一组元素 $d_1,\ldots,d_n$，使 $A$ 在
$$
s[x_1\mapsto d_1]\cdots[x_n\mapsto d_n]
$$
下为真。因此 $E$ 为真就给出了使 $A$ 为真的赋值。反过来，若 $A$ 在 $t$ 下为真，取 $d_i=t(x_i)$。上述更新后的赋值与 $t$ 在 $\mathrm{FV}(A)$ 上一致，故由引理 8.3，$A$ 在更新后的赋值下也为真。这组元素就是 $E$ 的见证。$n=0$ 时不作更新，$E=U=A$，而 $A$ 已是闭句。对结构再取存在，便由定义 8.13 得到 $E$ 与 $A$ 等可满足。

$U$ 不一定与 $A$ 等可满足。取 $A$ 为 $x\ne y$。在两元素论域中给 $x,y$ 赋不同的值，就使 $A$ 为真。但 $U=\forall x\,\forall y\,(x\ne y)$ 在每个非空结构中都为假：任选一个元素，把 $x,y$ 都取为它，就使命题的辖域为假。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 从开放假设 $\neg\neg A$ 和暂设 $[\neg A]^i$ 用蕴涵消去得到 $\bot$。用定义 9.1 的反证法解除 $i$，得 $A$，只留下开放假设 $\neg\neg A$。

为证明排中式，记 $D=A\lor\neg A$，暂设 $[\neg D]^j$。在其下暂设 $[A]^k$，由左析取项引入得到 $D$，与 $\neg D$ 合成 $\bot$。用蕴涵引入解除 $k$，得到 $\neg A$。此时由右析取项引入再次得到 $D$，与 $\neg D$ 合成 $\bot$。用反证法解除 $j$，得到闭合推导，结论为 $D$。这里的“闭合”指没有开放假设，而不是要求结论没有自由变元；两段推导只用联结词规则和反证法，无量词规则的新变元检查，所以对有自由变元的 $A$ 同样合法。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 在论域 $\{0,1\}$ 中令 $a$ 指 $0$、$P$ 只对 $1$ 成立。于是 $\exists x\,P(x)$ 用 $1$ 作见证，$\neg P(a)$ 也为真，所以 $T$ 有模型。加入 $(\exists x\,P(x))\to P(a)$ 后，由存在前提和这条蕴涵得到 $P(a)$，再与原来的 $\neg P(a)$ 用蕴涵消去得到 $\bot$。这说明引理 9.4 中“未使用过”的条件不能泛泛去掉。

改用新符号 $c$，在原结构中令 $c$ 指 $1$，保留 $a$ 和 $P$ 的解释。原有两句的真值不变，而且存在前提为真时，$P(c)$ 也为真，故新见证句成立。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 第一次取 $B_1(x)=R(f(x,a),a)$。已有 $B_1[a/x]=R(f(a,a),a)$，结合 $a=b$ 用等号消去，得到 $B_1[b/x]=R(f(b,a),a)$。模板中只有第一个 $f$ 参数是自由的 $x$；另外两处 $a$ 是固定符号，不在此次代入范围内。

第二次取 $B_2(x)=R(f(b,a),x)$。同一个 $a=b$ 将已有的 $B_2[a/x]$ 变为 $B_2[b/x]=R(f(b,a),b)$。两次都代入闭项，不会捕获变量，也没有解除开放假设。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** $\mathcal M$ 是 $V$ 的模型，命题 9.2 的可靠性说明 $V$ 一致。对任一闭句 $A$，经典语义给出的真值只有两种：若真，则 $A\in V$；若假，则 $\neg A\in V$。两者不能同时为真。

原语言只有一个闭项 $a$，所以闭项商集只有 $[a]$。由 $P(a)\notin V$，按闭项结构的关系定义，$P$ 在这个单元素结构中为空。因此其中 $\exists x\,P(x)$ 为假，实际却有 $\exists x\,P(x)\in V$，因为原模型里有见证 $1$。这正是缺少见证句的后果。给语言添一个指向 $1$ 的名字，便能为这个存在句提供一个可用的闭项。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 从开放假设 $\neg\exists x\,B$ 出发，暂设 $[B]^i$。以项 $x$ 作见证用存在引入，得到 $\exists x\,B$；由开放假设得 $\bot$。用蕴涵引入解除 $i$，得到 $\neg B$。此时唯一剩下的原假设是闭句，$x$ 不在其中自由出现，所以可以用全称引入得到 $\forall x\,\neg B$。

反向保留开放假设 $\forall x\,\neg B$，另暂设 $[\exists x\,B]^j$。选一个在两个句子中都没有用过的变元 $y$，在见证支路里暂设 $[B[y/x]]^k$。从全称假设取实例 $\neg B[y/x]$，与见证假设合成 $\bot$。由于 $y$ 在存在前提、见证支路其余开放假设和 $\bot$ 中均不自由出现，且取的是没被用过的字母，满足可代入条件，存在消去可以解除 $k$，得到仍依赖原假设和 $j$ 的 $\bot$。最后用蕴涵引入解除 $j$，得到 $\neg\exists x\,B$。开头用的 $\neg$ 都是蕴涵到 $\bot$ 的简记，两个方向都没有用经典反证法。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 在只含逻辑等号的语言中取 $T=\{\eta_n:n\ge1\}$。任取有限子集，取一个大小至少是它所涉及最大下标的有限集合就能满足；空子集可取单元素集合。没有有限模型满足全部 $\eta_n$：若有 $N$ 个元素，$\eta_{N+1}$ 即为假。所以紧致性不能把非空有限模型同时保留到结论中。

若 $T$ 的每个模型至多有 $9$ 个元素，就有 $T\models\neg\eta_{10}$。推论 10.2 给出有限 $T_0\subseteq T$，使 $T_0\models\neg\eta_{10}$。任何 $T_0$ 模型都不可能有十个互异元素，故满足同一上限。若 $T$ 本来没有模型，同一论证仍有效：此时后承条件是空真。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 若已有正常二染色，沿每条边必须换色，奇数步后与初始颜色不同，不可能沿奇环回到原顶点。反向假定没有奇数长度简单环，先取任一有限诱导子图。若其中有奇数长度闭游走，取长度最短的一条。若除起终点的重合外还有某点重复出现，可在两个重复位置切出两条正长度且更短的闭游走，总长度等于原长，必有一条是奇数。这违反最短性。故最短的奇闭游走是奇数长度简单环（简单图无自环，奇数长度不可能为 $1$），矛盾。

在有限子图的每个连通分量任取一个起点。沿路径到某顶点所走的步数奇偶不依所选路径，因为若两条奇偶性不同，把一条接上另一条的逆行就得到奇闭游走。对相邻两顶点，往第一个顶点的路径再走一条边就是到另一顶点的游走；和到该点的任一路径相比较，同样由不存在奇闭游走得到奇偶相反。按奇偶赋两种颜色，孤立点取偶色，故每个有限诱导子图都可二染色。例题 10.5 把这一结论提升到整个至多可数的图。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** $\mathcal N$ 满足“每个非零元素有唯一前驱”与 $\forall x\,(x<S(x))$，前一条可写成
$$
\forall x\,\bigl(x\ne 0\to\exists y\,
(S(y)=x\land \forall z\,(S(z)=x\to z=y))\bigr).
$$
两句都属于 $\operatorname{Th}(\mathcal N)$，所以在 $\mathcal M$ 仍真。令 $a_0=a$，它大于所有数码项的值，因严格次序的非自反性而不是其中任何一个。若 $a_i$ 不等于任何数码项的值，就不等于 $\bar0^{\mathcal M}$；它有唯一前驱 $a_{i+1}$。若 $a_{i+1}=\bar n^{\mathcal M}$，则 $a_i=S(a_{i+1})=\overline{n+1}^{\mathcal M}$，矛盾。每步同时给出 $a_{i+1}<a_i$，递归即得所需序列。

这列元素是在模型外用标准自然数作下标得到的。$\operatorname{Th}(\mathcal N)$ 只含该语言的有限一阶句子；它不能直接量化遍历外部的任意序列或子集。此构造不违反任何一条由 $\mathcal N$ 传到 $\mathcal M$ 的一阶句子，包括通常的各条一阶归纳实例。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 纯等号语言中 $B$ 自然是子结构。若 $B$ 无限，任取其有限参数元组 $\bar b$ 与 $\exists x\,A(x,\bar b)$ 在 $M$ 中的见证 $a$。若 $a\in B$ 已经够用；否则取一个 $b\in B$ 不等于 $\bar b$ 中任一元素，交换 $a$ 与 $b$，其余元素不动。这个置换固定所有参数。纯等号公式在对所有变元取值同时作该置换后不改变真值：原子式只比较两值相等与否，联结词保持相同真值，量词所检查的元素由置换双射一一对应。按公式构造归纳，这对含量词的 $A$ 也成立。因此 $A(b,\bar b)$ 同样在 $M$ 中成立，由定理 10.8 得到初等性。

反之若 $B$ 有限，$M$ 满足 $\eta_{|B|+1}$，$B$ 不满足；这已经在无参数的闭句上违反初等性。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 由子结构条件，$0,1\in B$，且 $B$ 对加法与乘法封闭。任取 $a\in B$，$\mathbb R$ 满足带参数的句式 $\exists x\,(x+a=0)$，初等性使它在 $\mathcal B$ 中也真，故 $-a\in B$。若 $a\ne0$，同理用 $\exists x\,(xa=1)$ 得到 $a^{-1}\in B$。因此 $B$ 是子域。

设 $p$ 为系数在 $B$ 的非零多项式。它在 $\mathbb R$ 中只有有限个根：若 $r$ 是一根，$p(X)-p(r)$ 被 $X-r$ 整除，除去这一因子后次数下降且其他根仍是商的根，反复至非零常数为止。列出它已经在 $B$ 中的实根 $r_1,\ldots,r_m$。若仍有不在 $B$ 的实根，那么
$$
\exists x\bigl(p(x)=0\land x\ne r_1\land\cdots\land x\ne r_m\bigr)
$$
在 $\mathbb R$ 中成立。这里多项式用有限项写成，参数是其系数和已列出的根；$m=0$ 则不写不等式。所有参数都在 $B$。初等性把存在式带回 $\mathcal B$，得到一个在 $B$ 却没列出的实根，矛盾。于是所有实根都在 $B$。

给定一列实数，把它的值与 $\mathbb Q$ 合在一起作为定理 10.9 的起始集 $X$。该集合至多可数，所得可数初等子结构包含 $X$，并满足刚证的结论。

</div>


## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** 写 $M=\{a\}$、$N=\{b\}$，令 $\mathcal N$ 的新名字 $c_a$ 指 $b$。原语言没有常量和函数，所以 $L_M$ 的闭项只有 $c_a$。真的正原子式只有 $c_a=c_a$，在扩充的 $\mathcal N$ 中成立。但从 $M$ 到 $N$ 的唯一单射把 $a$ 送至 $b$，使 $P$ 从原来的假变成真，不是嵌入。完整原子图含 $\neg P(c_a)$，扩充的 $\mathcal N$ 不满足这条句子，故可将它排除。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** 整数到有理数的包含是单射，并且保零与加法。由命题 11.3，按原值给整数命名的 $\mathbb Q$ 满足原子图。初等图还含有
$$
\neg\exists x\,(x+x=c_1),
$$
因为整数中 $x+x$ 是偶数，不会等于 $1$；这里 $c_1$ 是给整数 $1$ 的新名字，并不是原语言的符号。在有理数中 $x=1/2$ 是见证，该否定句为假。因此原子图成立但初等图不成立。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** 若 $P^{\mathcal M}$ 无限，任意有限批条件只排除有限个原来满足 $P$ 的元素。取一个未被排除的元素，它满足该批所有要求，包括其中可能有的 $P(x)$。因此 $p$ 有限可满足，由定理 11.5 得到至多可数的初等扩张及实现。若 $P^{\mathcal M}$ 有限，列为 $\{a_1,\ldots,a_r\}$，取一批包含 $P(x)$ 以及全部 $x\ne c_{a_j}$ 的条件。在原模型无见证，所以由定理 11.5 的必要方向，在初等扩张也不可能实现全部。若 $r=0$，这一批只有 $P(x)$，同样无见证。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 对自由变元包含在互异的 $x,y$ 中的 $L_M$-公式集 $p(x,y)$，加入两个不同的新符号 $d,e$，取
$$
\operatorname{EDiag}(\mathcal M)\cup
\{A[d/x,e/y]:A(x,y)\in p\}.
$$
每次新增常量都闭合，可同时代入而没有捕获。如果每一有限批在 $\mathcal M^+$ 中有一对见证，就用它们解释 $d,e$，不改变原名字。由可数紧致性得到模型，再由初等图读出原结构的初等嵌入；重命名像后得到扩张，其 $d,e$ 的值共同实现全部条件。不同符号本身不要求不同值，若要不同，须有如 $x<y$ 这样的条件。

在本题取 $p=\{c_0<x,\ x<y\}\cup\{y<c_q:q\in\mathbb Q,\ q>0\}$。对有限批，若提到了正上界，令 $r$ 为其中最小者；否则取 $r=1$。用 $r/3,2r/3$ 作一对见证，确实满足 $0<r/3<2r/3<r$。故所得扩张中有 $0<d<e<q$ 对全部原来的正 $q$ 成立。任一新点若是原有理数，将它自身取作 $q$ 就与严格不等式矛盾（对 $d$ 先由 $d<e<q$ 得 $d<q$）。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** 按次序构造 $\mathcal M_i$。若 $\mathcal M_i$ 已是 $\mathcal M_0$ 的初等扩张，$p_i$ 仍在 $\mathcal M_i$ 有限可满足：原模型里满足某个有限批的元素还在，每条带原参数的真句由初等性保留。由定理 11.5，取至多可数的 $\mathcal M_{i+1}\succcurlyeq\mathcal M_i$ 及 $p_i$ 的一个实现 $a_i\in M_{i+1}$。每一步都可把新元素重命名到事先备好、与前面阶段不交的一个可数集合中，以在同一集合的子集上作这份递归。取 $\mathcal N=\bigcup_i\mathcal M_i$。由定理 11.8，它是至多可数的初等扩张。对任意 $i$，由于 $\mathcal M_{i+1}\preccurlyeq\mathcal N$，元素 $a_i$ 和原参数关于 $p_i$ 的所有判断都在 $\mathcal N$ 保持，故在并中仍实现 $p_i$。不需要对这列见证再加互异条件。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解。** 第一式有下界 $a,c$ 与上界 $b,d$。按引理 12.2 逐对交叉比较，得到
$$
(a<b)\land(a<d)\land(c<b)\land(c<d).
$$
若 $a=d$，其中 $a<d$ 为假，所以原式不可能真。第二式的等号已唯一指定 $x=a$，于是在其余两项里代入 $a$，得到 $(c<a)\land(a<b)$；若这两项成立，取 $x=a$ 就是见证。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解。** 原式为假恰好有 $x<a$ 且 $\neg(x<b)$。后一条件分成 $x=b$ 与 $b<x$。第一支直接代入，得到 $b<a$；第二支要求 $b<x<a$，由密度和传递性也恰等价于 $b<a$。否定两支的析取得到 $\neg(b<a)$，在严格线序里即 $(a=b)\lor(a<b)$。当 $a=b$ 时为真，因为蕴涵两侧本来就是同一个比较。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解。** 按从小到大把参数记为 $b_1,\ldots,b_m$。当 $m>0$，命题 12.6 的格子有 $m$ 个单点、$m-1$ 个内部开区间和两个外部射线，共 $2m+1$ 个。单点非空，内部开区间因稠密而非空，外部射线因无端点而非空。格子两两不交，因此任意两个不同的选取方案得到不同的并。每个格子可选可不选，且命题 12.6 保证恰是这些并能被定义，所以个数为 $2^{2m+1}$。若 $m=0$，全论域是唯一一个格子，非空保证全论域与空集不同；它们分别可用 $x=x$ 与 $\bot$ 定义，正好两个。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解。** $\mathbb Q\cap(0,1)$ 用原来的 $<$ 是稠密线序：两点间的有理中点还在区间中。对其中任意 $q$，$q/2$ 和 $(q+1)/2$ 分别在其左、右且仍在区间内，因此没有端点。$\mathbb R$ 也是 $\mathrm{DLO}$ 模型。包含保序且是单射，按推论 12.5 是初等嵌入。它并不要求每个实数的上下都能找到这个子结构中的点。

对于 $\mathbb Z\subseteq\mathbb R$，用整数 $0,1$ 作参数，取公式 $A(y,z)=\exists x\,(y<x\land x<z)$。在实数中 $A[0,1]$ 由 $1/2$ 作见证，在整数中不成立，故这一个不是初等嵌入。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解。** 把 $a_i\mapsto b_i$ 作为来回构造的初始有限配对。它是一个有限保序双射，所以定理 12.8 的延伸步骤都可从它开始：每轮补进一个尚未配上的域元素和一个尚未出现的值域元素。取并后得到自同构，而且初始配对从未更改。若 $m=0$，初始配对为空即可。

当 $m=2$，可以直接写出函数
$$
f(t)=
\begin{cases}
t-a_1+b_1, & t\le a_1,\\[2pt]
b_1+\dfrac{b_2-b_1}{a_2-a_1}(t-a_1), & a_1<t<a_2,\\[4pt]
t-a_2+b_2, & a_2\le t .
\end{cases}
$$
三段都是有理系数的仿射式，各自斜率为正，按顺序双射到有理数中的 $(-\infty,b_1]$、$(b_1,b_2)$、$[b_2,\infty)$。端点分别由第一、第三段送到 $b_1,b_2$，所以整函数是有理数集上的严格保序双射。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 先比第一坐标的次序下，非空子集先取出现过的最小 $n$，再在这个 $n$ 的第二坐标中取最小者，就得到最小点。按 $2n+i$ 编号是到 $\mathbb N$ 的双射，且每个 $n$ 的两个号码为 $2n,2n+1$，所以保序，序型为 $\omega$。每个点的号码有限，故它只有有限多个前项。

先比第二坐标时，对非空子集先取出现过的最小 $i$，然后在这个 $i$ 的自然数坐标中取最小值，也得到良序。所有 $(n,0)$ 先出现，随后才是所有 $(n,1)$；这就是两份 $\omega$ 的拼接，序型是 $\omega+\omega$。点 $(0,1)$ 已有全部 $(n,0)$ 在它之前，前项无限。序同构会保持每点前段的大小，所以两种良序不同。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 若 $\xi<\alpha$，后继 $S(\xi)$ 是大于 $\xi$ 的最小序数，所以 $S(\xi)\le\alpha$。由命题 13.3，$\sup_{\xi<\alpha}S(\xi)$ 是这些集合的并，包含于 $\alpha$；对每个 $\xi\in\alpha$，因 $\xi\in S(\xi)$，这个并也包含 $\xi$。因此两边相等，$\alpha=0$ 时两边都是空集。

另一公式的结果如下：

- 若 $\alpha=0$，上确界是空并 $0$。
- 若 $\alpha=S(\beta)$，则 $\beta$ 是所有 $\xi<\alpha$ 中的最大元，所以 $\sup_{\xi<\alpha}\xi=\beta$。
- 若 $\alpha$ 为非零极限，则对每个 $\xi<\alpha$，仍有 $S(\xi)<\alpha$，因为不能有 $\alpha=S(\xi)$。于是 $\xi\in S(\xi)$，而 $S(\xi)$ 也是被取并的一项。所以 $\sup_{\xi<\alpha}\xi=\alpha$。

在后继情形，取后继前已有最大项 $\beta$，取后继后新增的最大项是 $\alpha$。两种上确界在这里不同。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 把规则作用在前段函数上：零阶段返回 $0$，后继阶段查看最后一个值并取两次后继，极限阶段取所有此前值的并。为了让递归规则在每个输入前段函数上都有定义，若其中有非序数值可规定返回 $0$；实际递归从零开始，后继和并都封闭于序数，超限归纳表明没有走到这条默认规则。定理 13.5 给出唯一解。

对 $\eta$ 超限归纳证任意 $\xi<\eta$ 都有 $a_\xi<a_\eta$。若 $\eta=S(\beta)$，则 $a_\eta$ 严格大于 $a_\beta$，而此前每项不大于 $a_\beta$。若 $\eta$ 为非零极限，对任意 $\xi<\eta$，有 $S(\xi)<\eta$，因此 $a_\xi<a_{S(\xi)}\le a_\eta$。这就严格递增。有限阶段普通归纳给出 $a_n=2n$；偶数有限序数的上确界为 $\omega$，所以 $a_\omega=\omega$。往后各取两次后继，$a_{\omega+1}=\omega+2$、$a_{\omega+2}=\omega+4$。最后一个位置确在定义域 $\omega+3$ 内。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 若有 $f(\xi)<\xi$，取最小的这样的 $\xi$，令 $\zeta=f(\xi)$。因为 $\zeta<\xi$ 且 $f$ 严格保序，有 $f(\zeta)<f(\xi)=\zeta$，产生更早的反例，矛盾。所以所有 $\xi$ 都满足 $\xi\le f(\xi)$。

若 $f$ 满射却不恒等，令 $\xi$ 为最早的改动点，必有 $f(\xi)>\xi$。更早的 $\eta$ 都被固定，不能映到 $\xi$；$\eta\ge\xi$ 的像至少为 $f(\xi)>\xi$，也不能映到 $\xi$。这与满射矛盾。去掉满射性后，$f:\omega\to\omega$、$f(n)=n+1$ 是严格保序的，但漏掉 $0$ 且不恒等。空序数的唯一自映射是空恒等，结论也成立。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 若全体序数构成集合 $O$，那么只要 $x\in y\in O$，引理 13.2 就给出 $x$ 也是序数，因此 $x\in O$。所以 $O$ 是传递的序数集，它本身就是序数。这样会有 $O\in O$，与序数不能属于自己矛盾。

对已给集合 $S$，用分离公理取 $B=\{\beta\in S:\beta\text{ 是序数}\}$。令 $\delta=\bigcup B$，再取它的后继 $\gamma=\delta\cup\{\delta\}$。对每个 $\beta\in B$，有 $\beta\le\bigcup B<\gamma$。若 $B$ 为空，则 $\gamma=1$，仍满足要求。没有矛盾：后一构造针对一个事先给出的集合，并产出一个不在它里面的序数，不能靠此构造把全体序数先放进同一个集合。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** $A_0$ 是正奇数，且 $g(f(n))=2n+2$。平移坐标 $m=n+2$ 后，一次迭代使 $m$ 变为 $2m$；初始的 $m$ 是至少 $3$ 的奇数。因此
$$
A_k=\{2^k m-2:m\ge3,\ m\text{ 为奇数}\}.
$$
每个 $n+2\ge2$ 都唯一写成 $2^k m$，其中 $m$ 是正奇数。所以 $n\in W$ 当且仅当 $n+2$ 不是 $2$ 的幂；在补集上，$n=2^k-2$（$k\ge1$）总为偶数，$g^{-1}(n)=n/2$。故
$$
h(n)=
\begin{cases}
 n+1,& n+2\text{ 不是 }2\text{ 的幂},\\
 n/2,& n+2\text{ 是 }2\text{ 的幂}.
\end{cases}
$$
按输入 $0,1,\ldots,7$ 排列，输出是 $0,2,1,4,5,6,3,8$。补集输入 $2^k-2$ 的像是 $2^{k-1}-1$；正向支路 $n+1$ 的像为所有不具有这个形式的自然数。这样也可直接核对两支路的像不交且覆盖全体自然数。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 取 $A$ 与有限序数 $n$ 的双射。每个 $\gamma<n+1$ 都是 $n$ 的一个初段或 $n$ 本身，沿包含再沿双射可单射到 $A$。$n+1$ 不能单射入 $A$，否则同双射的逆复合就违反第二章引理 2.3 的有限鸽巢原理。因此 $h(A)=n+1$。当 $A=\varnothing$ 时，序数 $0$ 的确可经空函数注入，而 $1$ 甚至没有到 $A$ 的函数，故 $h(\varnothing)=1$。

若 $A\sim B$，任意序数到 $A$ 的单射都可同该双射复合得到到 $B$ 的单射；逆向使用逆双射。所以两个集合允许注入的序数完全相同，第一个不允许的序数也相同。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 按第二章命题 2.6，可数等价于能单射到 $\omega$。因此 Hartogs 定理直接说明 $\omega_1$ 是最小不可数序数。它非零；若是后继 $S(\alpha)$，则 $\alpha<\omega_1$ 可数，给定单射 $i:\alpha\to\omega$，把旧位置送到 $i(\xi)+1$、把新增位置 $\alpha$ 送到 $0$，便得到 $S(\alpha)$ 到 $\omega$ 的单射，矛盾。所以 $\omega_1$ 为极限序数。这里不需选择。

现在设每项 $\alpha_n<\omega_1$。因为 $\omega_1$ 是极限，$S(\alpha_n)<\omega_1$ 也可数。对每个 $n$，从非空的单射集合中取一个 $j_n:S(\alpha_n)\to\omega$；**为全体 $n$ 同时取得这些单射**是使用选择公理的地方，事实上只用到可数选择。令 $\beta=\bigcup_{n\in\mathbb N}S(\alpha_n)$。对 $\xi\in\beta$，取含 $\xi$ 的第一项的编号 $m(\xi)$，则
$$
\xi\longmapsto \bigl(m(\xi),j_{m(\xi)}(\xi)\bigr)
$$
是 $\beta$ 到 $\mathbb N^2$ 的单射：第一坐标若相同，第二坐标可区分该项内的两个不同序数。$\mathbb N^2$ 可列，所以 $\beta<\omega_1$。同时 $\alpha_n<S(\alpha_n)\le\beta$ 对每个 $n$ 成立，给出严格上界。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 若有选择公理，对满射 $p:E\to B$ 的每个 $b\in B$，原像集 $p^{-1}(\{b\})$ 都非空。选择函数从这个集合中取 $s(b)$，于是 $p(s(b))=b$。反过来，给定非空集合族 $(A_i)_{i\in I}$，取
$$
E=\{(i,a):i\in I,\ a\in A_i\},\qquad p:E\to I,\quad (i,a)\mapsto i .
$$
每个 $A_i$ 非空，所以 $p$ 满射。若有右逆 $s$，必有 $s(i)=(i,a_i)$，取第二坐标即是所求选择函数。标签 $i$ 保证即使两个 $A_i$ 有共同元素，也能明确区分不同原像集。

若 $B=\varnothing$，存在这样的函数 $E\to B$ 就意味着 $E$ 为空，右逆是空函数；若 $I=\varnothing$，上式中的 $E$ 也为空，所得选择函数同样是空函数。两边都没有额外例外。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 考察包含 $S$ 的一切线性无关子集，以包含为序。这个偏序集非空，因为 $S$ 在内。非空链的并包含 $S$；如果链并有一个非平凡的有限线性关系，参与关系的有限多个向量可分别放进链的若干成员。有限个链成员中有按包含关系最大的一个，所以整个有限关系已经在该成员内，与其线性无关矛盾。故链并仍在偏序集中，是链的上界；空链以 $S$ 为上界。

Zorn 引理给出极大线性无关集 $B\supseteq S$。若有 $v\in V\setminus\operatorname{span}B$，则 $B\cup\{v\}$ 仍线性无关：若有限线性关系中 $v$ 的系数非零，可解出 $v$ 是 $B$ 中向量的有限线性组合；若系数为零，则余下关系违反 $B$ 线性无关，除非所有系数都零。因此 $B\cup\{v\}$ 是一个严格更大的允许子集，矛盾。所以 $B$ 张成 $V$，是基。特别地，零空间的空集满足线性无关与张成条件。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解 15.1。** $V_0=\varnothing$，$V_1=\{\varnothing\}$，$V_2=\{\varnothing,\{\varnothing\}\}$。$V_3$ 的四个成员依次可列为
$$
\varnothing,\qquad \{\varnothing\},\qquad
\{\{\varnothing\}\},\qquad \{\varnothing,\{\varnothing\}\}.
$$
所以 $|V_4|=2^4=16$。最后一个成员就是 von Neumann 序数 $2$；它不在 $V_2$ 里，且 $\operatorname{rk}(2)=2$，因此第一次出现于 $V_3$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解 15.2。** 写 $a=\operatorname{rk}(x),\,b=\operatorname{rk}(y)$。按 (15.1)，$\operatorname{rk}(\{x,y\})=\max(a,b)+1$，$\operatorname{rk}(\{x\})=a+1$。再对有序对的两个成员用一次同样的计算，得 $\operatorname{rk}((x,y))=\max(a,b)+2$；即使 $x=y$，秩的最大值仍按此式。对任意 $z\subseteq x$，(15.1) 的取上确界项只会减少，故 $\operatorname{rk}(z)\le a$。幂集的秩因此至多 $a+1$；而 $x$ 本身是幂集的一个成员，故也至少为 $a+1$。所以 $\operatorname{rk}(\mathcal P(x))=a+1$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解 15.3。** 展开两层定义可交换取上确界的顺序，得到
$$
\operatorname{rk}(\bigcup x)
=\sup_{y\in x}\sup_{z\in y}(\operatorname{rk}(z)+1)
=\sup_{y\in x}\operatorname{rk}(y).
$$
若 $\operatorname{rk}(x)=\beta+1$，所有成员秩至多 $\beta$，并且必须有一个成员秩恰为 $\beta$：否则成员秩的后继都不超过 $\beta$，与它们的上确界为 $\beta+1$ 矛盾。故并集秩为 $\beta$。若 $\operatorname{rk}(x)=\lambda$ 是非零极限，成员秩的后继在 $\lambda$ 中无界，成员秩自身也无界；若它们被某个 $\eta<\lambda$ 界住，后继便被 $\eta+1<\lambda$ 界住，矛盾。故并集秩为 $\lambda$。差别在于后继上界必须由某项达到，极限上界来自无界的一串项。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解 15.4。** 由从空集反复取幂集，所有有限层都是有限集，所以 $x\in V_\omega$ 的成员只有有限个。它们的秩小于 $x$ 的有限秩，可递归定义 $b(x)=\sum_{y\in x}2^{b(y)}$，空和为零。对 $x,x'$ 的秩的最大值归纳：它们的成员编码按归纳假设互不混淆；因此两个有限二进制和相等，只能是指数集合相同，于是两个成员集合也相同。基础情形空集唯一。故 $b$ 给 $V_\omega$ 到 $\mathbb N$ 的注入。另一方面所有有限序数都在 $V_\omega$，给反向注入；用 Cantor–Bernstein 定理得到可数无限，没有对任意有限集族作选择。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解 15.5。** 因 $\operatorname{rk}(\alpha)=\alpha$ 对序数成立，$\operatorname{rk}(A)=\sup_{\alpha\in A}(\alpha+1)$。若 $A$ 有最大元素 $\gamma$，则 $\sup A=\gamma$、$\operatorname{rk}(A)=\gamma+1$。若 $A$ 非空且无最大元素，对每个 $\alpha\in A$ 有更大的 $\alpha'\in A$，故 $\alpha+1\le\alpha'\le\sup A$，从而 $\operatorname{rk}(A)\le\sup A$；反向由 $\alpha\le\alpha+1$ 得到。空集两者都为零。若所有序数组成一个集合 $A$，其上确界 $\eta$ 仍是序数，则 $\eta+1$ 也必在 $A$ 中，与 $\eta$ 为上界矛盾。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解 16.1。** $x\subseteq y$ 写作 $\forall z\in x\ (z\in y)$，仅有有界量词，故由命题 16.1 对传递集合绝对。具体反例令 $y=\varnothing$、$a=\{\varnothing\}$、$x=\{a\}$，取 $M=\{x,y\}$。有 $a\in x$ 但 $a\notin M$，所以 $M$ 不传递；全体集合中 $a\notin y$，因此 $x\nsubseteq y$。而在 $M$ 中没有任何元素属于 $x$（唯一那个成员 $a$ 不在 $M$），限制后的全称公式空真。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解 16.2。** 在全体集合中见证唯一为 $\mathcal P(x)$，由练习 15.2，秩为 $\operatorname{rk}(x)+1$。若 $x\in V_\beta$，则 $\operatorname{rk}(x)<\beta$，所以见证秩至多为 $\beta$，因而属于 $V_{\beta+1}$。若 $\beta$ 是非零极限，$\operatorname{rk}(x)+1<\beta$，故见证已经在 $V_\beta$。反例取 $\beta=1$、$x=\varnothing$：见证 $\{\varnothing\}$ 的秩为一，不在 $V_1$。这里比较的是全体集合中的见证是否落入某层，并没有仅从内部表示猜测谁是外部幂集。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** 记序列为 $\lambda_0<\lambda_1<\cdots$，其上确界为 $\lambda$。偶数项和奇数项的两个子序列都仍以上确界 $\lambda$ 为极限。对 $\mathcal A$，用偶数项的旧反射层：任何有限参数元组都落入某个这样的旧层，全体集合中若有见证，由旧层反射先取一个旧层的见证，再用旧层对其子公式的反射确认它在全体集合中也是见证。于是 $\lambda$ 对 $\mathcal A$ 有完整见证性质，定理证明中的结构归纳即给反射。对 $\mathcal B$ 使用奇数项同理。没有假设哪一个偶数层也反射 $\mathcal B$，所以不能把结论写成「每个旧层都反射两份表」。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** 最小非零极限序数是 $\omega$，并且 $\operatorname{rk}(\omega)=\omega$。若把最小秩 $\omega$ 当作能容纳见证的层号，就指向 $V_\omega$；但 $\omega\notin V_\omega$，因为 (15.3) 要求元素的秩严格小于层号。要把见证放进层，须至少取其秩的后继 $\omega+1$。在一般收集步骤中应对所有最小见证秩先取后继，再一起取上确界；单取最小秩本身会在某个最大最小秩达到上确界时漏掉它。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解 16.5。** 在 $V_1=\{\varnothing\}$ 取 $a=\varnothing$。限制到 $V_1$ 后，没有不同于 $a$ 的元素，故否定存在式为真；在全体集合中，$\{\varnothing\}$ 就是一份不同于 $a$ 的见证，所以原公式为假。若只看原始公式的最外形状，它是一个否定，没有任何表面存在式需要检验；于是错误地放过了 $V_1$。对子公式封闭后，$\exists z(z\ne a)$ 被单独列入存在式的见证检查。选层时必须把至少一份不同于 $a$ 的元素保留下来，这样否定步骤才能继承内层真假，从而修复问题。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** 记 $a=\varnothing$、$b=\{a\}$。逐层得
$$
L_0=a,\qquad L_1=b,\qquad L_2=\{a,b\},\qquad
L_3=\{a,b,\{b\},\{a,b\}\}.
$$
最后一层是在 $L_2$ 上取可定义子集，四个子集分别由 $z\ne z$、$z=a$、$z=b$、$z=z$ 给出。其中 $a,b$ 已是 $L_2$ 的元素，故作参数合法。$L_3$ 不只是把有限序数 $0,1,2$ 放起来：$\{b\}$ 还有一个非序数的形状。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** $M$ 只有成员 $b=\{\varnothing\}$，所以仅有两个子集。矛盾式定义 $\varnothing$，恒真式定义 $M$，因此 $\operatorname{Def}(M)=\{\varnothing,M\}$。可是 $b$ 不是这两个集合中的任何一个，所以 $b\in M\setminus\operatorname{Def}(M)$。更直接地，$\varnothing\in b$ 但 $\varnothing\notin M$，故 $b$ 甚至不是 $M$ 的子集。定理 17.1 用过 $a=\{z\in M:z\in a\}$，这里若取 $a=b$，等式右边只得到空集。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 定理 17.1 给出 $L_\alpha\cap\operatorname{Ord}=\alpha$，而 $\alpha\notin\alpha$，故 $\alpha\notin L_\alpha$。同一定理在后继指标上给 $L_{\alpha+1}\cap\operatorname{Ord}=\alpha+1$，其中有 $\alpha$。因各层递增，$\alpha$ 首次出现于 $L_{\alpha+1}$。另一方面，$L_\alpha$ 自身是 $L_\alpha$ 中恒真式所选出的全域，即属 $L_{\alpha+1}$，零层也满足约定。正则公理排除 $L_\alpha\in L_\alpha$，所以它同样不能在更早层出现。这一次用的是全域的定义与正则公理，而不是把 $L_\alpha$ 当成一个序数。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** 用正文的有界序数公式要求 $z$ 是序数，再加上一个存在量词要求有集合 $P$ 满足
$$
\begin{gathered}
\forall u\in P\ \exists r\in z\ \exists s\in z\
(r\ne s\land r\in u\land s\in u
\land\forall w\in u\, (w=r\lor w=s)),\\
\forall r\in z\ \exists!u\in P\ (r\in u).
\end{gathered}
$$
这正是一份把 $z$ 分成二元组的划分。$z=0$ 时取 $P=\varnothing$；$z$ 为任意正偶数时可将相邻的两个元素配为一组，所得划分全由遗传有限集组成，本身也在 $L_\omega$ 里。反之，有限集合若被分成二元块，元素数必为偶数。$L_\omega$ 内的序数都有限，且外层存在有效的偶数划分时见证确实在 $L_\omega$ 内，所以这条公式恰好定义偶数有限序数的集合。它属于 $L_{\omega+1}$，却因自身无限而不在遗传有限集的 $L_\omega$ 中。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** 对 $n\ge2$，单元素集合 $\{n\}$ 不是序数，因为它含 $n$ 却不含 $n$ 的成员 $0$，不传递。因此这些单点与基底 $\omega$ 不重合。$M_S$ 传递：来自 $\omega$ 的元素的成员仍在 $\omega$，而 $\{n\}$ 的唯一成员 $n$ 已在 $\omega$ 中。且所有这些集合都是遗传有限集，故 $M_S\subseteq L_\omega$。

由命题 17.2，$\operatorname{Def}(L_\omega)$ 有一份可数枚举 $D_0,D_1,\ldots$。令
$$
S=\{j+2:j\in\omega,\ \{j+2\}\notin D_j\}.
$$
那么在元素 $\{j+2\}$ 的归属上，$M_S$ 与 $D_j$ 必不同，所以 $M_S\notin\operatorname{Def}(L_\omega)$。但 $M_S\in\operatorname{Def}(M_S)$，由恒真式取本结构全域。这样两个传递集合有 $M_S\subseteq L_\omega$，其可定义子集却没有同向包含关系。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 解答。** 在 $\{0,\ldots,n-1\}$ 上用通常顺序的反序。每层均有限，故其反序仍是良序；加入 $n$ 后，老元素的相对次序不变，但新添的 $n$ 排在所有老元素之前。关系之并就是 $\omega$ 上的反序，没有最小元：$j+1$ 总在 $j$ 之前。正文在极限层从某一相交小层取最小候选，还要保证小层外的元素都排在它后面；仅有相对次序不变并不足以保证这个比较。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解答。** 记 $a=\varnothing$、$b=\{a\}$，则 $L_2=\{a,b\}$，两个新成员是 $c=\{b\}$ 和 $d=\{a,b\}$。在 $L_2$ 内，$\exists u\,(u\in z)$ 只选出非空的 $b$，故定义 $c$；$z=z$ 选出全域，故定义 $d$。可将前一公式排为整个编号表的第一项，使 $c$ 有最小可能的编号；也可令后一公式第一，改由 $d$ 有最小可能的编号。两者互换相对次序，但在两份构造里，后继步都先放完 $L_2$，再放 $c,d$，所以初段性质不受影响。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 解答。** 仍记 $a=\varnothing$、$b=\{a\}$。对 $\{b\}$，树根标签取 $(2,z=y)$，有一个参数 $y$；唯一子节点取 $(1,z=z)$，无参数。先在 $L_1=\{a\}$ 中解释子节点的恒真公式，得到全域 $\{a\}=b$。在 $L_2=\{a,b\}$ 中用 $y=b$ 解释根公式，得 $\{b\}$。对 $\{a,b\}$，一棵只有根的树便够了：标签取 $(2,z=z)$，在 $L_2$ 内解释，直接得全域 $\{a,b\}$。两棵树的根标签第一坐标都是 $2$，所定义的集合则在 $L_3$ 首次出现。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 解答。** $\omega+\omega$ 由两个自然数序列组成，用第一段的 $n$ 编为 $2n$、第二段的 $n$ 编为 $2n+1$ 即得可数性；额外加入一个元素仍可数。故由 (18.1)，$L_{\omega+\omega}$ 和 $L_{\omega+\omega+1}$ 都是可数无限的。两层仍不同：$\omega+\omega$ 是第二层新收入的序数，在第一层不出现。若 $\gamma$ 不可数，$\gamma\subseteq L_\gamma$。倘若 $L_\gamma$ 有一份自然数枚举，给每个 $\delta<\gamma$ 取它出现的最早编号，就将 $\gamma$ 单射到 $\omega$，与不可数性矛盾。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 解答。** 对序数 $\delta$，上章已经说明 $b(\delta)=\delta$。若 $\delta<\gamma$，则在 $\gamma$ 首次出现的那一步，$\delta$ 已是旧成员，必排在 $\gamma$ 之前，所以限制到序数的顺序未改变。

$L_\omega$ 中每个元素都在某个有限层，各有限层是较大层的初段，故任一元素只有有限个前驱。这个无限良序的序型恰是 $\omega$：若更长，编号为 $\omega$ 的项会有无限个前驱。另一方面，对每个自然数 $n$，集合 $\{j\in\omega:n\le j\}$ 在 $L_\omega$ 内可用“$z$ 是序数，且 $z=n$ 或 $n\in z$”和参数 $n$ 定义。它们都是无限集合，互不相同，且都不在 $L_\omega$ 中。故 $L_{\omega+1}\setminus L_\omega$ 作为良序的尾段至少有序型 $\omega$，其前方已有序型 $\omega$ 的初段，总序型至少 $\omega+\omega$。这并不与两个基数相同矛盾，基数不记录这些先后约束。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 题解。** $\omega$ 有自然数共尾集；$\omega^2$ 有 $\omega\cdot n$（$n<\omega$）共尾；$\omega_1+\omega$ 有 $\omega_1+n$ 共尾。三个都是非零极限序数，有限集不能共尾，所以三者共尾性均为 $\omega$。$\omega_1$ 的可数子集均有可数上确界，因此共尾性为 $\omega_1$。$\omega_1+1$ 则由单元素 $\omega_1$ 共尾，故为一。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 题解。** $C_n$ 是非零极限序数的 club 与尾段 $\{\alpha:\alpha\ge\omega\cdot n\}$ 的交；超越任意下界可加 $\omega$，而极限点仍为不小于该下界的极限序数。普通交由所有不小于 $\sup_n\omega\cdot n=\omega^2$ 的极限序数组成。所有 $T_i$ 的普通交是空，因为对任意 $\alpha$ 可取 $i=\alpha$；而对角交是整个 $\omega_1$，因为当 $i<\alpha$ 时 $\alpha\in T_i$ 已由定义立刻成立。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 题解。** $\omega\cdot\xi$ 对 $\xi<\omega_1$ 都可数，且 $\omega\cdot\xi\ge\xi$，所以这些值无界。若 $\alpha<\omega_1$ 是取值集合的非零极限点，取在 $\alpha$ 以下共尾的一列这类值，指标 $\xi_j$ 可选严格递增，因 $\alpha$ 可数只须取可数项。其指标上确界 $\eta$ 可数，是极限；右侧极限连续性给 $\omega\cdot\eta=\sup_j(\omega\cdot\xi_j)=\alpha$，故取值集合闭。这一步若没有连续性，只能得到 $\alpha$ 是某个上确界，不能保证还在取值中。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 题解。** 取偶数编号的 $\{\aleph_{2n}:n<\omega\}$ 和奇数编号的 $\{\aleph_{2n+1}:n<\omega\}$。两者无界于 $\aleph_\omega$，因其唯一可能来自无限项的上确界是 $\aleph_\omega$ 本身，在域外；任一 $\delta<\aleph_\omega$ 下只有有限多这些项，不产生新的非零极限点。因此两者各闭却无交。$\operatorname{cf}(\aleph_\omega)=\omega<\aleph_\omega$，定理所需的正则性不满足。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 题解。** $\alpha=0$ 无须符合任何 $i<0$ 的条件，所以属于对角交。若 $\alpha=\beta+1$，取 $i=\beta$，则 $i+\omega>\alpha$，故排除。若 $\alpha$ 非零极限，任取 $i<\alpha$，由于 $\alpha$ 不可能等于从 $i$ 起的有限后继，所有 $i+n<\alpha$，所以 $i+\omega=\sup_n(i+n)\le\alpha$。故对角交恰是零与所有非零极限序数。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 题解。** 对任意 club $D$，$C\cap D$ 仍是 club，故有 $\alpha\in S\cap(C\cap D)$；于是 $S\cap C$ 与每个 $D$ 相交而驻。取 $C$ 为任意指定下界以上的尾段，得到任意尾部的结论。这并未要求两个一般驻集的交仍驻，关键在其中一方是 club。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 题解。** $\omega,\omega_1$ 是小于 $\omega_2$ 的无限正则基数，所以命题 20.1 分别给出驻性。任何序数的共尾性唯一，故两个集合没有公共点。由此可见，「两者都与每个 club 相交」不意味着它们在同一 club 里能选到同一个相交点，也不意味着一个驻集可以拿来作另一个的 club 测试。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 题解。** 若压低函数单射，每个非空纤维只有一点，不可能驻（点上面的 club 尾段避开它）。Fodor 却要求有一个驻纤维，所以不存在。反过来，在后继序数的集合上取 $f(\beta+1)=\beta$，它压低且单射。该域虽无界，却被非零极限序数的 club 完全避开，所以没有矛盾。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 题解。** 每个 $S_i$ 都可用某个 $C_i$ club 避开。对角交仍是 club，且任一在其中的 $\alpha$ 对每个 $i<\alpha$ 都在 $C_i$，故不可能同时在任何这样的 $S_i$ 中。于是对角并非驻。取 $S_i=\{i+1\}$，每个单点非驻，对角并却恰包含所有后继序数，从而无界。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 题解。** $S$ 是 club 也驻；把定理 20.3 用在 $\lambda=\omega$、$\kappa=\omega_1$，得 $S=\bigsqcup_{\xi<\omega_1}S_\xi$，每份驻。给任意非零 $\nu\le\omega_1$，选满射 $f:\omega_1\to\nu$，把所有 $f(\xi)=j$ 的 $S_\xi$ 合在一起作为第 $j$ 份。每份至少含一个驻集，故仍驻；满射加上合并全部指标保证不漏点，而不是只拿出 $\nu$ 份后把余下点留在外面。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** 对任意非空有限条件 $p$，取 $n=1+\max\operatorname{dom}(p)$，用 0 填满 $\{0,\ldots,n-1\}$ 中尚未指定的位；空条件本身也在子偏序内。所以子偏序 $Q$ 稠密。若 $H$ 在 $Q$ 泛型，取 $G=\{p\in\mathbb P:\exists t\in H,\ t\le p\}$，有向性与向弱闭合由 $H$ 得到。对任一旧稠密集 $D\subseteq\mathbb P$，集合 $D'=\{t\in Q:\exists p\in D,\ t\le p\}$ 在 $Q$ 稠密，因可先加强到 $D$，再加强成初始片段。$D'\in M$，故 $H$ 遇到它，对应的 $p$ 进入 $G$。不必也不能假定 $D\cap Q$ 本身一定稠密。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** 设 $s$ 长度为 $\ell$。对每个 $N$，令 $D_N$ 由已经在某段位置 $m,m+1,\ldots,m+\ell-1$（$m\ge N$）写好 $s$ 的有限条件组成。这是旧模型中的集合，且给定任意有限条件总能把整段选在它的定义域之后，于是无冲突地延长到 $D_N$。泛型滤子遇到每个 $D_N$，合并得到的序列因此在任意靠后处都能读到一个完整的 $s$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 令 $D$ 由那些已经包含一个不在 $T$ 中的初始字符串的条件组成。它属于 $M$，且任给条件，先填成为一条初始字符串，再按假设延长到一个不在 $T$ 的字符串，因此 $D$ 稠密。泛型的合并序列延长 $D$ 中被遇到的条件，故至少有一个初始字符串不在 $T$。而无限支要求每个初始字符串都在树中，结论不依赖自然数编码以外的数据。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** 若 $F$ 是乘积滤子，投影在第一坐标向弱闭合：给 $(p,q)\in F$ 与 $p\le p'$，则 $(p',q)$ 更弱，仍在 $F$；有向性从任取两份见证的共同加强得到。若 $D$ 在第一份偏序中稠密，$D\times\mathbb P$ 在乘积中稠密且属于 $M$，所以投影遇到 $D$。第二坐标同理。对重复对 $(c,c)$，在乘积中取旧稠密集：某个共同定义的坐标两份值不同。给定两份有限条件，在两定义域之外取同一新坐标分别填 0、1 即可延长到它；然而同一序列的两份有限片段绝不能满足它。故两个坐标分别泛型并不蕴含这对数据联合泛型。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 从命题 21.1 的下降链取该初始条件为 $p_0$，合并其泛型滤子即得到延长 $p_0$ 的 Cohen 序列，故它落在指定的柱集。反过来，每个非空柱集 $[p]$ 也含一个旧模型里的序列：保留 $p$ 的位，所有其他位填 0。该序列可由 $p$ 在传递模型中定义，故不是 Cohen 序列。于是泛型集合虽然每个柱集都遇到，却没有任何一个非空柱集完全包含在其中；作为非空集合它不是开集。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解答。** 若 $p(n)=1$，则 $(\check n,p)\in\dot c$。任一 $q\le p$ 都迫使 $\check n=\check n$，故它用这一项作 (22.2) 的见证。这里的自等可由定义递归核对：对每个更低的 $\check m$，其自等在所有条件下成立；用 $(\check m,1_{\mathbb P})$ 即验证检验 $\check n\subseteq\check n$ 中的各项成员关系。若 $p(n)=0$，保留该位；若尚未定义该位，则加强到填 0 的 $q\le p$。取含 $q$ 的泛型滤子，它也含 $p$，但 $n\notin\dot c^G$。由原子真值引理的正确性，$p$ 不可能迫使该成员关系。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解答。** 对任意 $r_0\le p$，先用题给稠密性取得 $q\le r_0$ 且 $q\Vdash\tau\in\sigma$。再用 $q$ 迫使成员关系的定义，式 (22.2) 相应见证集在 $q$ 以下稠密，取一个 $u\le q$ 和一份见证 $(\rho_0,r)\in\sigma$，使 $u\le r$ 且 $u\Vdash\tau=\rho_0$。这样 $u$ 也属于 $p$ 的见证集并且 $u\le r_0$。由于 $r_0$ 任意，$p$ 的见证集稠密，故 $p\Vdash\tau\in\sigma$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解答。** $\check0$ 是空名称，所以任何条件都迫使 $\check0=\check0$（两个包含条件皆为空）。因此任何条件都迫使 $\check0\in\check{\{0\}}$，直接用唯一一项 $(\check0,1_{\mathbb P})$ 即可。检查 $\tau\subseteq\check{\{0\}}$ 时，两个待查子名称都是 $\check0$，故空条件已迫使包含。反方向只要检查 $\check0\in\tau$：从任意条件都可加强到一条决定第 0 位的条件 $u$，它强于 $p_0$ 或 $p_1$，以对应项 $(\check0,p_i)$ 作为 (22.2) 的见证。因此空条件已经迫使此成员关系，也就迫使反向包含。合起来得到所求等号；要求的是见证集稠密，不要求选择某一个固定的 $p_i$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解答。** 取 $\dot G=\{(\check p,p):p\in\mathbb P\}$，由旧模型内的名称递归和替代可知 $\dot G\in M$。取值时每个 $\check p$ 给 $p$，它被纳入当且仅当配对条件 $p$ 在滤子里，故 $\dot G^G=G$。这证明 $G$ 在扩展中。若在 Cohen 情形有 $G\in M$，联合公理和传递性就给 $\bigcup G\in M$，与上一章的新序列结论矛盾。旧模型知道名称的清单，却不包含哪份滤子实际被选到了。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解答。** 取 $\tau=\{(\check{\{0\}},p_1)\}$。$\check0$ 的名称秩是 0、$\check{\{0\}}$ 的名称秩是 1，因此 $\rho(\tau)=2$。若 $p_1\in G$，唯一子名称被选入，$\tau^G=\{\{0\}\}$，普通集合秩为 2。若 $p_0\in G$，它与 $p_1$ 不相容，所以 $p_1\notin G$，这份名称取值为空集，秩为 0。名称秩不看将来哪些条件被滤子选中，因此两种取值都由同一个秩上界控制。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解答。** 若对每份名称 $\tau$ 都有 $p\Vdash\varphi(\tau)$，则其下所有条件都迫使相应实例，故没有 $q\le p$ 能迫使某份实例的否定。这样没有任何 $q\le p$ 能迫使 $\exists x\,\neg\varphi(x)$：若能，至少会在 $q$ 以下找到带否定见证的加强，与前述矛盾。因此 $p$ 迫使全称。反之，若某个 $\tau$ 有 $p\nVdash\varphi(\tau)$，稠密判据给 $q\le p$，其下没有迫使该实例的条件，即 $q\Vdash\neg\varphi(\tau)$。用固定见证 $\tau$，$q$ 已迫使 $\exists x\,\neg\varphi(x)$，故 $p$ 不能迫使全称。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解答。** 在每个泛型扩展里，$0$ 或在所取的自然数子集中，或不在其中，故由 (23.3)，空条件迫使所写析取。令 $p_i=\{(0,i)\}$（$i=0,1$）；含 $p_1$ 的泛型中 $0$ 在子集里，含 $p_0$ 的泛型中不在，而两类泛型都可分别从相应初始条件构造。因此 $p_1$ 迫使正项、$p_0$ 迫使否定项，而空条件两项都不迫使。析取是真的，与旧条件尚未决定哪一支，并不冲突。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解答。** 所求名称可取 $\tau=\{(\check 0,p_1)\}$。含 $p_0$ 的泛型不含 $p_1$，取值为空集即 0；含 $p_1$ 的泛型取值 $\{0\}$ 即 1。选择的谓词可写为
$$
(0\notin\dot c\land x=\check0)\ \lor\ (0\in\dot c\land x=\check1).
$$
决定第 0 位的条件稠密，故每个泛型都遇到这两条之一，取 $\tau$ 正好给所要求的值。若固定旧整数 $n$，在第一支为了满足谓词须 $n=0$，第二支须 $n=1$，没有共同选择。最大原则选择的是一个名称，不是同样的旧整数。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解答。** 对每个 $n$，能在某个 $k>n$ 处填 1 的条件稠密：在有限定义域之外选新位即可。这个集合在 $M$ 中，任一泛型皆遇到它，因此其扩展中对每个 $n$ 都有这样的 $k$；由 (23.3) 空条件迫使该断言。反过来，任取固定的旧 $k>n$，初始条件 $\{(k,0)\}$ 可延伸到泛型，且使 $k\notin\dot c^G$。所以没有这个固定 $k$ 由空条件保证。最大原则对固定 $n$ 给的是 $k$ 的名称，例如表示在扩展中找到的最小后继 1 位，名字可以依所遇的分支取不同值。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解答。** 若 $p$ 迫使析取，任取 $q\le p$，从 $q$ 出发造一个外部泛型。其扩展中至少一支为真，由真值引理在这个滤子中找一条迫使该支的条件，再与 $q$ 共同加强，就在 $q$ 以下找到迫使某支的条件。故这样的条件稠密。反之，若该集合在 $p$ 以下稠密，每个含 $p$ 的泛型都会遇到其中一条，相关分支在扩展中为真。用 (23.3) 即得 $p$ 迫使析取。只知道有一个加强迫使一支时，泛型可能走另一条不相容支，完全不遇到该加强。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**练习 24.1 解答。** 可取名称 $\dot u=\{(\check0,p_0),(\check1,1_{\mathbb P}),(\check2,p_1)\}$。按并集的一般构造，0 的条目只在 $p_0$ 及它的加强下出现，2 只在 $p_1$ 及它的加强下出现，1 在任一支都出现；重写成 $\dot u$ 并不改取值。泛型必决定第 0 位，所以当 $p_0\in G$ 时 $\dot u^G=\{0,1\}$，当 $p_1\in G$ 时 $\dot u^G=\{1,2\}$。用分离公式 $x=\check1$ 保留条目 (24.1) 后，在两种情形均取值为 $\{1\}$，也可用 $\check{\{1\}}$ 作为这个结果的更短名称。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**练习 24.2 解答。** $\check\omega$ 的条目是 $(\check n,1_{\mathbb P})$，所以 $B_{\check\omega}=\{(\check n,q):n\in\omega,\ q\in\mathbb P\}$。用以前的 $\dot c=\{(\check n,q):q(n)=1\}$，它正是属于 $M$ 的一个 $B_{\check\omega}$ 子集。于是幂集名称中包含 $(\dot c,1_{\mathbb P})$，取值的幂集中自然有新的子集 $\dot c^G$。任何旧模型中的 $\omega$ 子集仍在扩展里并仍是它的子集，但 $\dot c^G\notin M$，故 $\mathcal P(\omega)^M\subsetneq\mathcal P(\omega)^{M[G]}$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**练习 24.3 解答。** 任意大的 1 由泛型性保证，所以对每个 $n$，有唯一严格大于 $n$ 的最小见证 $k$。在扩展中对此定义用替代（将结果取为有序对 $(n,k)$），得到图。还可在旧模型中直接取名称
$$
\{(\check{\langle n,k\rangle},p):
 n<k,\ p(k)=1,\ \text{且对所有 }n<i<k\text{ 有 }p(i)=0\}.
$$
被选中的有限条件保证 $k$ 的确是最早位置。反过来，若序列的最早位置是 $k$，这些要求只涉及有限个位，合并序列的相应有限片段属于泛型滤子，故该有序对一定被读出。两种构造得到同一个集合。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**练习 24.4 解答。** 索引为 $0,1,2$。若 $p_0\in G$，索引 0 和 1 都给 $7$，索引 2 没有定义；得到从 $\{0,1\}$ 向 $\{7\}$ 的满函数，$7$ 最早出现在 0。若 $p_1\in G$，索引 0 没有定义，1 给 $7$、2 给 $9$；得到从 $\{1,2\}$ 向 $\{7,9\}$ 的满函数，最早索引分别是 1、2。保证良序时，关注的是每个值在已进入的名称索引中的第一次出现，而不是假定原有索引全部进入，也不是假定不存在重复值。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**练习 24.5 解答。** 设扩展中的满函数为 $f:\omega\to\lambda$。对每个 $\alpha<\lambda$ 取最小的 $n$ 满足 $f(n)=\alpha$，这个数存在并唯一。用已经验证的替代形成所得函数 $\lambda\to\omega$；不同的 $\alpha$ 不可能从同一个 $n$ 读出，所以它是单射。$\lambda$ 仍是原来的那份序数，成员和次序均未更动；新的是旧模型里没有的函数，因此它在扩展中可以变为可数。不添新序数并不限制新增函数对序数大小的比较。

</div>

## 第二十五章

[返回章末习题](25_ccc_preservation_and_many_cohen_reals.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**练习 25.1 解答。** 在 $M$ 中固定一个从 $\mathbb P$ 到 $\omega$ 的单射（若 $\mathbb P$ 有限，同样可以取）。将它限制到任意旧反链，仍是单射，所以旧反链至多可数，满足 ccc。若扩展有满射 $\omega\to\omega_1^M$，取其名称和迫使满射的条件。逐坐标限制引理把值域放进一个在 $M$ 中可数的并集：对每个自然数取一份旧可数集，在 $M$ 中作可数并。它不能覆盖旧的 $\omega_1^M$；遗漏的序数在扩展里没有消失，故新满射不可能存在。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**练习 25.2 解答。** 在 $M$ 中固定 $\alpha\in I$，对每条 $b\in(2^\omega)^M$ 取以 $\{\alpha\}\times\omega$ 为定义域的条件 $p_b$，令 $p_b(\alpha,n)=b(n)$。若 $b\ne b'$，至少一个 $n$ 上的值不同，因此 $p_b,p_{b'}$ 没有共同延长。这给出一条旧反链，且在 $M$ 中由康托定理不可数。这里所有支撑都是同一个可数集；「每个固定支撑只有有限种赋值」已经失败，甚至不必等到找出不同支撑的 Δ 系统。即使将共同定义域视为根，根上也可能有不可数种赋值，不能再靠有限分组得到共同赋值。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**练习 25.3 解答。** 取 $f$ 的名称和泛型中一个迫使其定义域为 $\omega$、值取在 $\lambda$ 的条件。引理 25.1 给出 $M$ 内整族可数集 $(B_n)_{n<\omega}$。在 $M$ 中取并集 $B$；选择公理使这个并集可数，式（25.1）给出 $f(n)\in B$。但值域约束不决定顺序：单枚 Cohen 实数对应的二值列从一开始就取值于旧集合 $\{0,1\}$。若整列属于 $M$，在那里用分离抽出取值为 1 的位置，就会得到旧实数，与 Cohen 实数的新性矛盾。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**练习 25.4 解答。** 若有共尾列，先取它的名称与迫使其为 $\lambda$ 中共尾列的条件。以该条件应用逐坐标限制，取旧可数集 $B=\bigcup_{n<\omega}B_n\subseteq\lambda$。在 $M$ 中，任何大小至多 $\aleph_0$ 的子集都不能在共尾性为 $\omega_1^M$ 的序数中无界，所以有旧 $\gamma<\lambda$ 为 $B$ 的上界。无论 $\lambda$ 是不是基数，这个序数比较在扩展中仍成立。列的每项都落在 $B$，也就不可能共尾。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**练习 25.5 解答。** 固定旧实数 $a\subseteq\omega$。所需稠密集是所有已在某个 $(\alpha,n)$ 处取值 $1-\mathbf 1_a(n)$ 的条件。它在 $M$ 中由 $\alpha,a$ 分离定义；任意有限条件总留有未定义的 $(\alpha,n)$，在那里加上相反的值即可。泛型 $G$ 遇到该稠密集，因此对应的 $c_\alpha$ 与 $a$ 不同。这对每个旧 $a$ 分别成立，因为泛型的定义已经要求遇到每个属于 $M$ 的稠密集；证明不依赖先排一个旧实数名单，更不需要这个名单本身属于 $M$。

</div>

## 第二十六章

[返回章末习题](26_countably_closed_forcing_and_ch.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**练习 26.1 解答。** 令 $p_n$ 的定义域为 $\{0,\dots,n-1\}$，每点值均为 $0$，其中 $p_0=\varnothing$。整列由 $n$ 作递归并用替代收集，确实属于 $M$。条件加了新位置，故 $p_{n+1}\le p_n$。若 $q$ 是共同下界，就必须为每个位置 $k$ 包含 $p_{k+1}$ 在该处的赋值，所以 $\operatorname{dom}(q)$ 包含整个 $\omega$，不可能有限。这不只是在外面找到一条反例；下降列已在旧模型里。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**练习 26.2 解答。** 记 $\delta=\omega_1^M$。每个 $\alpha<\delta$ 在 $M$ 中已有单射到 $\omega$，原函数在扩展里仍然单射，所以扩展的 $\omega_1$ 不会小于 $\delta$。若它大于 $\delta$，则 $\delta$ 在扩展里可数且无限，可以取满射 $f:\omega\to\delta$。这是一条 $\omega$ 长的序数列，故属于 $M$；对旧函数「定义域为 $\omega$ 且满到 $\delta$」只量化相关旧集合的成员，在传递模型间绝对。于是 $M$ 已有这样的满射，矛盾。故两者相等。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**练习 26.3 解答。** 从外部取一份无重复枚举 $(\alpha_n)_{n\in\omega}$ 覆盖 $\delta$，并固定 $x_0\in X$。令 $p_n$ 把 $\alpha_0,\ldots,\alpha_{n-1}$ 全填为 $x_0$；虽用外部枚举来描述这个构造，但每个 $p_n$ 是有限个旧有序对的集合，由 $M$ 的配对、公理并集等构成，故是旧条件。任何共同下界都要覆盖整个 $\delta$，不符合「在 $M$ 中定义域至多可数」。这条整列不可能属于 $M$；否则在 $M$ 中把它的定义域作可数并就会证明 $\delta$ 可数。第 26.2 节只对旧模型内的整列断言有下界。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**练习 26.4 解答。** 若 $A=\varnothing$，没有定义域为 $\omega$ 的这样的函数。若 $A$ 非空，在 $M$ 中选择一个从某个旧序数 $\lambda$ 到 $A$ 的双射 $e$，扩展中它仍是同一个双射。给定 $f$，构成序数列 $u(n)=e^{-1}(f(n))$。定理 26.1 说 $u\in M$，并且对每个 $n$，$u(n)<\lambda$。在 $M$ 中用替代组成 $v(n)=e(u(n))$；它与 $f$ 同定义域且逐项相等，因而 $f=v\in M$。依赖的是一个事先固定的旧值域，不是将任意扩展对象未经编码就视为旧序数。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**练习 26.5 解答。** 在 $M$ 中取双射 $e:\kappa\to X=(2^\omega)^M$。扩展中 $e$ 还是双射到同一个 $X$，而 $X$ 仍是全体二值实数。由定理 26.2，$M[G]$ 有来自旧 $\delta=\omega_1^M$ 的满射到 $X$，且 $\delta$ 仍是 $\omega_1^{M[G]}$。故 $\kappa$ 在扩展里与 $X$ 等势，其基数恰为 $\aleph_1$；恰等而非仅给上界，是因为康托定理使 $X$ 不可数。旧模型 $\neg\mathrm{CH}$ 意味着 $\kappa>\delta$，故这次下降确实消掉一个旧基数地位。如 $\mathbb C_X$ 在 $M$ 中满足 ccc，定理 25.2 保证 $\kappa$ 仍为基数，与上述下降矛盾。

</div>

## 第二十七章

[返回章末习题](27_countable_elementary_hulls_and_club_shooting.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 虽然 $p\subset q$，但 $q\cap4=\{1,2,3\}\ne p$，所以 $q$ 不末端延长 $p$；由最大元大小，反向也不可能，因此两者不相容。$\{1,3,5,7\}$ 则同时延长 $p$ 与 $\{1,3,5\}$。后两个截断分别在最大元 $3,5$ 以内保持原样，区别在于只能加末尾的新点，不能在旧末端以下插点。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 取共同种子 $\{\kappa\}\cup\{a_n:n\in\omega\}$，最好也加入 $S$ 与迫使偏序。这个种子在基模型里可数；每个 $N_\alpha$ 都由它连同所有小于 $\alpha$ 的序数取同一套有限元数函数的闭包。因此每一份 $N_\alpha$ 已经包含全部 $a_n$，不是在不同 $\alpha$ 上分批放入。$f(\alpha)=N_\alpha\cap\kappa$ 的固定点仍为 club；与 $S$ 相交获得的 $\delta$ 及 $N_\delta$ 就符合要求。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 若所有条件为空，空集是下界；若最大元最终不再增加，末端延长规则使条件最终固定。否则最大元的上确界 $\delta$ 是 $\kappa$ 下的可数极限。闭性使 $\delta\in S$；将条件的并加上它，得到可数闭有界条件，在任何较低的极限点处可用某个已稳定的初始段验证闭性。反向，若 $\delta\notin S$ 却是极限点，从 $S\cap\delta$ 中选一条严格递增、共尾于 $\delta$ 的序列 $(\alpha_n)_n$。其有限初始段组成可数下降链。任何共同延长都必须包含全部 $\alpha_n$，因闭性也须包含 $\delta$，与条件须包含在 $S$ 中矛盾。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 令一个集合要求末端是非零极限序数，另一个要求末端是后继序数。两类末端在 $\kappa$ 中都无界，从任何条件都能添一个足够大的相应元素，故两集合各自稠密。但没有一个非空条件的末端同时属于两类，交为空；两者也均非向加强封闭，因为一次末端延长便可把末端换成另一类。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 若 $C_G$ 是旧集合，它作为 $\kappa$ 的子集在旧模型里也闭且无界：无界性逐个检验 $\kappa$ 下的序数，闭性逐个检验所有在 $\kappa$ 下的极限点，两条都只用旧集合与序数次序。$\kappa$ 没有改变，所以它将是旧的 club，且包含在 $S$ 里，违反补集的驻性。$C_G$ 无界于不可数的 $\kappa$，不是一个可数序数列，不受定理 27.3 对短序列的限制。

</div>

## 第二十八章

[返回章末习题](28_master_conditions_properness_and_stationary_sets.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 若 $q'\le q$，任何 $r\le q'$ 也满足 $r\le q$，所以对每个 $D\in N$，它与某个 $D\cap N$ 中的条件相容，预稠密性不变。若 $q$ 加强了每个这类 $D$ 中至少一个 $d\in N$，则任意 $r\le q$ 也加强该 $d$，本身就是共同加强，从而直接得到每个 $D\cap N$ 在 $q$ 下预稠密。这是找到主条件的一种充分方法，不是说每个主条件都需要逐个加强见证。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 给定 $p\in N\cap\mathbb P$，在基模型内将 $N$ 中所有稠密集枚举成一列，从 $p$ 出发；在第 $n$ 步由初等性取一个 $N$ 内的条件，既加强前项又在第 $n$ 个稠密集里。循环得到的每项都在 $N$，但这列整体只需在基模型 $M$ 内。可数闭性在 $M$ 内给共同下界 $q$，它逐个加强这些 $N$ 内见证，故是主条件。没有要求 $q$ 或下降列本身属于 $N$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** $[\omega+1,\kappa)$ 是包含于 $S$ 的 club，故适当。有限初始段 $\{0,1,\ldots,n\}$ 成下降链，而任何共同延长都必须将 $\omega$ 加为极限点，所以整个偏序不闭。另一方面，取非空条件且最大元严格大于 $\omega$ 的子偏序。它稠密，因为可在末端加进足够大的点。对其中任意下降链，若最大元最终固定则取最终条件；否则其上确界仍大于 $\omega$，因此可作为允许的封顶点，给出仍在子偏序内的下界。故该稠密子偏序可数闭。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** $S_0\cap S=S_0$ 在基模型中驻，按推论 28.4 仍驻；$S_1\cap S=\varnothing$，所以新的 $C_G\subseteq S_0$ 使 $S_1$ 不驻。定理 27.3 已给 $\omega_1$ 不变，没有因这一项驻性变化而发生可数塌缩。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 任选 $s\in S$，令 $T=(\kappa\setminus S)\cup\{s\}$。它包含旧驻集 $\kappa\setminus S$，故在基模型中驻；它与 $S$ 恰相交于 $s$，也含不在 $S$ 的元素，满足两项要求。在扩展中取 $C_G\cap[s+1,\kappa)$，这是两条 club 的交，仍为 club。其点全在 $S$ 且都不等于 $s$，故与 $T$ 不交。这也明确说明判定用的是 $T\cap S$ 是否驻，而不只是两个集合是否有公共元素。

</div>
