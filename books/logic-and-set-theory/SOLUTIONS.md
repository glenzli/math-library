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
