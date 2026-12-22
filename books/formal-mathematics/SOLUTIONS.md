# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** $k=0$ 时两边都是 $1$，$k=1$ 时两边都是 $2$。对任意整数 $r\ge2$，令 $k=r-1$，则 $k\ge1$。证明链中的第一个比较现在是严格的，因为
$$
\bigl((k+1)+(k+1)\bigr)-\bigl((k+1)+1\bigr)=k>0.
$$
再用命题 1.1 比较后两个量，得到
$$
r+1=(k+1)+1<(k+1)+(k+1)\le 2^k+2^k=2^r.
$$
所以原不等式只在 $k=0,1$ 时取等号。换回 $n=k+1$，$n\le 2^{n-1}$ 只在 $n=1,2$ 时取等号。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 纸上写出的命题类型是 `∀ n : Nat, 1 ≤ n → n ≤ 2 ^ (n - 1)`。文件中定理的类型是 `∀ k : Nat, k + 1 ≤ 2 ^ k`，这里把绑定变量改名为 `k`，以区分两种编号。

由文件中的定理推出带前提的陈述：任取 $n\ge1$，令 $k=n-1$。因为 $n\ge1$，在 `Nat` 中有 $(n-1)+1=n$，故 $k+1\le2^k$ 就是 $n\le2^{n-1}$。

反过来，任取自然数 $k$，令 $n=k+1$。此时 $n\ge1$，且 $(k+1)-1=k$，所以应用带前提的陈述就得到 $k+1\le2^k$。

若删去前提，新增的 $n=0$ 情形使用的是截断减法：`0 - 1` 为 `0`，不等式变成 $0\le2^0=1$。它仍然为真，但不对应任何从 $1$ 开始编号的区间。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** `ih` 的类型是 $n+1\le2^n$，而后继分支的目标是 $n+1+1\le2^{n+1}$。`h₂` 的左端是 $(n+1)+(n+1)$，不是目标左端；要使用 `h₂`，先要用 `h` 证明 $n+1+1\le(n+1)+(n+1)$。最后的等式处理右端，将 $2^n+2^n$ 与目标所需的 $2^{n+1}$ 接起来。

分支里的 $n=2$ 时，原定理的参数在这个实例中是后继 $3$。链上的四个量依次是
$$
2+1+1=4,\qquad (2+1)+(2+1)=6,\qquad
2^2+2^2=8,\qquad 2^{2+1}=8.
$$
因此整条链在此实例中是 $4\le6\le8=8$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 初始长度是 $L=4$。只用粗上界时，需要
$$
\frac{4}{2n}<\frac1{10},
$$
即 $n>20$。$n=20$ 时上界恰好等于 $1/10$，不能凭这个上界保证严格小于。因此最小编号是 $21$，对应 $20$ 次折半。

用精确半长上界时，需要
$$
\frac{4}{2^n}<\frac1{10},
$$
即 $2^n>40$。二的幂随非负整数指数严格递增，而 $2^5=32$、$2^6=64$，所以最小编号是 $6$，对应 $5$ 次折半。这两个编号都是从相应上界得到的保证，并不表示实际误差一定要到那时才达标。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 两个关于核查结果的说法都不成立。`#check` 查询 `two_pow_ge_succ` 的类型；它的参数是自然数，结论是不等式 `n + 1 ≤ 2 ^ n`，没有区间变量或实数长度。`#print axioms` 的报告未列出 `sorryAx`，说明该定理不依赖这种占位公理，但它仍列出了 `propext` 和 `Quot.sound`。

长度不等式本身成立。编号 $j$ 的区间已经折半 $j$ 次，对应原编号 $n=j+1$。于是由命题 1.3 得
$$
D_j=L_{j+1}=\frac{L}{2^j}\le\frac{L}{j+1}.
$$
这个推导还使用了实数区间的长度公式和正数取倒数时的比较；它们不在该 Lean 声明中。纸笔上成立与已由这份文件核查，是两回事。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1**

**证明。** 任取自然数 $n$。为证明蕴含，临时假设 $n\in A\land n\in C$，由合取消去分别得到 $n\in A$ 和 $n\in C$。将已知的全称条件用在 $n$ 上，得到 $n\in A\to n\in B$，再用 $n\in A$ 得到 $n\in B$。把 $n\in B$ 与先前保留的 $n\in C$ 合在一起，得到 $n\in B\land n\in C$。

这时解除临时假设 $n\in A\land n\in C$，得到所需的蕴含。原先给定的全称条件并未对这个任取的 $n$ 加上特殊限制，因此可以作全称引入。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2**

暂取原存在命题的见证 $a$，由 $a\in A\land a\in B$ 分别得到 $a\in A$ 和 $a\in B$。两次以 $a$ 为见证作存在引入，再作合取引入，就得到所需的合取。结论中不含局部名字 $a$，可以结束存在消去。

逆命题不成立。取 $A=\{0\}$、$B=\{1\}$。以 $0$ 为见证可证有自然数属于 $A$，以 $1$ 为见证可证有自然数属于 $B$。然而，若同一个自然数 $a$ 同时属于两集合，就有 $a=0$ 和 $a=1$，推出 $0=1$，矛盾。两个存在命题各有见证，不等于它们有公共见证。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3**

$A$ 非空意味着存在自然数 $a$ 属于 $A$。在存在消去的局部推导中，暂取这样的 $a$。将受限的全称条件展开并用在 $a$ 上，得到 $a\in A\to P(a)$；结合 $a\in A$，得到 $P(a)$。于是 $a$ 满足 $a\in A\land P(a)$，可作为 $\exists n\in A,\ P(n)$ 的见证。这个结论不含局部名字 $a$，所以可以结束存在消去。

去掉非空条件，取 $A=\varnothing$，例如令 $P(n)$ 为 $n=0$。受限的全称命题成立：任取 $n$，假设 $n\in A$ 就得到矛盾，从而得到 $P(n)$。但没有任何自然数属于 $A$，故受限的存在命题不成立。

即使保留非空条件，逆向也不成立。取 $A=\{0,1\}$，仍令 $P(n)$ 为 $n=0$。数 $0$ 是存在命题的见证，但 $1\in A$ 且 $1\ne 0$，所以全称命题不成立。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4**

对第一个式子，任取自然数 $n$，暂设 $n\in A$。选 $m=n$，则 $m$ 属于 $A$，并且 $m=n$ 由相等的自反性成立。引入受限的存在命题，解除 $n\in A$ 的临时假设，再作全称引入。这个证明没有先从 $A$ 中挑一个元素，因此不要求 $A$ 非空。

第二个式子成立当且仅当 $A$ 恰有一个元素。若式子成立，其见证 $m$ 属于 $A$，并且每个 $n\in A$ 都满足 $m=n$，所以 $A$ 只有元素 $m$。反过来，若 $A$ 恰有一个元素 $a$，选 $m=a$。任取 $n\in A$，由元素的唯一性知 $n=a$，所以 $m=n$；这就验证了该见证。

因此，第一个式子在三个给定的集合上都成立。第二个式子在 $\varnothing$ 上不成立，因为没有元素可作见证；在 $\{0\}$ 上成立，见证是 $0$；在 $\{0,1\}$ 上不成立，因为 $0$ 和 $1$ 是两个不同的元素。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5**

1. 在 `and_swap` 中，`intro h` 之后的目标是 `Q ∧ P`。`h.left` 的类型是 `P`，`h.right` 的类型是 `Q`，按这个次序组成的是 `P ∧ Q`，不是目标要求的 `Q ∧ P`。声明中没有把任意的 `P` 和 `Q` 当作同一个命题。
2. 在 `all_to_one` 中，结论要求一个类型为 `P 0` 的证明项。将 `h` 应用到 `1`，得到的项却属于 `P 1`。给定的全称证明仍然足以证明原结论，但必须把它用在 `0` 上，而不是提交在 `1` 处取得的证明。
3. 在 `has_successor_witness` 中，`n` 本身是自然数，因而满足见证的类型要求。不过选它之后，第二项须证明 `n = n + 1`。两边不是同一个自然数表达式经定义化简所得的项；在 $n=0$ 的实例中，两边更分别是 $0$ 和 $1$。因此 `rfl` 不能完成这项证明。原见证 `n + 1` 则使两边都是 `n + 1`。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 按定义 3.1，$A(a)$ 是把谓词 $A$ 用在 $a$ 上得到的命题。$A=B$ 也是命题，等号两边的对象都属于 $\operatorname{Set}(\alpha)$。$A\leftrightarrow B$ 不合类型：双向蕴含要求两边是命题，这里的 $A$ 和 $B$ 却是谓词。$A(a)=B(a)$ 是命题，且该等号两边的对象都属于 $\mathrm{Prop}$。最后两式也都是命题：前一式只比较在 $a$ 处得到的两个命题，后一式把比较放在全称量词之内。

最后一式按命题 3.5 足以推出 $A=B$。对于只比较 $a$ 的情形，取只有 $0,1$ 两个不同元素的类型，令 $a=0$，$A=\{x:\alpha\mid x=0\}$，$B=U_\alpha$。由定义 3.1 和 3.7，$0\in A$ 与 $0\in B$ 各有证明，故互相蕴含。但 $1\in B$ 而 $1\notin A$，这与命题 3.5 所要求的逐点等价不符，所以 $A\ne B$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 先设 $A\subseteq B$。任取 $x:\alpha$，由 $x\in A\cap B$ 可按定义 3.7 取出 $x\in A$。反过来，若 $x\in A$，由定义 3.2 把包含关系用在 $x$ 上，可得 $x\in B$。把两个成员命题合起来，得到 $x\in A\cap B$。由命题 3.5，$A\cap B=A$。

再设 $A\cap B=A$。任取 $x:\alpha$，并假设 $x\in A$。按命题 3.5，这给出 $x\in A\cap B$；按定义 3.7 取出第二项，得 $x\in B$。由定义 3.2，$A\subseteq B$。

对于后半题，取三个互不相同的元素 $0,1,2$ 组成的类型，令 $A=\{0,1\}$，$B=\{0,2\}$，$C=\{0\}$。属于任一交集的对象都必须属于 $C$，因而等于 $0$；反过来，$0$ 属于 $A,B,C$，所以按定义 3.7 属于两个交集。由命题 3.5，两个交集都等于 $C$，且都含有 $0$。但 $1\in A$、$1\notin B$，同一命题给出 $A\ne B$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 按命题 3.5，任取 $x:\alpha$ 并比较两边的成员命题。记 $P$、$Q$、$R$ 分别为 $x\in A$、$x\in B$、$x\in C$。由定义 3.7，要证明 $P\land(Q\lor R)$ 与 $(P\land Q)\lor(P\land R)$ 互相蕴含。

若已知 $P\land(Q\lor R)$，先取出 $P$，再使用 $Q\lor R$。在 $Q$ 分支构造 $P\land Q$，得到目标析取的左支；在 $R$ 分支构造 $P\land R$，得到目标析取的右支。两支都推出所需的析取。

反过来，若已知 $(P\land Q)\lor(P\land R)$，左支给出 $P$ 和 $Q$，可用 $Q$ 构造 $Q\lor R$，再与 $P$ 合在一起。右支给出 $P$ 和 $R$，可用 $R$ 构造 $Q\lor R$，再与 $P$ 合在一起。因此两个分支都给出 $P\land(Q\lor R)$。分支来自已知的析取，不需要调用排中律。逐点等价成立，故两集合相等。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 任取 $x:\alpha$，假设 $x\in A^c\cup B^c$。按定义 3.7，有 $x\notin A$ 或 $x\notin B$。为证明 $x\in(A\cap B)^c$，暂时假设 $x\in A\cap B$，于是有 $x\in A$ 和 $x\in B$。析取的第一支与 $x\in A$ 矛盾，第二支与 $x\in B$ 矛盾。两支都推出 $\bot$，故 $x\notin A\cap B$。按定义 3.2，得到第一个包含。

现在增加题设的全称假设。任取 $x:\alpha$，假设 $x\in(A\cap B)^c$，即 $x\notin A\cap B$。把增加的假设用在 $x$ 上。若得到 $x\notin A$，则 $x\in A^c$，从左支得到 $x\in A^c\cup B^c$。若得到 $x\in A$，再临时假设 $x\in B$，就会由定义 3.7 得到 $x\in A\cap B$，与已知的否定矛盾。解除关于 $B$ 的临时假设，得到 $x\notin B$，从右支也得到 $x\in A^c\cup B^c$。按定义 3.2，这给出反向包含。由命题 3.5，
$$
(A\cap B)^c=A^c\cup B^c.
$$

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 先由第 1 项推出第 3 项。任取 $A,B:\operatorname{Set}(\alpha)$，再任取 $x:\alpha$。把第 1 项的全称命题用在 $x$ 上，得到 $\bot$。在证明 $x\in A\to x\in B$ 时，可以从这个矛盾得到 $x\in B$；在证明反向蕴含时，也可以从它得到 $x\in A$。因此逐点等价成立，按命题 3.5 得 $A=B$。因为 $A,B$ 任意，这就是第 3 项。

由第 3 项推出第 2 项，只需把 $A,B$ 分别取为定义 3.7 中的 $\varnothing_\alpha,U_\alpha$。

最后设有第 2 项，任取 $x:\alpha$。由定义 3.7，$x\in U_\alpha$ 是 $\top$，所以有它的证明。命题 3.5 把第 2 项给出的等号变成逐点等价，取从 $x\in U_\alpha$ 到 $x\in\varnothing_\alpha$ 的方向，就得到 $x\in\varnothing_\alpha$，即 $\bot$。对 $x$ 作全称引入，得到第 1 项。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 先任取并固定 $n:\mathbb N$，对 $m$ 使用原理 4.4。基例中，按定义 4.2 的零子句，
$$
0+S(n)=S(n)=S(0+n).
$$
归纳步中，任取 $k:\mathbb N$，假设 $k+S(n)=S(k+n)$。则
$$
S(k)+S(n)=S(k+S(n))=S(S(k+n))=S(S(k)+n).
$$
第一、第三个等号用定义 4.2 的递归子句，其中第三个是在外层 $S$ 内反向替换。第二个等号用归纳假设。由原理 4.4，等式对所有 $m$ 成立；$n$ 也是任取的。

再证交换律。仍任取并固定 $n$，对 $m$ 归纳。基例 $0+n=n=n+0$ 依次使用定义 4.2 和命题 4.5。归纳步中，假设 $k+n=n+k$，则
$$
S(k)+n=S(k+n)=S(n+k)=n+S(k).
$$
第一步用定义 4.2，第二步把归纳假设代入 $S$，第三步反向使用本题刚证明的公式，其中右侧的后继是 $S(k)$。由原理 4.4，交换律对所有 $m$ 成立；再对任取的 $n$ 作全称断言，即得所求。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** （1）由定义 4.6，$a::xs:\mathrm{List}(A)$，所以按定义 4.7，$\ell(a::xs):\mathbb N$。$a::\ell(xs)$ 的类型不匹配：前接的第二个输入必须是 $\mathrm{List}(A)$ 中的列表，$\ell(xs)$ 却是自然数。由定义 4.8，$xs\mathbin{++}ys:\mathrm{List}(A)$，所以 $P(xs\mathbin{++}ys):\mathrm{Prop}$。最后一个式子的两边同为 $\mathrm{List}(A)$，等式本身是命题；但它不成立，因为定义 4.6 排除了前接表等于空表。

（2）乙给齐了命题 4.10 的两个条件，因而足以推出全称结论。甲不足。取 $A=\mathbb N$，令 $P(ts)$ 表示“$\ell(ts)=0$ 或 $\ell(ts)=1$”。由定义 4.7，空表长为零，每个单元素表长为一，所以甲成立。但 $[0,0]$ 的长度是 $S(S(0))$。它不是零，也不是 $S(0)$：若等于 $S(0)$，由定义 4.1 的后继性质便有 $S(0)=0$，矛盾。因此 $P([0,0])$ 不成立。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 令 $P(xs)$ 表示 $xs\mathbin{++}[]=xs$，用命题 4.10 作结构归纳。基例 $[]\mathbin{++}[]=[]$ 是定义 4.8 的空表子句。任取 $a:A$、$ts:\mathrm{List}(A)$，假设 $ts\mathbin{++}[]=ts$。由定义 4.8 的前接子句及在同一表头下的等式替换，
$$
(a::ts)\mathbin{++}[]=a::(ts\mathbin{++}[])=a::ts.
$$
归纳步完成，故 $P(xs)$ 对所有 $xs$ 成立。

定义 4.8 根据第一个输入的形状选子句。$[]\mathbin{++}xs$ 的第一个输入是空表，可以直接返回 $xs$；$xs\mathbin{++}[]$ 的第二个输入虽是空表，却不能据此选择空表子句。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 任取并固定 $vs,ws:\mathrm{List}(A)$。令 $P(us)$ 表示蕴含
$$
us\mathbin{++}vs=us\mathbin{++}ws\quad\Rightarrow\quad vs=ws.
$$
在 $us$ 上使用命题 4.10。基例中，若 $[]\mathbin{++}vs=[]\mathbin{++}ws$，由定义 4.8 的空表子句得 $vs=ws$。

归纳步中，任取 $a:A$ 和 $ts:\mathrm{List}(A)$，假设 $P(ts)$。为证 $P(a::ts)$，再假设 $(a::ts)\mathbin{++}vs=(a::ts)\mathbin{++}ws$。由定义 4.8，
$$
a::(ts\mathbin{++}vs)=a::(ts\mathbin{++}ws).
$$
由定义 4.6，相等的前接表有相等的尾表，所以 $ts\mathbin{++}vs=ts\mathbin{++}ws$。这正是归纳假设 $P(ts)$ 的前提，故得 $vs=ws$。由命题 4.10，蕴含对所有 $us$ 成立，且 $vs,ws$ 没有附加限制。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 由定义 4.6，输入或者是空表，或者有唯一的表头与尾表。每次倒序的递归调用都只取尾表，有限步后到达空表。随后每层只需用定义 4.8 的拼接接上一个单元素表，所以结果唯一。

任取并固定 $ys:\mathrm{List}(A)$，对 $xs$ 使用命题 4.10。基例中，
$$
\begin{aligned}
\mathrm{rev}([]\mathbin{++}ys)
&=\mathrm{rev}(ys)\\
&=\mathrm{rev}(ys)\mathbin{++}[]\\
&=\mathrm{rev}(ys)\mathbin{++}\mathrm{rev}([]).
\end{aligned}
$$
三个等号分别用定义 4.8、练习 4.3 的右单位等式、本题的倒序定义。

归纳步中，任取 $a:A$、$ts:\mathrm{List}(A)$，假设 $\mathrm{rev}(ts\mathbin{++}ys)=\mathrm{rev}(ys)\mathbin{++}\mathrm{rev}(ts)$。则
$$
\begin{aligned}
\mathrm{rev}((a::ts)\mathbin{++}ys)
&=\mathrm{rev}(a::(ts\mathbin{++}ys))\\
&=\mathrm{rev}(ts\mathbin{++}ys)\mathbin{++}[a]\\
&=(\mathrm{rev}(ys)\mathbin{++}\mathrm{rev}(ts))\mathbin{++}[a]\\
&=\mathrm{rev}(ys)\mathbin{++}(\mathrm{rev}(ts)\mathbin{++}[a])\\
&=\mathrm{rev}(ys)\mathbin{++}\mathrm{rev}(a::ts).
\end{aligned}
$$
第一步按定义 4.8 展开拼接，第二步和最后一步用倒序定义，第三步在拼接的第一个输入处代入归纳假设，第四步对三张同为 $\mathrm{List}(A)$ 的表使用命题 4.12。由命题 4.10，等式对所有 $xs$ 成立。由于 $ys$ 也是任取的，结论得证。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 第一个类型没有元素。若有 $f:\prod_{n:\mathbb N}F(n)$，则定义 5.2 给出 $f(0):F(0)$。但没有自然数小于 $0$，所以 $F(0)$ 没有元素。

第二个类型有元素。令 $g(n)$ 在每一层都取自然数 $0$。对任意 $n:\mathbb N$，后继 $n+1$ 为正，故 $0<n+1$，这就验证了 $g(n):F(n+1)$。按定义 5.2，$g$ 是所求的依赖函数。虽然底层的数始终是 $0$，仍须对每个指标验证它在相应的取值范围内。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 新陈述是
$$
\begin{aligned}
&\exists(a:\mathbb N)\,\forall(n:\mathbb N)\,
  \forall(v:\mathrm{Vec}_{\mathbb N}(n+1)),\\
&\qquad \exists(w:\mathrm{Vec}_{\mathbb N}(n)),\
v=\operatorname{cons}_n(a,w).
\end{aligned}
$$
它是假的。若有这样的 $a$，取 $n=0$、$v=[0]$。按定义 5.3 和 $\operatorname{cons}_0$ 的构造，等式两侧的第一项相同，故 $a=0$。仍取 $n=0$，改用 $v=[1]$，又得到 $a=1$。同一个 $a$ 无法满足这两个要求。

命题 5.4 允许先看输入 $v$，再选它的首项作为 $a$。新陈述要求在 $n$ 和 $v$ 给定之前就选好 $a$，两个输入只能共用这一个见证。至于 $w$，新陈述仍允许它依输入而变。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 左侧 $v$ 的类型是 $\mathrm{Vec}_A(n)$，右侧的类型是 $\mathrm{Vec}_A(k+1)$。任意给出的 $n$ 和 $k$ 没有保证这两侧已归入同一层。可以改写成
$$
L(v)=a::L(w).
$$
两侧现在都是 $\operatorname{List}(A)$ 中的对象。若该等式成立，就可以取两侧的长度。由定义 5.3 和长度公式，
$$
n=|L(v)|=|a::L(w)|=|L(w)|+1=k+1.
$$

若已知 $n=k+1$，由 $|L(v)|=n$ 得到 $|L(v)|=k+1$。令 $v'$ 为由 $L(v)$ 归入 $\mathrm{Vec}_A(k+1)$ 所得的向量。此时 $v'=\operatorname{cons}_k(a,w)$ 才是所需的同型等式。由定义 5.3，它与上面的底层表等式表达同一个条件；有了 $n=k+1$ 只保证能写下这个同型等式，并不保证等式为真。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 若有 $f:\prod_{n:\mathbb N}\mathrm{Vec}_A(n)$，由定义 5.2 可取 $f(1):\mathrm{Vec}_A(1)$。例题 5.5 的取首函数在指标 $0$ 接受长度为 $1$ 的输入，因此 $h_A(0)(f(1)):A$。取 $f(0)$ 则不行，因为那个值是空表，其中没有首项。

反过来，若已给定 $a:A$，从空表开始，每一步都在表的前面加一个 $a$。记做了 $n$ 步所得的普通表为 $r_n$，于是
$$
r_0=[],\qquad r_{n+1}=a::r_n.
$$
按第四章的自然数归纳规则，证明 $|r_n|=n$ 要验证零的情形，并从任意 $n$ 的情形推出后继的情形。起始时 $|r_0|=|[]|=0$。若 $|r_n|=n$，则
$$
|r_{n+1}|=|a::r_n|=|r_n|+1=n+1.
$$
所以每个 $r_n$ 都有长度 $n$。按定义 5.3，把 $r_n$ 归入 $\mathrm{Vec}_A(n)$，再按定义 5.2 将这条取值规则作为依赖函数，即得所求元素。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 所求的类型为
$$
\prod_{m:\mathbb N}\prod_{n:\mathbb N}
\bigl(\mathrm{Vec}_A(m)\to
  (\mathrm{Vec}_A(n)\to\mathrm{Vec}_A(m+n))\bigr).
$$
给定指标 $m,n$ 和两个输入向量 $u:\mathrm{Vec}_A(m)$、$v:\mathrm{Vec}_A(n)$，取底层表 $L(u)\star L(v)$。要把它归入输出层，须证明它的长度是 $m+n$。

固定任意右表 $s:\operatorname{List}(A)$，记 $n=|s|$。对左表 $\ell$ 证明 $|\ell\star s|=|\ell|+n$。第四章的结构归纳规则在这里要求两步：验证空表，并对任意 $a:A$ 和余表 $r$，由结论对 $r$ 成立推出它对 $a::r$ 成立。空表时，由拼接规则和 $0+n=n$，
$$
|[]\star s|=|s|=|[]|+n.
$$
若 $|r\star s|=|r|+n$，则按拼接规则、长度公式和题给的加法性质，
$$
\begin{aligned}
|(a::r)\star s|
&=|a::(r\star s)|\\
&=|r\star s|+1\\
&=(|r|+n)+1\\
&=(|r|+1)+n=|a::r|+n.
\end{aligned}
$$
将这个结论用于 $\ell=L(u)$、$s=L(v)$，再用定义 5.3，得到长度 $m+n$。因此按定义 5.2，拼接规则给出所写类型的函数。推导没有假设 $m$ 或 $n$ 为正：左表为空时结果就是右表，右表为空时所证的输出长度是 $m+0=m$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1　解。** 由命题 6.2 的对称性，得到 $b=_X a$ 和 $b=_X c$。先固定第二个参数为 $b$，取一元谓词 $P_1(t):R(t,b)$。已有 $P_1(b)$，沿 $b=_X a$ 替换，得 $P_1(a)$，即 $R(a,b)$。

再固定第一个参数为 $a$，取 $P_2(t):R(a,t)$。上一步给出了 $P_2(b)$，沿 $b=_X c$ 替换，得到 $P_2(c)$，即 $R(a,c)$。两步都只对一个固定的一元谓词使用了命题 6.2，没有交换 $R$ 的两个参数。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2　解。** $0$ 属于 $\{0,1\}$，也属于 $\{0,2\}$。因此两个方向都可以用另一边已有的证明作结论，得到 $P(0)\leftrightarrow Q(0)$。但 $1\in S_P$ 且 $1\notin S_Q$，所以两个子集不相等。

一般地，对同一底集 $X$ 上的两个子集谓词，充要条件是
$$
\forall t\in X,\qquad P(t)\leftrightarrow Q(t).
$$
充分性：按定义 6.1，这个条件说每个 $t\in X$ 对 $S_P,S_Q$ 的隶属关系相同。两者都是 $X$ 的子集，所以第四章的集合外延性给出 $S_P=S_Q$。

必要性：若 $S_P=S_Q$，固定任意 $t\in X$，在 $X$ 的幂集上取谓词 $S\mapsto (t\in S)$。沿子集等式用命题 6.2 替换，得到从 $P(t)$ 到 $Q(t)$ 的蕴含；沿对称等式替换，得到反向蕴含。由于 $t$ 任意，条件对整个底集成立。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3　解。** 任取 $v\in V_A(j+1)$。由定义 6.4，$U_{j+1}(v)$ 的长度为 $j+1>0$，故它不是空表。它的首项和剩余部分由表的次序唯一确定，可以写成 $a::s$。由长度规则，$\ell(s)+1=j+1$。自然数后继的单射性说，若 $u+1=w+1$，则 $u=w$；在这里得到 $\ell(s)=j$。所以删去首项后所得的 $s$ 属于 $V_A(j)$，从而 $D_j$ 有定义。

为构造 $h^+$，固定自然数上的谓词 $P(t):n+1=_{\mathbb N}t+1$。由命题 6.2 的反身性得 $P(n)$，沿 $h$ 替换得 $P(m)$，即所需的等式。

任取 $v\in V_A(n+1)$，写 $U_{n+1}(v)=a::s$。先走左边：命题 6.5 保证 $T_{h^+}(v)$ 在 $V_A(m+1)$ 中，底表仍为 $a::s$；经 $D_m$ 后，底表是 $s$。先走右边：$D_n(v)$ 的底表是 $s$，再经 $T_h$，由命题 6.5，底表仍是 $s$。两个结果都在 $V_A(m)$ 内，由定义 6.4 的同层等号判定，它们相等。两函数在固定的定义域和陪域间逐点一致，故其有序对图像相同。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4　解。** $T_h$ 和 $T_{h'}$ 有相同的定义域 $V_A(n)$ 和陪域 $V_A(m)$，也都满足命题 6.5 的同一个保表条件。由该命题的唯一性，$T_h=T_{h'}$。

由命题 6.2 的对称性，$h^{-1}:m=_{\mathbb N}n$。命题 6.6 给出
$$
T_{h^{-1}}\circ T_h=T_{h\cdot h^{-1}},
\qquad
T_h\circ T_{h^{-1}}=T_{h^{-1}\cdot h}.
$$
$h\cdot h^{-1}$ 和 $r_n$ 都证明 $n=_{\mathbb N}n$，所以由刚证出的结论，$T_{h\cdot h^{-1}}=T_{r_n}=\operatorname{id}_{V_A(n)}$。同理，$h^{-1}\cdot h$ 和 $r_m$ 都证明 $m=_{\mathbb N}m$，故 $T_{h^{-1}\cdot h}=\operatorname{id}_{V_A(m)}$。这就给出了双侧逆。用到的是传输映射的唯一性，不是等式证明本身的相等。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5　解。** 充要条件是
$$
n=_{\mathbb N}m
\qquad\text{或}\qquad
\bigl(A=\varnothing\ \text{且}\ n>0\bigr).
$$
条件成立时恰有一个这样的函数。

先判断源层何时为空。由定义 6.4，$n=0$ 时总有 $[]\in V_A(0)$。若 $A\ne\varnothing$，取 $a\in A$，递归定义 $s_0=[]$、$s_{j+1}=a::s_j$。由长度规则，$\ell(s_0)=0$；若 $\ell(s_j)=j$，则 $\ell(s_{j+1})=j+1$。从 $0$ 开始按自然数归纳，得到每个 $s_j\in V_A(j)$。最后，若 $A=\varnothing$ 且 $n>0$，非空表无法取得首项，空表的长度又是 $0$，所以 $V_A(n)=\varnothing$。这就说明了源层为空恰在第二种情形下发生。

若保表函数 $F$ 存在且源层非空，取 $x\in V_A(n)$，令 $y=F(x)$。保表条件正是命题 6.8 的（6.8b）所要求的底层表等式，因此 $n=_{\mathbb N}m$。若源层为空，则已证明第二个条件成立。这给出必要性。

反过来，若 $n=_{\mathbb N}m$，命题 6.5 给出唯一的保表函数。若源层为空，唯一的函数图像是空集，保表要求没有输入可检验，因而成立。两种条件同时成立时，得到的也是同一个空函数。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 由定义 7.1，先在 $h$ 的外层做左投影，记 $u=\mathsf{projL}(h)$，则 $u:P\land Q$。在内层对 $u$ 做两个投影，得 $\mathsf{projL}(u):P$ 和 $\mathsf{projR}(u):Q$；外层右投影给出 $\mathsf{projR}(h):R$。先引入 $Q\land R$，再引入外层合取，得到
$$
\bigl\langle
\mathsf{projL}(u),\,
\langle\mathsf{projR}(u),\mathsf{projR}(h)\rangle_{\land}
\bigr\rangle_{\land}:P\land(Q\land R).
$$

反过来，$k$ 的外层左投影是 $\mathsf{projL}(k):P$，外层右投影 $v=\mathsf{projR}(k)$ 的类型是 $Q\land R$。内层两个投影分别给出 $\mathsf{projL}(v):Q$ 和 $\mathsf{projR}(v):R$。两次使用定义 7.1 的引入规则，得到
$$
\bigl\langle
\langle\mathsf{projL}(k),\mathsf{projL}(v)\rangle_{\land},\,
\mathsf{projR}(v)
\bigr\rangle_{\land}:(P\land Q)\land R.
$$

代入题给的 $h$，按 7.2 节的投影计算规则，$u$ 化为 $\langle p,q\rangle_{\land}$，$\mathsf{projR}(h)$ 化为 $r$。因此 $\mathsf{projL}(u)$、$\mathsf{projR}(u)$ 分别化为 $p,q$，第一问的证明项算得 $\langle p,\langle q,r\rangle_{\land}\rangle_{\land}$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 正向先假设 $h:(P\to Q)\land(P\to R)$。按定义 7.1 投影，得 $f:P\to Q$ 和 $g:P\to R$。现在临时引入 $p:P$。由 7.1 节重述的 $\to E$，得 $f(p):Q$ 和 $g(p):R$；由 $\land I$，得 $\langle f(p),g(p)\rangle_{\land}:Q\land R$。用 $\to I$ 解除 $p$，得到 $P\to(Q\land R)$；再解除 $h$，得到正向蕴含。两次应用引用的是同一个 $p$：引用一次并不会把它从假设表移走。

反向先假设 $k:P\to(Q\land R)$。为得到 $P\to Q$，临时引入 $p:P$，由 $\to E$ 得 $k(p):Q\land R$，再由左投影得 $Q$，随后用 $\to I$ 解除 $p$。为得到 $P\to R$，另开一段局部推导，临时引入 $p':P$，由 $\to E$ 得 $k(p'):Q\land R$，再由右投影得 $R$，随后解除 $p'$。现在两个蕴含都只在假设 $k$ 下得到，可用 $\land I$ 合成 $(P\to Q)\land(P\to R)$。最后解除 $k$，得到反向蕴含。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 用第二章全称量词规则的有界形式：有 $\forall x\in S\,D(x)$ 和 $a\in S$，可以取实例 $D(a)$。反过来，若在原有假设外，对新参数 $a$ 只加 $a\in S$ 就能证明 $D(a)$，且 $a$ 不在原有未解除的假设中自由出现，就可解除隶属假设，得到 $\forall x\in S\,D(x)$。

正向假设 $\forall x\in S\,(P(x)\land Q(x))$。对新参数 $a$ 暂设 $a\in S$，取实例得 $P(a)\land Q(a)$。用定义 7.1 的左投影得 $P(a)$。原来的全称假设不含参数 $a$，所以可以引入 $\forall x\in S\,P(x)$。再对一个新参数 $b$ 暂设 $b\in S$，取实例得 $P(b)\land Q(b)$，用右投影得 $Q(b)$，从而引入 $\forall x\in S\,Q(x)$。两个全称结论都只依赖原来的全称假设，故可用 $\land I$ 合成右侧。

反向假设两个全称命题的合取。先投影得两个全称命题。对新参数 $a$ 暂设 $a\in S$，用同一个 $a$ 分别取实例，得到 $P(a)$ 和 $Q(a)$。由定义 7.1 引入 $P(a)\land Q(a)$，再按上述条件引入 $\forall x\in S\,(P(x)\land Q(x))$。在两个方向上分别用 $\to I$ 解除起初的假设，就得到两个蕴含。

若 $S=\varnothing$，暂设 $a\in S$ 就得到矛盾。矛盾消去允许在已经推出矛盾的语境中推出指定命题，在这里可推出 $P(a)\land Q(a)$。用有界全称引入关闭这个局部假设，左侧成立；再用刚证明的正向蕴含，右侧也成立。这里没有从空集中选取元素。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 假设 $(\exists x\in S\,P(x))\land(\exists x\in S\,Q(x))$。由定义 7.1 投影，得到两个存在命题。按 7.3 节重述的存在消去规则，先为第一个命题局部引入新名字 $u$，暂用 $u\in S$ 和 $P(u)$；再为第二个命题局部引入新名字 $v$，暂用 $v\in S$ 和 $Q(v)$。

由“至多一个元素”的条件，对 $v,u$ 取实例得 $v=u$。[第六章](06_equality_substitution_and_transport.md)命题 6.2 的谓词替换在这里用的是：两个对象在同一论域中，若它们相等，则该论域上的同一谓词可以沿等号替换其参数。具体地，由 $v=u$ 和 $Q(v)$ 得 $Q(u)$。现在用 $\land I$ 得 $P(u)\land Q(u)$，再以 $u\in S$ 引入
$$
\exists x\in S\, (P(x)\land Q(x)).
$$
这个结论不含局部名字 $v,u$，而在各自子推导之外保留的假设也不含相应的新名字。因此可以先关闭关于 $v$ 的存在消去，再关闭关于 $u$ 的存在消去。解除起初假设的合取，便得到所求蕴含。

改成两种见证分别唯一，结论不再有保证。例 7.5 中，$2$ 是 $S$ 中唯一满足 $P$ 的元素，$5$ 是唯一满足 $Q$ 的元素。它们不是同一个元素，且 $S$ 中再无别的元素，所以没有共同见证。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 对每个 $t:A\times B$ 定义
$$
F(t)=\bigl\langle f(\mathsf{fst}(t)),\,\mathsf{snd}(t)\bigr\rangle_{\times}.
$$
由定义 7.6，$\mathsf{fst}(t):A$，所以能传给 $f$，得到 $B$ 中的值；$\mathsf{snd}(t):B$。因此输出确实属于 $B\times B$。代入 $\langle a,b\rangle_{\times}$ 后，两个投影分别化为 $a,b$，从而算得 $\langle f(a),b\rangle_{\times}$。

在指定的布尔与自然数例子中，取
$$
t_1=\langle\mathsf{true},4\rangle_{\times},
\qquad
t_2=\langle\mathsf{false},4\rangle_{\times}.
$$
两者经 $F$ 都算得 $\langle 0,4\rangle_{\times}$。若题设的 $G$ 存在，同一个值 $G(\langle 0,4\rangle_{\times})$ 就既等于 $t_1$，又等于 $t_2$，因而 $t_1=t_2$。按[第六章](06_equality_substitution_and_transport.md)命题 6.2 的谓词替换，同一函数作用在两个相等的输入上，所得结果相等：可取谓词 $P(z)$ 为 $\mathsf{fst}(z)=\mathsf{fst}(t_1)$。对这里的等式应用第一投影，并用定义 7.6 的计算规则，会得到 $\mathsf{true}=\mathsf{false}$，与两个布尔值不同矛盾。因此不存在这样的 $G$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 记共同目标为 $S:=P\lor(R\lor Q)$。给定 $h:(P\lor Q)\lor R$，先对外层析取使用规则 8.3。

- 左分支有 $s:P\lor Q$。再对 $s$ 使用规则 8.3，内层分情况的共同目标仍为 $S$。若有 $p:P$，按定义 8.1 左引入得到 $S$；若有 $q:Q$，先右引入得到 $R\lor Q$，再右引入得到 $S$。因此外层的左分支给出 $S$。
- 右分支有 $r:R$。先按定义 8.1 左引入得到 $R\lor Q$，再右引入得到 $S$。

外层的两个分支都给出 $S$，所以规则 8.3 给出 $S$ 的证明。按第二章的蕴含引入撤去临时假设 $h$，得到所求蕴含。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 按第三章的集合外延性，固定 $y:Y$，证明两个成员命题互相推出。

由 $y\in f(A\cup B)$ 作存在消去，暂取一个满足 $x\in A\cup B$、$f(x)=y$ 的局部见证 $x:X$。对 $(x\in A)\lor(x\in B)$ 分情况，共同目标是 $y\in f(A)\cup f(B)$。左分支用这个 $x$ 证明 $y\in f(A)$，再作左引入；右分支用它证明 $y\in f(B)$，再作右引入。共同目标不提这个局部见证，可以结束存在消去。

反向以 $y\in f(A\cup B)$ 为共同目标，对 $y\in f(A)\cup f(B)$ 分情况。在左分支取 $x\in A$ 且 $f(x)=y$ 的见证，用左引入得到 $x\in A\cup B$，再用同一个 $x$ 构造 $y\in f(A\cup B)$。在右分支取 $x'\in B$ 且 $f(x')=y$ 的见证，改用右引入；不需要两边碰巧拿到同一个元素。两个分支均交付所需成员证明，故反向也成立。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 对 $h$ 使用规则 8.3，以 $R$ 为共同目标。左分支有 $p:P$，应用蕴含证明 $f$，得到 $f(p):R$。右分支有 $q:Q$，应用 $k$ 得到 $k(q):\bot$，再由规则 8.8 得到 $R$。两条分支都能结束，故得到 $R$。

去掉 $k$ 后不普遍成立。在整数中，把 $P,R$ 都取为 $0=1$，把 $Q$ 取为 $0=0$。由反身性和右引入可得 $h:P\lor Q$。蕴含 $f:P\to R$ 也有证明，因为临时假设 $P$ 后，可直接把它用作 $R$ 的证明。缺的是右分支：$Q$ 已有反身性证明，若这一分支能从 $Q$ 推得 $R$，应用它就会得到 $0=1$，与整数中 $0\ne1$ 矛盾。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 将 $T(i)$ 定为共同目标。用第六章的等号传输：对 $x,y:I$，若有 $e:x=y$ 和 $w:T(x)$，便可把 $w$ 沿 $e$ 传输为 $T(y)$ 的证明。

对 $h$ 按规则 8.3 分情况。左分支有 $i=a$，用对称性得到 $a=i$，沿该等式传输 $u:T(a)$，得到 $T(i)$。右分支有 $i=b$，用对称性得到 $b=i$，沿该等式传输 $v:T(b)$，也得到 $T(i)$。所以析取消去给出 $T(i)$ 的证明。

$u,v$ 原来的类型分别是 $T(a),T(b)$，一般不是指定的类型 $T(i)$。分支中的等式提供了改变指标所需的证据，实际的传输才给出目标类型的证明。即使 $a,b$ 相同，这个论证也成立；它没有用到两项互斥。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 第一个逆命题成立。任取整数 $n$，假设 $n^2=n$。由整数运算，
$$
n(n-1)=n^2-n=0.
$$
将题给零积律用于整数 $n$ 和 $n-1$，得到 $(n=0)\lor(n-1=0)$。按规则 8.3 分情况，共同目标是 $(n=0)\lor(n=1)$。若 $n=0$，按定义 8.1 左引入；若 $n-1=0$，则 $n=(n-1)+1=1$，按定义 8.1 右引入。故得到目标。这次分情况的证据来自零积律，不是把例题 8.4 的规则倒过来用。

第二个逆命题不成立。取 $n=-1$，则 $n^2=1$，由右引入得到 $(n^2=0)\lor(n^2=1)$。但 $-1$ 小于 $0$ 和 $1$，所以 $n=0$ 与 $n=1$ 各自都会导致矛盾。若 $(n=0)\lor(n=1)$ 成立，便可按规则 8.3 以 $\bot$ 为共同结论，得到矛盾。因此 $n=-1$ 满足第二个逆命题的前提，却不满足其结论。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 用 $3$ 作第一个存在命题的见证，因为 $2<3<4$。从一般输入的存在证明出发，临时得到 $x:\mathbb N$ 及 $2<x<4$。两边加 $1$ 得 $3<x+1<5$，所以可以用 $y=x+1$ 引入 $\exists y,\ 3<y<5$。这里 $x$ 对临时子论证里的式子 $3<x+1<5$ 是自由的；一旦改成交付整个存在命题，结论只含被 $\exists$ 绑定的 $y$，不含外露的 $x$，所以消去规则可以关闭子论证。具体从见证 $3$ 走这条证明时，新见证就是 $4$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 从原存在命题临时取得 $x$ 和 $p:P(x)\land Q(x)$，按合取消去得到两项，用同一个 $x$ 分别引入 $\exists x,\ P(x)$ 和 $\exists y,\ Q(y)$，然后合取。两元素类型 $\{0,1\}$ 中，取 $P(x)$ 为 $x=0$、$Q(x)$ 为 $x=1$。两个分开的存在各有见证，但共同见证会给 $0=1$，不可能。

加给 $\forall x,\ P(x)\to Q(x)$ 后，只需 $\exists x,\ P(x)$ 就够：临时取得 $x,p$，用条件构造 $Q(x)$，与 $p$ 合取后重新引入存在。$\exists y,\ Q(y)$ 不必另外使用；单有它与这个方向的蕴含仍不够，例如 $P$ 对所有对象都不成立而 $Q$ 对所有对象都成立。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 给 $f:(\exists x,\ P(x))\to R$，则对任意临时的 $a:A,p:P(a)$，先用 $a,p$ 得到存在证明，再代入 $f$ 得到 $R$。依次撤去 $p$、对 $a$ 作全称引入，就得 $\forall x,\ P(x)\to R$。

反过来，给定 $k:\forall x,\ P(x)\to R$，对任一存在证明应用存在消去，分支函数是 $x,p\mapsto k(x)(p)$。必要之处在于 $R$ 不依赖临时的见证 $x$。两种构造从未先假设 $A$ 有一个指定元素，所以 $A$ 为空时仍成立：第一边的存在前件没有见证，第二边没有需要实际检查的元素，两边同样可由相应规则处理。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 值分量取 $n+2$，性质分量取反身等号 $n+2=n+2$ 的证明，合成 `⟨n + 2, rfl⟩`，类型是 `{m : Nat // m = n + 2}`。若把这份数据记为 $d$，再用其 `val` 与 `property` 作存在引入，得到 $\exists m:\mathbb N,\ m=n+2$。得到后者并没有给一般的 `Exists` 消去规则添加到数据类型的权限：把目标从命题换成一个有值字段的数据类型，已经换了允许使用的规则。此处确能实现该程序，原因是显式的算术表达式 $n+2$，而非对本题存在证明进行违规的大消去。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 先消去第一个存在命题，临时得到 $a$ 与 $p:P(a)$。用全称条件在 $a$ 处的实例和 $p$ 得到 $\exists b,\ R(a,b)$。再消去这一个存在，临时有 $b,r:R(a,b)$。将 $p,r$ 合为 $P(a)\land R(a,b)$，先以 $b$ 引入内层存在，再以 $a$ 引入外层存在；完整目标不含自由的 $a,b$，所以可以依次关闭两个子论证。

反例取 $A=B=\{0,1\}$，$P(a)$ 恒真，$R(a,b)$ 为 $a=b$。第一个存在可用 $0$，对每个 $a$ 在第二个条件中取 $b=a$。若同一个 $b$ 能适用于所有 $a$，代入 $a=0,1$ 分别得 $0=b,1=b$，矛盾。第二层见证依赖第一层，这是两个结论的关键差别。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 判定数据若为 `isTrue p`，用 $p$ 左引入得到 $P\lor\neg P$；若为 `isFalse np`，用否定证明右引入。另对任意 $f:P\to Q,nq:\neg Q$，临时给 $p:P$，则 $f(p):Q$，从而 $nq(f(p)):\bot$。撤去 $p$ 给出 $\neg P$，再撤去另外两条假设即得设问的蕴含，整个过程未用任何判定数据。`mark (4 < 3)` 是另一个任务：实际的自然数比较构造了否定一侧的判定数据，条件表达式沿此分支返回布尔值 `false`。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 若 $d:\neg(P\lor Q)$，给定任意 $p:P$，把 $p$ 左引入后应用 $d$ 便有矛盾，得 $\neg P$。给定任意 $q:Q$，改用右引入同理得 $\neg Q$。合取两条否定得到右边。反向得到 $np:\neg P,nq:\neg Q$ 后，假设 $h:P\lor Q$。析取的共同目标是 $\bot$：左分支有 $p$，用 $np(p)$；右分支有 $q$，用 $nq(q)$。分支都完成，再撤去 $h$ 得 $\neg(P\lor Q)$。任一方向都没有使用排中律。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** $p$ 只在 $w_1$ 迫真，所以两个状态均不迫真 $\neg p$：在 $w_0$ 有后续状态 $w_1$ 迫真 $p$，而在 $w_1$ 当前状态就迫真 $p$。因没有任何后续状态迫真 $\neg p$，两者均迫真 $\neg\neg p$。根不迫真 $\neg\neg p\to p$，因为根本身就是一个前件迫真而后件不迫真的可考察状态；叶只须检查自己，所以叶迫真这个蕴含。汇总为
$$
\begin{array}{c|cccc}
& p & \neg p & \neg\neg p & \neg\neg p\to p\\
w_0 & \text{否}&\text{否}&\text{是}&\text{否}\\
w_1 & \text{是}&\text{否}&\text{是}&\text{是}
\end{array}
$$
蕴含需要保证信息增加以后仍能履行承诺；某个前件在当前尚未迫真，不能排除它在未来迫真。这里若 $p$ 在两处都不迫真，则根由于没有任何允许的未来迫真 $p$，直接迫真 $\neg p$，因而也迫真 $p\lor\neg p$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 三个状态都没有同时迫真 $p,q$，故没有根的后续状态迫真 $p\land q$，所以根迫真 $\neg(p\land q)$。但有一个叶迫真 $p$，另有一个叶迫真 $q$，根不能迫真 $\neg p$，也不能迫真 $\neg q$。于是根不迫真其析取。被否定的是 $\neg(P\land Q)\to(\neg P\lor\neg Q)$ 的普遍构造证明。反方向并未被否定，确实可构造：若有 $\neg P$ 或 $\neg Q$，假设有 $P\land Q$，按所给分支取出所否定的那一项，就得到矛盾。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 从合取前提取出 $np:\neg\neg P,nq:\neg\neg Q$。为证 $\neg\neg(P\land Q)$，临时给 $d:(P\land Q)\to\bot$。再临时假设 $p:P$，则函数 $q\mapsto d(\langle p,q\rangle)$ 是对 $Q$ 的否定；把它交给 $nq$ 得矛盾。撤去 $p$ 后便有 $\neg P$，再交给 $np$ 得矛盾。最后撤去 $d$ 就得到所求。这一路只用了构造规则。

若普遍能从这份结果再推出 $P\land Q$，可令 $Q=P$。给任意 $\neg\neg P$，复制成两个前提就可得 $P\land P$，从而得 $P$。这将给出对任意 $P$ 的双重否定消去，例 10.4 已表明它不是一般构造规则。

</div>
