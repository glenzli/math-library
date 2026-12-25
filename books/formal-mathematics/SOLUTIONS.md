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

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 计量取第一个列表的长度 $m(s,u)=|s|$。递归调用从 $(x::s,u)$ 到 $(s,x::u)$，指标由 $1+|s|$ 降至 $|s|$，所以可按自然数下降证明良基性。若取两个长度之和，每次只是把一个元素从一边搬到另一边，和不变，不合严格下降的条件。计算为
$$
R([1,2],[3,4])=R([2],[1,3,4])
=R([],[2,1,3,4])=[2,1,3,4].
$$

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 选顶点数为计量。严格后代处的子树包含于原树而不包含原树的根，故其顶点数严格较小；即使将形状相同的树视为同一对象，顶点数也不受影响，因此关系良基。定义的步骤在叶处交回 $0$；非叶处先取各子节点的子树的高度，再对有限且非空的高度列表取最大值加一。需要的值都来自严格后代，故是合法的良基递归。题中最下方三片叶都高 $0$；有两个叶子的子树高 $1$；整树的两个子节点处高度是 $0,1$，故整树高 $1+\max(0,1)=2$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 取 $F_a$ 把 $b$ 的值原样交回，$F_b$ 把 $a$ 的值原样交回。两条方程都只要求两个点同值，恰有全 $0$ 或全 $1$ 两个解。仍取 $F_a$ 为原样交回，改让 $F_b$ 交回 $1-f(a)$，便同时要求 $f(a)=f(b)$ 与 $f(b)=1-f(a)$，而 $0,1$ 都不等于自己的反值，所以无解。这里 $\{a,b\}$ 无极小元素，定理 11.2 的良基假设不满足。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 对每个 $b$，$(0,b)<_{\mathrm{lex}}(0,b+1)$，假想的计量必须满足 $m(0,b+1)\ge m(0,b)+1$，故由归纳 $m(0,b)\ge b$。可是 $(0,b)<_{\mathrm{lex}}(1,0)$ 对所有 $b$ 成立，因而 $m(1,0)>m(0,b)\ge b$ 对所有 $b$ 都成立，矛盾。良基性的定义只要求每个非空子集有极小元素，不要求一定存在单个自然数计量；字典序由先最小化第一坐标、再最小化第二坐标的办法直接满足定义。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 第三式仍从 $(a+1,0)$ 走到第一坐标较小的 $(a,2a+1)$，必在字典序中下降，第二式同正文。固定 $a$ 后仍有 $C(a,b)=C(a,0)+b$。新条件给
$$
C(a+1,0)=1+C(a,2a+1)=C(a,0)+2a+2.
$$
从 $C(0,0)=0$ 求和得 $C(a,0)=a(a+1)$；也可检查加一时差恰为 $2a+2$ 来归纳。故 $C(a,b)=a(a+1)+b$，特别 $C(3,2)=14$。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 表头按时间依次比较
$$
(1_a,1_e),\quad(2_b,1_e),\quad(2_b,2_f),\quad(2_c,2_f),
\quad(4_d,2_f),\quad(4_d,3_g).
$$
选出的前六项依次是 $1_a,1_e,2_b,2_c,2_f,3_g$；此时右表空，直接补上 $4_d$，不另比较。结果为 $[1_a,1_e,2_b,2_c,2_f,3_g,4_d]$，键 $2$ 的子表是 $[2_b,2_c,2_f]$，正好是旧左表的 $[2_b,2_c]$ 接上旧右表的 $[2_f]$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 每次仍取两表头中键较小（或同为最小）的一条，并仅从该表删去这一条。对输入总长度归纳：递归结果已排序且出现次数为两个剩余输入的出现次数之和，放回选中的表头便恢复原次数；剩余表头及其后所有键都不小于新输出的第一键，故仍有序。空表分支不用归纳。取左表 $[a]$、右表 $[b]$，其中 $a,b$ 标签不同而键同为 $k$。新规则返回 $[b,a]$，其 $k$ 子表不等于 $[a,b]$，所以 (12.3) 失效。总长度若不足二就不可能出现左右同时非空的同键比较，故这个例子已最短。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 令输入为 $[a,b,c]$，三条记录同为键 $k$。交错拆分后得到左边 $[a,c]$、右边 $[b]$；递归处理左边时，两个同键单元素按左先右后拼回 $[a,c]$。外层归并继续优先取左边，故返回 $[a,c,b]$。拆分、递归和稳定归并分别都合法；问题在于 $[a,c]\mathbin{+\!\!+}[b]\ne[a,b,c]$，所以定理 12.2 最后将两个同键子表拼回原输入子表的一步不成立。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 令左表键为 $1,\ldots,a-1,a+b-1$，右表键为 $a,\ldots,a+b-2,a+b$；起止反向的区间按空区间处理。两表各自已排序且键互异，且两个全局最大键分别位于两边。直到这两个最大键成为剩余的两条记录，两边都还有记录，故前面每次取走一条都发生比较；比较两个最大值再取走较小者，才有一边变空。总共比较 $a+b-1$ 次。

对长度 $9$ 的排序，计算一个保证的上界：长度 $2,3$ 的上界分别为 $1,1+2=3$；长度 $4$ 切成 $2+2$ 就是 $1+1+3=5$；长度 $5$ 切成 $2+3$ 就是 $1+3+4=8$。于是长度 $9$ 的最后一层切成 $4+5$，总上界 $5+8+8=21$。这个推导只叠加单次归并的上界，并不据此断言某份长度 $9$ 的输入能让全部子问题同时达到各自上界。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** $S(s)$ 已排序，它本身当然保留了自身的所有同键子表。因此当以 $S(s)$ 为输入时，稳定规格的唯一输出仍是它，得到 $S(S(s))=S(s)$。另一方面，$M(S(s),S(t))$ 已排序且对任意 $k$ 保留的子表等于 $\operatorname{keep}_k(S(s))\mathbin{+\!\!+}\operatorname{keep}_k(S(t))$。用两次排序的规格，这恰是 $\operatorname{keep}_k(s)\mathbin{+\!\!+}\operatorname{keep}_k(t)=\operatorname{keep}_k(s\mathbin{+\!\!+}t)$。故它满足对连接输入的稳定规格，由唯一性等于 $S(s\mathbin{+\!\!+}t)$。证明没有用两表长度相同，也没用归并顺序与排序算法的内部拆分树一致。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**13.1 解。** 有效索引从 $0$ 到 $5$。对 $\ge2$，从 $(0,6)$ 查 $3$ 为真，取 $(0,3)$；查 $1$ 为真，取 $(0,1)$；查 $0$ 为假，得到 $(1,1)$。对 $>2$，查 $3$ 为假，取 $(4,6)$；查 $5$ 为真，取 $(4,5)$；查 $4$ 为真，得到 $(4,4)$。目标值变为 $10$ 后，两个谓词在有效索引都为假；查 $3,5$ 以后得到 $(6,6)$。按规格，返回 $6$ 表示没有有效索引满足条件，不需要额外询问不存在的第 $6$ 项。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**13.2 解。** 令 $d=h-l\ge1$，则 $0\le\lfloor d/2\rfloor<d$，两端加 $l$ 得 $l\le m<h\le N$，所以 $m<N$。若 $N\le M$，差 $h-l$ 非负且不超过 $M$，整除后再加 $l$ 的结果就是 $m$，小于 $h\le M$。直接加成 $l+h$ 却可能超过 $M$，例如 $l=M-1,h=M$ 且 $M>1$ 时。两个形式在数学整数上相同，不等于其每一步机器算术都具有相同的安全范围。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**13.3 解。** 令 $N=1$ 且 $P(0)$ 为假，初态 $(0,1)$ 的中点索引 $m=0$；误用 $l=m$ 不改变任何状态，下一轮重复，破坏长度严格下降。令 $N=4$，$P(i)$ 当且仅当 $i\ge2$。第一次会查 $m=2$ 得真，若误设 $h=m-1=1$，就已经把正确分割点 $2$ 排除在候选区间外，还错误地声称索引 $1$ 往后全真。然后查 $m=0$ 为假并将 $l$ 设为 $1$，算法停在 $1$，规格错误。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**13.4 解。** 当 $N=7$，可能的分割点共有八个，定理给最坏查询数 $\lceil\log_2 8\rceil=3$，而 $N=8$ 时有九个，需 $\lceil\log_2 9\rceil=4$。取 $N=8$ 且所有有效索引都真，查询依次是 $4,2,1,0$，长度从 $8$ 变 $4,2,1,0$，确实用四次。三层二叉决策树最多八叶；多出来的第九种正确答案无法再置于同一棵三层树。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**13.5 解。** 初态 $(0,4)$ 查 $m=2$ 得假，推进为 $(3,4)$；接着查 $m=3$ 得真，取 $(3,3)$，返回 $3$。真实的第一个真值在 $0$。第一步从 $\neg P(2)$ 推断所有 $i\le2$ 都假时，已经用了本例不满足的单调性，而 (13.3) 的左侧条件立刻失效。长度仍变小、算法仍能结束，说明终止并不能补上正确性。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**14.1 解。** 新中点是 $c=(21+25)/32=23/16$，所以 $f(c)=529/256-2=17/256$。因 $1/20<17/256<1/10$，给出的区间确实包住它，且下界为正；保留左半 $[21/16,23/16]$。新区间宽 $2/16=1/8$，故其中点 $22/16=11/8$ 的误差至多 $1/16$。这个误差界来自根区间，而不是对中点函数值再次作四舍五入。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**14.2 解。** 真值 $f(1/2)=-2/5$ 在给定求值区间内。若错误使用 $\kappa=2$，会算出
$$
[1/2-(1/20)/2,\ 1/2-(-2/5)/2]=[19/40,7/10],
$$
区间甚至不含根 $9/10$。原因是斜率假设失真：$f(y)-f(x)=y-x$，而不是至少 $2(y-x)$。用 $\kappa=1$ 得 $[9/20,9/10]$，与初始区间相交不变，确实含根。它的宽度是 $9/20\le1/2$，也满足此轮所需的折半保证。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**14.3 解。** 对任何 $x,z\in[0,1]$，$|x-z|\le1$，所以 $|f_z(x)|\le\epsilon$，每个回复对所有 $z$ 都是可靠的。同一个回复历史因此与区间内任意根 $z$ 相容。若返回长度小于一的根区间，就至少排除某个可能的 $z$，无法保证正确。所有函数都严格递增，但等宽的求值证书没有给出足够的细节来定位它们不同的根。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**14.4 解。** 第一个探针出现在根上，真实值为零。即使任意缩小宽度，合法的区间仍可一直像 $[-\delta,\delta]$ 那样跨零，不能要求它给出严格正或严格负。第二个探针 $d=a+2(b-a)/3$ 有 $f(d)=d-c=(b-a)/3>0$。若包含这个值的区间宽度小于它本身，则区间的下端也严格为正。因此保留 $[a,d]$，长度为 $2(b-a)/3$，且显然含根 $c$。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**14.5 解。** 经过 $k$ 步，长度保证为至多 $7/2^k$，中点误差为至多 $7/2^{k+1}$。第一问需 $2^{k+1}\ge700$；$2^9=512<700<2^{10}=1024$，所以最少 $k=9$。第二问需从界直接得出 $7/2^{k+1}<7/1024$，即 $2^{k+1}>2^{10}$，最少 $k=10$。第九步的界恰是 $7/1024$，不能从等号边界推出严格不等式。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 对 $b=(1,3,0)^{\mathsf T}$ 取 $y=(-2,1,0)^{\mathsf T}$。第二个左侧行是第一个的两倍，所以 $y^{\mathsf T}A=0$，而 $y^{\mathsf T}b=-2+3=1$，无解证书通过。对 $b=(1,2,0)^{\mathsf T}$ 取 $x=(1,0,0)^{\mathsf T}$，$Ax$ 等于第一列 $(1,2,0)^{\mathsf T}$，有解证书通过。右侧的变动改变了同一个左侧关系对应的右侧读数。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 首行不变。第二行变为 $(0,-3)$，右侧为 $0-2\cdot2=-4$；第三行也变为 $(0,-3)$，右侧为 $3-3\cdot2=-3$。第三行再减去第二行，得到 $(0,0)$ 对应右侧 $1$。用原始行记号表示，这一行是
$$
(R_3-3R_1)-(R_2-2R_1)=R_3-R_2-R_1
$$
的左侧和右侧。因此取 $y=(-1,-1,1)^{\mathsf T}$，直接核对 $y^{\mathsf T}A=(0,0)$ 且 $y^{\mathsf T}b=-2-0+3=1$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 取 $x=(1,0)^{\mathsf T}$，残差为 $(0,-10^{-k})^{\mathsf T}$，Euclidean 范数为 $10^{-k}$。取 $y=(0,10^k)^{\mathsf T}$，有 $y^{\mathsf T}A=0$ 且 $y^{\mathsf T}b=10^k10^{-k}=1$。候选只让残差任意小，而固定的每个输入中残差第二项无论选什么 $x$ 都非零。小量可与大的证书系数相乘成为一，故不存在逻辑矛盾。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 在 $\mathbb Q$ 中唯一解是 $1/2$；在 $\mathbb Z$ 中，左侧总是偶数，不可能等于一。但无论允许整数还是有理数作 $y$，$2y=0$ 都迫使 $y=0$，不可能令 $yb=1$。所以若有解一枝要求整数解，无解一枝仍用 (15.1)，这样两枝在该输入上都没有证书。定理的完备性使用了域上的行变换和除法；这里真正的障碍是整除，不是有理列空间中的线性关系。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 若 $m=0$，右侧是空向量，无方程可违反，任一 $x\in\mathbb Q^n$ 都可作第一证书；无第二证书，因为空点积等于零。若 $n=0$，唯一候选是空向量，它经 $A$ 送到 $0\in\mathbb Q^m$。当 $b=0$ 时即为解；若有 $b_i\ne0$，取 $y=e_i/b_i$，$y^{\mathsf T}A$ 是长度零的零行，$y^{\mathsf T}b=1$。当 $m=n=0$，两种描述一致：唯一解是空向量。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 取 $I=J=(1,2)$。则 $B=\operatorname{diag}(2,3)$、$W=\operatorname{diag}(1/2,1/3)$，先有 $BW=I_2$。再算
$$
U=\begin{pmatrix}2&0\\0&3\\2&3\end{pmatrix},
\qquad V=W A_{I,:}=\begin{pmatrix}1&0&1\\0&1&2\end{pmatrix}.
$$
$UV$ 的前两列就是 $U$ 的两列，第三列等于第一列加两倍第二列，是 $(2,6,8)^{\mathsf T}$。三列逐一与给定 $A$ 相同，故因子分解给秩上界二，而可逆方块给下界二。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 末行给出 $x_2=2-x_3$，首行因此给 $x_1=-x_3$，中间一行与首行等价。取
$$
x_0=(0,2,0)^{\mathsf T},\qquad Z=(-1,-1,1)^{\mathsf T},\qquad L=(0,0,1).
$$
检查 $Ax_0=(4,8,2)^{\mathsf T}$，$AZ=(-1-2+3,-2-4+6,-1+1)^{\mathsf T}=0$，且 $LZ=1$。例 16.2 已证明秩为二，故全部解为 $(-u,2-u,u)^{\mathsf T}$，$u\in\mathbb Q$，每个参数就是解的第三坐标。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 对 $A=\operatorname{diag}(1,0)$，用 $U=A,V=I_2$ 给出长为二的因子分解，只得到 $\operatorname{rank}A\le2$；实际秩为一，声称“秩等于二”不成立。对 $A=I_2$，选择首行首列得到 $B=(1)$、$W=(1)$，只得到 $\operatorname{rank}A\ge1$；实际秩为二，声称“秩等于一”也不成立。两份检查都可返回真，分别处于秩的两个相反方向；准确声称某个秩要两条不等式同时匹配这个数。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** $Ax_0=2$ 成立，两个重复列首坐标都为零，所以 $AZ=0$ 也成立。但任何 $LZ$ 的两列相等，不可能等于 $I_2$。例如真解 $(2,0,1)^{\mathsf T}$ 被漏掉，因为给出的所有 $Zu$ 第三坐标都为零。改用
$$
Z=\begin{pmatrix}0&0\\1&0\\0&1\end{pmatrix},
\qquad L=\begin{pmatrix}0&1&0\\0&0&1\end{pmatrix}.
$$
此时 $AZ=0$、$LZ=I_2$；$A$ 秩为一，确需两个方向，所以修正后的族包含所有真解。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 因已知可解，任选一个 $x_0$ 后，解集是 $x_0+\ker A$。定理 16.3 给出方向空间维数 $n-r$。当 $r=n$ 时这个空间只有零向量，因此解唯一；若 $r<n$，有非零方向 $z$，所以 $x_0$ 与 $x_0+z$ 是两个不同的解。$r=0$ 时 $A=0$，可解性迫使 $b=0$。秩证书可取 $I,J$ 为空、$W=I_0$，用空内下标核对 (16.1)；完整解集证书可取 $x_0=0,\ Z=L=I_n$，给出全部 $\mathbb Q^n$。若 $m<n$，秩至多 $m$，故可解时必不唯一。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**习题 17.1 解。** 先将第一条写成 $-x-y\le-4$，其余两条分别为 $x\le1,y\le2$。三行各取权重一，左边恰为零，右边是 $-4+1+2=-1$。故 $y=(1,1,1)^{\mathsf T}$ 是非负证书，且已经归一。它乘回三条原始约束就得 $0\le-1$，不依赖使用何种步骤去找到它。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**习题 17.2 解。** 前两行的 $t$ 系数都负，分别给 $t\ge2z-1$ 和 $t\ge-z/2$，没有上界行，所以无法形成上下界的配对。投影中只有原先就不含 $t$ 的 $-z\le-1$，即 $z\ge1$。给定这样的 $z$，取 $t=\max(2z-1,-z/2)$ 即可回代。例如 $z=1$ 时可取 $t=1$，此时两条下界都是满足的。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**习题 17.3 解。** 以 $y$ 为消去变量，下界为 $y\ge0$、$y\ge x-1$，上界为 $y\le(4-x)/2$，另外须有 $x\ge0$。两条配对约束为 $x\le4$ 与 $3x\le6$（分别由加入上下界两式后消去 $y$ 得出），故投影为 $0\le x\le2$。在 $x=3/2$ 时，$y=1/2$ 取较大的下界，且不超过上界 $5/4$。在 $x=5/2$ 时，第二条配对约束 $3x\le6$ 失败；原来两条界会要求 $y\ge3/2$ 且 $y\le3/4$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**习题 17.4 解。** 写增广行 $r_i=(A_{i,:},b_i)$，证书条件为 $\sum y_ir_i=(0,\ldots,0,-1)$，$y_i\ge0$。若当前正支撑多于 $n+1$ 项，这些增广行在线性空间 $\mathbb Q^{n+1}$ 中有一个非零有理依赖 $\sum z_i r_i=0$，只在该支撑上取 $z_i$ 非零。必要时整体翻号，使至少一个 $z_i$ 为正。令
$$
 \tau=\min_{z_i>0} y_i/z_i>0,\qquad y_i'=y_i-\tau z_i.
$$
新权重仍非负，至少一个过去的正权重变成零；因为依赖关系成立，增广行和不变，仍是归一证书。有限次重复就达到所要支撑上界。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**习题 17.5 解。** 约束 $x\le0,\ -x\le1$ 明显可行，例如 $x=0$。取两个权重都为 $-1$，则左边的带符号系数和是 $-1+1=0$，右边的和是 $0-1=-1$。但乘负数会翻转两个不等号，合法的组合现在是 $0\ge-1$，而不是 $0\le-1$。因此不能只检查左边消掉和右边为负，就忽略乘子符号。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**习题 18.1 解。** 取 $(x,y)=(2,2)$，两条资源约束都取等号，变量也非负，目标为 $10$。非负乘子对 $x+y\le4$ 与 $2x+y\le6$ 各取一，对 $-x\le0,-y\le0$ 各取零。此组合给 $3x+2y\le10$；左右值同为 $10$，乘子和可行点组成最优证书。变量的非负要求没有被省去，只是在上界证书里赋了零权重。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**习题 18.2 解。** 基点 $(0,0)$ 可行，方向 $(1,1)$ 满足 $-d_x=-1\le0$、$d_x-d_y=0\le0$，且目标斜率 $1+2=3>0$，所以无界。若增加 $y\le1$，用一次 $x-y\le0$ 加三次 $y\le1$，得到 $x+2y\le3$。点 $(1,1)$ 满足包含新行的所有约束，目标恰为 $3$；所以有界版的最优值是 $3$，原方向也确实不再满足新的齐次约束 $d_y\le0$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**习题 18.3 解。** 用三倍 $x+y\le4$ 加一次 $t-3x-2y\le0$，得到 $t+y\le12$；用三倍 $2x+y\le6$ 加两次 $t-3x-2y\le0$，得到 $2t-y\le18$。两式再相加消去 $y$，给 $3t\le30$。最终行对两条资源行及阈值行的权重分别为 $3,3,3$，除以阈值行权重后，读出资源乘子 $1,1$。点 $(2,2)$ 配 $t=10$ 通过原系统，因此这个上界是紧的。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**习题 18.4 解。** 将第一条资源约束 $x+y\le4$ 的乘子取一，其余行全取零，得到目标上界 $4$。可行点 $(0,4)$ 达到这个值。由乘子等号条件，全体最优必须满足 $x+y=4$，而在这条线上 $2x+y\le6$ 等价于 $x\le2$；剩下的非负约束给 $0\le x\le2$。所以最优点恰是 $(x,4-x)$、$0\le x\le2$。匹配证书固定了最优值和某些活动约束，未必固定沿这些约束相交所留下的坐标。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**习题 18.5 解。** 若原始点 $x$ 与乘子 $y$ 均通过检查，则最优值 $v_*$ 在 $[c^{\mathsf T}x,b^{\mathsf T}y]$ 内，故 $0\le v_*-c^{\mathsf T}x\le\epsilon$。但是在 $0\le x\le M$ 上最大化 $(\epsilon/M)x$，唯一最优点是 $M$、值为 $\epsilon$。可行点 $0$ 给下界零，对上界约束 $x\le M$ 取乘子 $\epsilon/M$、下界约束取零，就给上界 $\epsilon$。因此证书差值恰为 $\epsilon$，而这个原始可行点到唯一最优点的距离是 $M$。要用目标差控制位置，还需要额外的尺度或几何条件。

</div>

## 第十九章

[返回第十九章习题](19_rational_positive_semidefinite_and_negative_witness_certificates.md#习题)

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1。** 取两个向量 $u_1=(1,1,0)^\top$、$u_2=(0,1,-1)^\top$ 和权重 $2,1$。重建矩阵为
$$
2u_1u_1^\top+u_2u_2^\top
=\begin{pmatrix}2&2&0\\2&2&0\\0&0&0\end{pmatrix}
+\begin{pmatrix}0&0&0\\0&1&-1\\0&-1&1\end{pmatrix}
=A .
$$
核由 $x+y=0,\ y-z=0$ 给出，所以等于 $\mathbb R(-1,1,1)^\top$；两个等式独立，核一维，秩为二。若只保留“有两个平方”而不核对独立性，就不能从项数直接读出秩。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2。** 主元 $d=1$，下方块 $B=1$，耦合 $r=2$，故 $S=1-4=-3$。取剩余坐标 $y=1$，回代 $x=-2$，于是 $v=(-2,1)^\top$。直接计算 $v^\top A v=4+4(-2)+1=-3<0$。正对角只检查了单坐标方向，不能检查这两个坐标一起变化的方向。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3。** 取 $v=(1,0,1)^\top$；对角项都零，交叉项为 $2a_{13}=-4$，故证人通过。空平方和右端是零矩阵，它不是仅作对角相等的检验。这里 $a_{13}=-2$，即使所有对角元都为零，矩阵也不等于零。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4。** 取 $\operatorname{diag}(-1,-1,1)$，行列式等于 $1$，但第一标准基向量上的二次型为 $-1$。二维取 $\operatorname{diag}(0,-1)$，其一阶左上顺序主子式为零，二阶行列式也是零；第二标准基向量使二次型为 $-1$，故仍不半正定。后例说明不可以把正定性的严格顺序主子式判据中的不等号直接改成非严格不等号。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5。** 二次型是 $(x+2y)^2+\lambda y^2$。若 $\lambda>0$，两平方同时为零只可能 $x=y=0$，故正定，核为零。若 $\lambda=0$，半正定但不正定，核是 $\mathbb R(-2,1)^\top$。若 $\lambda<0$，$(-2,1)^\top$ 给二次型值 $\lambda<0$；行列式等于 $\lambda$ 且非零，所以这时矩阵虽然非半正定，核仍为零。

</div>

## 第二十章

[返回第二十章习题](20_univariate_interval_sum_of_squares_and_rational_gram_certificates.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1。** 用 $v_1=(1,x)^\top,v_0=(1)$，在第一种格式下可取
$$
G_0=\begin{pmatrix}1/2&-3/4\\-3/4&3/2\end{pmatrix},\qquad G_1=(1/2).
$$
前一二次型为 $1/2-(3/2)x+(3/2)x^2$，加上 $(1/2)x(1-x)$ 就重建 $p$。$G_0$ 的主元 $1/2>0$，行列式为 $3/16>0$，故其 Schur 补为正；$G_1$ 也正定。对 $p-1/4$，在 $x=1/2$ 左边为零，但若 $G_0$ 正定，非零向量 $v_1(1/2)$ 的二次型严格正，另一项非负，所以不可能重建那个零。这里仅能要求半正定，例如单独平方 $(x-1/2)^2$ 就能通过。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2。** 取第一块为 $3\times3$ 零矩阵。第二块在 $v_1=(1,x)^\top$ 的基底上取
$$
G_1=\begin{pmatrix}1/9&-1/3\\-1/3&1\end{pmatrix}
=\begin{pmatrix}-1/3\\1\end{pmatrix}\begin{pmatrix}-1/3&1\end{pmatrix}.
$$
它的二次型为 $(x-1/3)^2$，乘 $x(1-x)$ 重建 $p$。半正定证书正是所给的外积。端点 $0,1$ 由权重取零，$1/3$ 由平方取零；其余区间点两因子都严格正。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3。** 奇数格式的两组各取一个平方：$(1-x)(x-1/2)^2+x\cdot1^2$。当 $x>0$ 时第二项严格正；当 $x=0$ 时第一项为 $1/4$，所以全区间严格正。两组各在 $v_1$ 上使用一个系数向量的外积，分别由 $(-1/2,1)^\top$、$(1,0)^\top$ 生成；两块均只有秩一，并不正定。命题说严格正时**可以找到**正定表，不要求每个通过检查的表都正定。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4。** 拆开因子得
$$
q(t)=\bigl(t(t^2-1)\bigr)^2+2\bigl(t^2-1\bigr)^2.
$$
两个权重都为正有理数，两个多项式都只有整数系数，恒等式展开即可核对。$q$ 的次数为六，故引理 20.1 允许被平方的多项式次数至多三；此处是三和二，正合该界。若一定要写成无权的两个平方，第二项可把 $\sqrt2$ 吸收进去，但核对这份有理证书时完全不需要。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5。** 可取 $p(x)=(x-1/2)^2-1/16$。两个端点都是 $3/16>0$，但中点 $1/2$ 上的值为 $-1/16<0$。在这个点，式（20.1）的每个平方非负、所有权重非负，其右侧无法成为负数。如果有人交来对应的 Gram 表，也必有至少一个系数匹配或半正定条件核对失败；这个有理点直接给出否定证据。

</div>

## 第二十一章

[返回本章习题](21_signed_remainder_sturm_count_certificates.md#习题)。

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 链为 $p_0=x^2-2,\ p_1=2x,\ p_2=2$，因为 $p_0=(x/2)p_1-p_2$，且最后是非零常数。端点符号按序为 $(+,-,+),(-,-,+),(-,+,+),(+,+,+)$，变化数为 $2,1,1,0$。因此 $(-2,-1)$ 有一根，$(-1,1)$ 无根，$(1,2)$ 有一根。每个隔离端点首项不为零，应用的是开区间计数。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 链为 $x^2-1,2x,1$。在 $-2$ 得 $(+,-,+)$，$V(-2)=2$；在 $0$ 得 $(-,0,+)$，删零后是 $(-,+)$，$V(0)=1$；在 $2$ 得 $(+,+,+)$，$V(2)=0$。首项在 $0$ 为 $-1$ 不为零，内部项过零按证明不改邻近变化数，所以可以取这个端点。于是两个开区间的根数都是一。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 按式 (21.1)，若 $p_2=-2$，则必须有 $x^2-2=q_1(2x)+2$，也就是 $x^2-4=2xq_1$。左边在 $x=0$ 为 $-4$，右边为零，所以没有这样的多项式 $q_1$。用这份错误链，$-2$ 处符号为 $(+,-,-)$，$2$ 处为 $(+,+,-)$，均有一次变化，错误地给零根。不是只要除式次数正好或终项为常数就可以通过。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** $p=x^3-3x+2,\ p'=3x^2-3$，且 $p=(x/3)p'-(2x-2)$，$p'=\frac32(x+1)(2x-2)$，故首一最大公因式为 $x-1$。平方自由部分为 $p_{\mathrm{sf}}=(x-1)(x+2)=x^2+x-2$，链为 $x^2+x-2,\,2x+1,\,9/4$：乘上商 $x/2+1/4$ 后的常数是 $1/4$，因此要减 $9/4$。在 $-3$ 的符号是 $(+,-,+)$，在 $3$ 全正，差为 $2$。原先两根是 $1$ 的二重根、$-2$ 的单根；不同根数 $2$ 与计重数的总数 $3$ 不同。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** $p=x^3-2x$ 的最高系数为 $1$，$M=2$，式 (21.3) 可取 $R=4>3$。链 $(x^3-2x,3x^2-2,4x/3,2)$ 在 $-4$ 的符号为 $(-,+,-,+)$，在 $4$ 全正，故全局实根数是三。已交的两个区间分别给 $2-1=1$ 和 $1-0=1$，都确实隔离了一根，却只交了两根。例中的 $(-2,-1)$ 给 $3-2=1$，正是缺的一段。仅验证已报区间的真实性，不能代替全局覆盖检查。

</div>

## 第二十二章

[返回本章习题](22_real_algebraic_root_identity_and_sign_certificates.md#习题)。

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 对第一项 $g=p=x^2-2$，首一最大公因式为 $p$，所以在 $\alpha$ 处为零。对后两项选同一改进区间
$$
J=(141/100,10/7),\qquad
p(141/100)=-119/10000,\quad p(10/7)=2/49.
$$
上一章的三项链在左端符号 $(-,+,+)$、右端全正，故 $J$ 正好含唯一根 $\alpha$。整个 $J$ 位于 $(7/5,3/2)$ 内，故 $x-3/2$ 严格负而 $x-7/5$ 严格正；两条直线的零点均不在闭的细化区间内。没有使用小数近似判号。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 记 $p=x^2-2,q=x^3-2x$。取 $d=p$、$P=1,G=x,U=1,V=0$，则 $p=dP,\ q=dG,\ Up+Vq=d$，所以 $d$ 是首一最大公因式。相交区间是 $(5/4,3/2)$；$d(5/4)=-7/16$，$d(3/2)=1/4$，而 $d'=2x$ 在区间两端都正、Sturm 终项恒为 $2$，故变化差为一。它有一个公共根，两个表示因此相同。多项式 $q$ 额外含根 $0$，却不在这个隔离区间，不影响这一判断。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 令 $p=x^2-2,\ q=5x-7$，精确相除给
$$
p=(x/5+7/25)q-1/25,\qquad
1=-25p+(5x+7)q .
$$
故最大公因式为一，不可能共享根。给 $\alpha$ 用 $(141/100,3/2)$，$p$ 左端 $-119/10000$、右端 $1/4$，在正区间只增加，确有一根。给 $\beta$ 用 $(1,141/100)$，因为 $q(1)=-2$、$q(141/100)=1/20$ 且 $q'=5$，也恰一根。两开区间只接在各自非根端点，严格次序为 $\beta<141/100<\alpha$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** $g'=(x-3/2)(3x-7/2)$，在两个不同的 $g$ 根里，$1$ 不同时是 $g'$ 的根，$3/2$ 恰在 $g'$ 里出现一次。首一最大公因式为 $x-3/2$，平方自由部分是 $(x-3/2)(x-1)$。用 $J=(7/5,10/7)$，$p$ 左端负、右端正且正区间唯一；$g$ 的两个根 $1,3/2$ 均不在闭区间。取有理点 $r=99/70$，有
$$
 g(r)=(-6/70)^2(29/70)>0.
$$
无根的区间内保持此严格符号，故 $g(\alpha)>0$。保留重因子的原 $g$ 和去重后仅作计数用的商，不能混成同一个符号函数。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** $1000(p-q)=1$，所以首一公因式为一，根不相同。令 $s=14143/10000$，则 $s^2=200024449/10^8$，故 $p(s)=24449/10^8>0$ 而 $q(s)=-75551/10^8<0$。$p(1)<0$、$q(2)>0$，两多项式在 $(1,2)$ 都严格增加，从而 $(1,s)$ 隔离 $p$ 的正根、$(s,2)$ 隔离 $q$ 的正根。尽管它们可近到同一组前几位小数，严格次序仍是 $p$ 的根小于 $q$ 的根。

</div>

## 第二十三章

[返回第二十三章习题](23_sturm_tarski_queries_and_signed_root_sums.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** $g=1$，$P'Q=2x^2+2x$，除以 $P$ 后余式为 $B=2x+4$。再除 $A=x^2-2$ 以 $B$，余式为 $A(-2)=2$，故负余式链是 $(x^2-2,2x+4,-2)$。在 $-2$ 处符号为 $(+,0,-)$，删零得 $V(-2)=1$；在 $0$ 是 $(-,+,-)$，得 $V(0)=2$；在 $2$ 是 $(+,+,-)$，得 $V(2)=1$。两个区间的符号和分别为 $-1,+1$。不能把内部项为零的端点错当成原多项式的根端点。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** $g=x-1$，所以 $A=x+1$、$N=2x$、$B=-2$。余式链是 $(x+1,-2)$，在 $-2$ 都负，$V(-2)=0$；在 $2$ 首正末负，$V(2)=1$。故查询为 $-1$。被完全消去的根是 $1$，那里 $Q(1)=0$；剩下根 $-1$ 的 $Q$ 值为 $-2$，确给一个负贡献。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** $g=1$、$B=P'Q=-2x$（已经是低次数），从 $A=x^2-1$ 除以 $-2x$ 得余式 $-1$，故第三项是 $1$。在 $-2$ 符号为 $(+,+,+)$、$V=0$，在 $2$ 为 $(+,-,+)$、$V=2$。相减给 $-2$，因为两个实根处的谓词都为负。若把第二项换为正的 $2x$，已经改变原查询，而非仅换一种不影响结果的书写。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 关于常数 $1$ 的查询就是不同根数，得 $3$。对 $Q=x^2$，$g=x,A=x^2-1,N=(3x^2-1)x$，所以 $B=2x$，余式链为 $(x^2-1,2x,1)$。端点变化数为 $2,0$，符号和得 $2$。对 $Q^2=x^4$ 仍有 $g=x$，将 $(3x^2-1)x^3$ 对 $x^2=1$ 化简，余式仍是 $2x$，故查询也为 $2$。三个根中只有两个在平方谓词上给正贡献，另一个必须是零值；此根就是 $0$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 去重后可用 $P=(x-1)(x+2)=x^2+x-2$，此时 $g=1$，$P'Q=2x^2+x$ 模 $P$ 的余式为 $4-x$。再取负余式，最后常数为 $-P(4)=-18$，故两端 $-3,3$ 的符号都是 $(+,+,-)$、变化数都是一，查询为零。不同根 $-2,1$ 恰一负一正。按原重数加权则是 $-1+2=1$。这不是两套算法对同一口径给了冲突结果，而是问题定义不同。

</div>

## 第二十四章

[返回第二十四章习题](24_finite_sign_tables_and_univariate_certificates.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** $P$ 的三个不同根为 $-1,0,1$；可直接用这些精确值算查询：$T_0=3$，$T_1=-1+0+1=0$，$T_2=1+0+1=2$。式 (24.1) 给 $N_+=1,N_-=1,N_0=1$。特别是仅看 $T_1=0$ 不能得出全零，第二次平方查询区分了抵消与零值。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 若 $Q_2=x-1/2$，以 $(-,-),(-,+),(+,-),(+,+)$ 为顺序的计数是 $(2,0,0,2)$，积的符号全正，所以 $T_{(1,1)}=4$。若 $Q_2=x^2-2$，在 $-2,-1,1,2$ 的符号对分别为 $(-,+),(-,-),(+,-),(+,+)$，计数为 $(1,1,1,1)$，积的符号两正两负，故查询为 $0$。两组每一列的单号计数都是两负两正，没有记录“是不是同一个根”这层信息，因此边缘表分不出来。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 展开为
$$
 I_+(s_1)I_0(s_2)=
  \tfrac12(s_1^2+s_1-s_1^2 s_2^2-s_1s_2^2).
$$
根 $-1,0,1$ 的符号向量是 $(-1,0),(0,-1),(1,0)$。故 $T_{(2,0)}=2$、$T_{(1,0)}=0$，含两个正指数的 $T_{(2,2)},T_{(1,2)}$ 都为零：每个根上至少一个因子为零。于是模式计数为 $(2+0-0-0)/2=1$，由根 $1$ 实现。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 取 $P=x^2-2,Q=x-1$。对 $Q$ 的余式链是 $(x^2-2,4-2x,-2)$：最后常数为 $-P(2)$。在 $-2,2$ 两端变化数均为一，后端的中间项零应删除，所以 $T_1=0$。对 $Q^2$，首余式变成 $6x-8$，末常数为 $-P(4/3)=2/9$，两端变化数分别为 $2,0$，故 $T_2=2$。由 (24.1)，$Q>0$ 的根恰一个；它在 $1$ 与 $2$ 之间，因为这里 $P$ 变号且整段 $Q>0$。这个存在证明不需要用小数比较 $1$ 与某个近似根。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 四个内零点为 $-2,-1,1,2$。选开段样本 $-5/2,-3/2,0,3/2,5/2$，依次得到关于 $(x^2-1,x^2-4)$ 的符号对 $(+,+),(+,-),(-,-),(+,-),(+,+)$；各段内无零点，所以符号恒定。四个零点中，每个至少使一个要求严格的谓词为零；区间端点 $\pm3$ 使第二项为正，也不合格。故解集恰为 $(-2,-1)\cup(1,2)$。若只在四个等式根上查表，将四个点都排除后仍对开段毫无信息，恰会漏掉全部解。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1 解。** 取
$$
 G=\begin{pmatrix}1&0&0\\0&1&1\\0&1&1\end{pmatrix}
 =\begin{pmatrix}1\\0\\0\end{pmatrix}\begin{pmatrix}1&0&0\end{pmatrix}
  +\begin{pmatrix}0\\1\\1\end{pmatrix}\begin{pmatrix}0&1&1\end{pmatrix}.
$$
后式为两个有理外积之和，所以精确证明半正定。另一方面，
$$
 v^{\mathsf T}Gv=1+x^2+2xy+y^2=1+(x+y)^2 .
$$
常数项、一元平方项以及交叉项系数全都匹配。矩阵虽有一个零方向，仍是有效半正定证书。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2 解。** 取 $G_+=\operatorname{diag}(0,1,0)$，则 $v^{\mathsf T}G_+v=x^2$ 且 $G_+$ 半正定。再取
$$
 G_- =\begin{pmatrix}0&0&1/2\\0&0&0\\1/2&0&0\end{pmatrix}.
$$
同样有 $v^{\mathsf T}G_-v=2(1/2)x^2=x^2$，但向量 $(1,0,-1)^{\mathsf T}$ 的二次型为 $-1<0$，故该矩阵不半正定。由此可见系数恒等约束通常允许多个 Gram 表；某一个候选不通过半正定检查，只能说明这张表无效，不能取消另一张有效表所给的平方和证书。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3 解。** 展开 $p=x^2+2xy^2+y^4$，支撑为 $(2,0),(1,2),(0,4)$，三点共线，中间点为两端点的中点。因此 Newton 多面体是连接 $(2,0),(0,4)$ 的线段；半缩放后的端点为 $(1,0),(0,2)$。该线段满足 $2\alpha_1+\alpha_2=2$ 且 $0\le\alpha_1\le1,0\le\alpha_2\le2$，非负整数点只有两个端点。由定理25.2，任意平方和表示中的每个非零平方根项只能是 $Ax+By^2$，不能加入常数、$y$ 或 $xy$。这是对任意候选表示的支撑限制，而不只是原给定平方的观察。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4 解。** 该半三角形中的指数 $(i,j)$ 必满足 $j\le2i,i\le2j,i+j\le3$，且 $i,j$ 为非负整数。若 $i=0$，必有 $j=0$；若 $i=1$，则 $j$ 只能是一或二；若 $i=2$，则 $j$ 必为一；若 $i\ge3$，由 $j\ge i/2$ 与 $i+j\le3$ 矛盾。因此支撑只允许
$$
 (0,0),(1,1),(1,2),(2,1).
$$
要让两指数之和为 $(2,2)$：零的伙伴必须是未列出的 $(2,2)$；$(1,2)$ 的伙伴须为未列出的 $(1,0)$；$(2,1)$ 的伙伴须为未列出的 $(0,1)$；只剩 $(1,1)$ 与自身相配。故系数应为每个平方根中 $xy$ 项系数的平方之和，不能为负三。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5 解。** 令 $c=(0,1,1,0)^{\mathsf T}$、$d=(-1,0,0,1)^{\mathsf T}$，取
$$
 G=2cc^{\mathsf T}+3dd^{\mathsf T}
 =\begin{pmatrix}3&0&0&-3\\0&2&2&0\\0&2&2&0\\-3&0&0&3\end{pmatrix}.
$$
任意实向量的二次型都是两个非负加权平方，故矩阵半正定。并且
$$
 v^{\mathsf T}Gv=3+2x^2+2y^2+4xy-6xy+3x^2y^2
               =3+2x^2+2y^2-2xy+3x^2y^2 ,
$$
与分别展开 $2(x+y)^2+3(xy-1)^2$ 完全一致。由于两外积的和至多秩二，四阶表不可能严格正定，但半正定已足以证实全局非负。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1 解。** 一次 Bernstein 基为 $B_{0,1}(x)=1-x,B_{1,1}(x)=x$。由多项式双线性，其四个张量系数恰为四个角上的函数值：
$$
 b_{00}=1,\quad b_{01}=0,\quad b_{10}=2,\quad b_{11}=2.
$$
直接验证展开
$$
 p=(1-x)(1-y)+2x(1-y)+2xy=1+x-y+xy.
$$
四个系数均非负且基函数在盒内非负，故得到整个单位盒上的非负证书。它在 $(0,1)$ 处取零，不是严格正的例子。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2 解。** 配方得 $p=(x-1/2)^2+1/12$，故正下界 $\delta=1/12$。只有二次单项式对常数 $C$ 贡献非零，等于 $(1/2)\cdot2\cdot1=1$，因此推论26.3 保证取 $N>12$ 即所有系数严格正。直接算 $N=4$，
$$
 b_{i,4}=\frac{i(i-1)}{12}-\frac i4+\frac13
 \quad (i=0,1,2,3,4).
$$
其依次为 $1/3,1/12,0,1/12,1/3$，所以次数四已经给非负证书，但并没有所有系数严格正，证实了充分升阶条件并非必要，而且低阶证书的最小系数可能比真实下界更小。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3 解。** 次数 $N$ 的系数为
$$
 b_{i,N}=\frac{i(i-1)}{N(N-1)}-\frac iN+\frac14 .
$$
当偶数 $N\ge2$ 且 $i=N/2$，代入得到
$$
 b_{N/2,N}=\frac{N-2}{4(N-1)}-\frac12+\frac14=-\frac1{4(N-1)}<0 .
$$
但原多项式处处等于一个实数平方，永不为负。这个系数只给 (26.3) 中一个可能较粗的下界；由于 Bernstein 基平滑地加权各个系数，某个负系数并不要求存在一个位置使多项式只等于这一系数。因此不能拿负系数代替真正负值的见证点。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4 解。** 作代换 $x=2+t,y=2u-1$（$t,u\in[0,1]$），多项式变成 $t+4u^2-4u+2$。第二部分用二次 Bernstein 基展开，系数为 $(2,0,2)$，这由 $2-4(j/2)+4j(j-1)/2$ 在 $j=0,1,2$ 直接求得。对第一坐标，$t$ 的一次展开系数为 $(0,1)$。由于两种基各自和为一，张量系数 $b_{ij}$ 恰是两组系数相加，得到
$$
 (b_{ij})=\begin{pmatrix}2&0&2\\3&1&3\end{pmatrix}.
$$
全部为非负有理数，因而严格按有理系数验证了原盒处处非负。代换和六个系数足够组成有限证书。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5 解。** 在单位方盒上，$x^2y\ge0$、$xy^2\le1$，故 $p\ge2-1=1$，取 $\delta=1$。原多项式的非零项指数是 $(0,0),(2,1),(1,2)$，系数分别为 $2,1,-1$。所以
$$
 C=\tfrac12[0+2+2]=2 .
$$
共同次数要至少为二，且取 $N>C/\delta=2$，例如 $N=3$ 即够。由 (26.5)，对所有 $(i,j)\in\{0,1,2,3\}^2$，
$$
 b_{(i,j),3}\ge p(i/3,j/3)-2/3\ge 1/3>0 .
$$
因此三级张量基的全部十六个有理系数均为严格正，给出 $p\ge1/3$ 的系数证书。真实简单下界一更强，这反映了统一系数误差估计的保守性。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1 解。** 设 $f_1=xy-1,f_2=y^2-1$。直接计算
$$
   y f_1-x f_2=y(xy-1)-x(y^2-1)=x-y.
$$
所以 $x-y\in(F)$。字典序 $x\succ y$ 下，$\operatorname{LM}(f_1)=xy$、$\operatorname{LM}(f_2)=y^2$，两者均不能整除 $x$ 或 $y$。故除法的非零余式是 $x-y$ 自身。它是理想中的非零多项式，却没有可以被基的首单项式整除的首项 $x$，违反 Gröbner 基定义。因此 $F$ 不是 Gröbner 基。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2 解。** 令 $g_1=x-y,g_2=y^2-1$。上一题已有 $g_1=yf_1-xf_2$，而 $g_2=f_2$，故 $(G)\subseteq(F)$。反过来
$$
           f_1=yg_1+g_2,\qquad f_2=g_2 ,
$$
所以 $(F)\subseteq(G)$。首单项式为 $x,y^2$，最小公倍式为 $xy^2$。S-多项式为
$$
 y^2g_1-xg_2=x-y^3=g_1-yg_2 .
$$
最后表示的两个乘积首单项式为 $x,y^3$，均严格小于 $xy^2$。由定理27.4，$G$ 是 Gröbner 基。至此已分别检查理想相同与基的有效性，不能因仅满足后者而省略前者。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3 解。** 用 $g_1=x-y^2,g_2=y^3-1$，
$$
 \begin{aligned}
 x^2y-1&=y(x+y^2)g_1+(y^5-1)\\
       &=y(x+y^2)g_1+y^2g_2+(y^2-1).
 \end{aligned}
$$
末项 $y^2-1$ 的两个单项式均不被 $x$ 或 $y^3$ 整除，因此是已经认证的 Gröbner 基下的唯一余式。它不是零多项式，故 $x^2y-1\notin I$。注意原多项式在某些公共根上可以为零，但这不是理想成员的判定条件。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4 解。** 两个首一单项式为 $x^2,y^2$，最小公倍式 $x^2y^2$。对应 S-多项式为 $y^2x^2-x^2y^2=0$，证书所有乘子取零即可，因此由定理27.4，$G$ 为 Gröbner 基。对给出的多项式，
$$
 x^3+xy+y^4-1=x g_1+y^2 g_2+(xy-1).
$$
末两项 $xy$、$1$ 都不能被 $x^2$ 或 $y^2$ 整除，所以余式为 $xy-1\ne0$。由定理27.3，待判多项式不在理想中。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5 解。** 单项式序以 $1$ 为最小单项式。若某首一多项式的首单项式为 $1$，则其余任何若存在的非零项只能有严格小于 $1$ 的单项式，这不可能，所以它恰等于常数多项式 $1$。理想包含 $1$ 时，任意 $p=p\cdot1$ 都属于该理想，因此 $I=R$。此前与原方程组理想相同的证书意味着有恒等式 $1=\sum_i a_i f_i$。若有公共零点 $z$，在该点代入恒等式右侧为零、左侧为一，产生矛盾。所以在任何含有理数域的域中均无公共解。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1 解。** 两个除式本身为单项式，最小公倍式 $x^2y^3$ 给 S-多项式 $y^3x^2-x^2y^3=0$，由定理27.4 为 Gröbner 基，与所选单项式序无关。一个单项式不被 $x^2$、$y^3$ 整除，恰意味着 $x$ 指数小于二、$y$ 指数小于三。因此
$$
 \mathcal B=(1,y,y^2,x,xy,xy^2),\qquad
 \dim_{\mathbb Q}\mathbb Q[x,y]/I=6.
$$
$xy^2$ 本身是标准单项式，其余式为自身，不属于理想；$xy^3=x\cdot y^3$ 的余式为零，故属于理想。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2 解。** 上一章习题27.2 已验证该 Gröbner 基。首单项式为 $x,y^2$，标准基为 $(1,y)$，在商环中 $x=y$、$y^2=1$。乘 $y$ 的两列分别来自 $y\cdot1=y$、$y\cdot y=1$，故
$$
 M_x=M_y=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
共同左本征向量为 $(1,1)$、$(1,-1)$，两个矩阵在它们上的本征值分别都是 $1$、$-1$。由定理28.4，公共复零点为 $(1,1)$ 和 $(-1,-1)$。若独立地给 $M_x$ 选取本征值 $1$、给 $M_y$ 选取本征值 $-1$，则不存在同时对应的非零左本征向量，这组数也不满足原式 $x=y$，因而不能报作公共零点。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3 解。** 商代数内有 $x=y^2,y^3=1$，所以
$$
 x^2+y=y^4+y=2y .
$$
直接约去所得唯一余式为 $2y$。由例28.5，$M_x=M_y^2$ 且 $M_y^3=I$，因此
$$
 (M_x^2+M_y)e_1
 =(M_y^4+M_y)e_1=2M_y e_1=2e_2 .
$$
在基 $(1,y,y^2)$ 下即为列向量 $(0,2,0)^\mathsf T$。矩阵计算和多项式约去完全一致，因为它们都在同一个经过认证的商环里计算。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4 解。** 单个除式 $x^3$ 已是 Gröbner 基（没有需要检查的不同除式对，定理27.4 条件自动成立）。标准单项式为 $1,x,x^2$，乘 $x$ 的列矩阵为
$$
 M_x=\begin{pmatrix}0&0&0\\1&0&0\\0&1&0\end{pmatrix}.
$$
其平方将 $e_1$ 送到 $e_3$，所以 $M_x^2\ne0$，其三次方为零，最小幂零指数为三。$x^2$ 的余式为自身，因而不属于 $(x^3)$；但公共复零点只有 $x=0$，所以 $x^2$ 在所有这些点上都取零。这个例子区分了理想的幂零信息和点集上的值。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5 解。** 这里 $x^2=-1$ 在商环中成立。基 $(1,x)$ 下
$$
 M_x=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
 \qquad \det(tI-M_x)=t^2+1.
$$
所以矩阵有两个不同的复本征值 $i,-i$；行向量 $(1,i)$、$(1,-i)$ 分别是共同左本征向量（此处只有一个矩阵）。由定理28.4，公共复零点正是 $i,-i$。商代数的有理及复维数均为二，确为有限正维；但实数平方非负，$x^2+1$ 在实轴严格为正，根本没有实解。有限矩阵的复本征空间存在性依赖复域上的多项式有根，不保证实矩阵存在实本征值。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 未匹配的左点只有 $b$。先沿未匹配边 $b\to1$，再沿匹配边 $1\to a$；然后沿未匹配边 $a\to2$ 与匹配边 $2\to c$。右点 $3$ 没有邻边，不能到达。故 $S=\{a,b,c\}$、$T=\{1,2\}$，且 $C=(L\setminus S)\cup T=\{1,2\}$。每条允许边的右端都在 $C$ 里；覆盖与给定匹配各有两项，验证了最大匹配大小为二。由于 $|S|=3$ 而 $|N(S)|=2$，左侧至少剩一个点未配，而当前确实既不能再配第三个点，也不必剩下两点。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 若所有方向都左指右，源点 $b$ 只能到达右点 $1$，不能再沿匹配边走回 $a$，错误搜索会报告没有到未匹配右点 $2$。正确定向却有 $b\to1\to a\to2$，其中中间的 $1\to a$ 是旧匹配边。翻转后去掉 $a1$、加入 $b1,a2$，得到大小二的匹配。错误搜索所得 $S=\{b\}$、$T=\{1\}$ 产生 $C=\{a,1\}$，确是覆盖，却有两点，而旧匹配只有一边。等大检查没有通过，不能认证旧匹配最大。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** 记二分图两边为 $\{a,b\}$ 与 $\{1,2\}$。最小覆盖可取整个左侧，也可取整个右侧，二者都覆盖全部四条边。最大匹配可取 $\{a1,b2\}$ 或 $\{a2,b1\}$，每份都由等大的覆盖认证。选一个左点与一个右点却会漏掉另一个左点与另一个右点之间的边；例如 $\{a,1\}$ 不覆盖 $b2$。等大证书钉住的是所有候选都不可超过的整数，而同一个整数可以由多份不同的匹配实现。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 在第一块 $K_{3,2}$ 里能匹配两边中的两个，在第二块 $K_{2,3}$ 里也能配两个，共得四边；由于两块没有跨接，且各自的小侧只有两个点，任何匹配至多四边。取 $S_0$ 为第一块的三个左点，其邻集正是第一块两个右点，故 $|S_0|-|N(S_0)|=1$，正是整个左侧实际缺额 $5-4$。若只取全体 $L$，其邻集是全体 $R$，两边数目都为五，差是零；第二块多出来的右点无法借给第一块，这正是单看总数会漏掉的障碍。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 提交所谓匹配列表 $[a1,a1]$ 与覆盖列表 $[1,2]$。两列表长度都为二，而图中的唯一边确由点 $1$ 覆盖。如果只检查每个匹配记录是否属于允许边，也会通过。遗漏的是端点互异与集合基数的检查：这两个匹配记录用了同一个左端和同一个右端，实际上只是一条边。正确记录为 $M=\{a1\}$、$C=\{1\}$，两集合基数都为一，且每项都符合各自定义，故正确认证大小一。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 对角指派的费用是 $3+4=7$。换位图上 $1\to2$ 的权为 $1-3=-2$，$2\to1$ 的权为 $2-4=-2$；总权 $-4$，所以互换两个右端得到费用 $3$。对改进后的指派取 $u_1=1,u_2=2,v_1=v_2=0$。逐行看第一行的两条不等式为 $1\le3$、$1\le1$；第二行为 $2\le2$、$2\le4$。两个改配选中的非对角边恰好等号，故这份指派达到下界 $1+2=3$，已最优。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 对角费用全零，故三条非自环的权依次为 $-2,1,2$。唯一非平凡简单圈的总权为 $1>0$，自环均为零，故无负圈。由新源点出发，到 $1$ 的最短值为 $0$，到 $2$ 可经 $1$ 得 $-2$，再到 $3$ 得 $-1$；围绕完整一圈只增加 $1$，故 $b=(0,-2,-1)$ 已是最短值。于是 $v=(0,-2,-1)$，$u=(0,2,1)$。对角相加皆零；对三条额外边，三个和依次为 $-2,1,1$，都不超过对应费用 $-2,1,2$。负弧只意味着单个左点改接某个已被占用的右点更便宜，并不能单靠这一弧产出合法指派；使配对仍为双射，需要闭合成圈。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 对任意可行指派 $\nu$，新总费用等于 $C(\nu)+\sum_{i\in L}r_i+\sum_{j\in R}s_j$，因为 $\nu$ 让右侧每点正好出现一次。额外的两个和不依赖指派，所以最优集合完全不变。若 $u,v$ 是原价格，在左点放 $u'_i=u_i+r_i$，在右点放 $v'_j=v_j+s_j$。于是 $u'_i+v'_j=(u_i+v_j)+r_i+s_j\le c'_{ij}$，选中边上的旧等号也随之保持。行修正归左、列修正归右；不能把不同列的修正都按当前行一次次重算。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 若每条非选中允许边都严格不等，任何与 $\mu$ 不同的完美指派至少使用其中一条边。把其边不等式相加，便严格高于价格下界，而 $\mu$ 达到下界，故唯一。反向若 $\mu$ 唯一最优，任一非自环的简单有向圈都能换出不同指派，且其总权必须严格为正。若存在这类圈，取 $\delta>0$ 严格小于它们的最小平均弧权（圈的集合有限）；若没有这类圈，任取 $\delta>0$。把每条非自环弧的权减去 $\delta$，自环不动。调整后每个简单圈仍非负，故每个闭走法也非负。

用调整后的权构造到各点的最短路势 $b_i$，仍得 $b_k-b_i\le w_{ik}-\delta$ 对所有非自环弧成立。令 $v_{\mu(i)}=b_i$、$u_i=c_{i,\mu(i)}-b_i$。对每条原来未选中的边 $(i,\mu(k))$ 有 $u_i+v_{\mu(k)}\le c_{i,\mu(k)}-\delta<c_{i,\mu(k)}$；选中的对角边自动等号。故唯一性确实能获得逐条严格的边证书，若手头的证书有非选中边不取严格不等，也不能仅据此否定唯一性：反向构造可能需要换一套价格。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 令 $D=\sum_i u_i+\sum_j v_j$。所有边不等式说明任何可行指派的总费用至少为 $D$，所以最优值 $C^*$ 也满足 $C^*\ge D$。将候选选中边的误差相加，得
$$
 0\le C(\mu)-C^*\le C(\mu)-D\le n\varepsilon .
$$
当费用为整数，两份指派的总费用差也为非负整数，所以 $n\varepsilon<1$ 足以推出差为零。不能把这个条件放宽为 $n\varepsilon\le1$ 后仍无条件断言最优。例如费用矩阵 $\left(\begin{smallmatrix}1&0\\0&0\end{smallmatrix}\right)$ 的对角指派费用为 $1$，而换位费用为 $0$；取 $u=(1/2,0),v=(0,-1/2)$，每条边不等式都成立，选中边两次误差正好各为 $1/2$。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 多项式为 $p=t^2-5t+6$。直接在对角线上算 $4-10+6=0$、$9-15+6=0$，即 $A^2-5A+6I=0$。对 $v=(1,1)^{\mathsf T}$，有 $Av=(2,3)^{\mathsf T}$，故
$$
 K=\begin{pmatrix}1&2\\1&3\end{pmatrix},\qquad
 L=\begin{pmatrix}3&-2\\-1&1\end{pmatrix},\qquad LK=I_2.
$$
这份左逆也就证实轨道前两列独立。命题 31.1 排除次数小于二的非零消去式，故给出的 $p$ 确为最小。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** 对 $A=I_d$，$(A-I_d)^2=0$，所以候选式确实消去。但任取 $v$，$Av=v$，因此两根列相等，不可能有左逆。真正的最小式是 $t-1$：它代入等于 $A-I_d=0$，可取 $v=e_1$ 及其第一坐标读数作为一列的左逆，故次数一已最小；或者注意非零常数多项式给非零的数乘单位阵。这个例子说明消去证据与最小性证据不能共用“等于零”一句话代替。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 对 $p=t^3-2t^2$，Horner 表为 $P_3=I$、$P_2=A-2I$、$P_1=A^2-2A$、$P_0=A^3-2A^2=0$；最后一步用 $A^2=\operatorname{diag}(0,0,4)$ 与 $A^3=\operatorname{diag}(0,0,8)$。轨道矩阵
$$
 K=\begin{pmatrix}0&1&0\\1&0&0\\1&2&4\end{pmatrix}
$$
沿第三列展开，符号为正而前两个坐标的子式为 $0\cdot0-1\cdot1=-1$，所以 $\det K=-4$。二者一起构成最小多项式的证书，而不只是验证 $p(A)=0$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** $Ae_1=2e_1$，所以 $e_1$ 的最小消去式是 $t-2$；$Ae_2=3e_2$，所以另一轨道的是 $t-3$。两个试验所见次数均为一，但任何消去整个矩阵的 $q$ 必有 $q(2)=q(3)=0$，故非零者次数至少二，实际最小式为 $(t-2)(t-3)$。最高单项次数漏掉了“同时消去两个不同方向”的要求。可改用 $e_1+e_2$ 这一条轨道，或者同时核验两份轨道上的消去条件。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 把第 $j$ 根叠列记为 $K_j=\begin{pmatrix}A^jv^{(1)}\\\vdots\\A^jv^{(r)}\end{pmatrix}$，这里竖叠的是向量块，不与次数 $j$ 互换。若 $q(t)=\sum_{j<m}b_jt^j$ 消去 $A$，则对每个固定 $i$ 有 $\sum_{j<m}b_j A^j v^{(i)}=0$。把这些等式按同一顺序竖叠，得到 $\sum_{j<m}b_j K_j=0$；独立性给每个系数 $b_j=0$，故没有低于 $m$ 的非零消去式。已提供的首一消去式就取得最小次数。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 模 $t^2$ 时，$e_2=t^2/4$ 余零而 $e_1$ 余一。模 $t-2$ 只需代入 $t=2$，于是 $e_2(2)=1$、$e_1(2)=0$，正好是另一组余式。矩阵中 $E_2=A^2/4=\operatorname{diag}(0,0,1)$，$E_1=I-E_2=\operatorname{diag}(1,1,0)$，因此 $E_1E_2=E_2E_1=0$；各自的平方不变，且二者相加等于单位矩阵。它们的像分别为第三坐标、前两个坐标所张成的块。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 此时对于任一块，$p_i=q_i=t$，所以 $s_i p_i+t_i q_i$ 总被 $t$ 整除，不可能是 $1$。同一多项式又不可能模同一个 $t$ 同时余 $1$ 和 $0$，因此 (32.1) 与 (32.2) 两步都无法通过。对一阶零矩阵，两个声称的核都是整个 $\mathbb Q$，两块不可能直和，确实不是原空间的投影分解。重复因子必须保留整个幂作为一块来同不同互素因子分开，而不能从一个重复根中制造两个互补子空间。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 模 $t^2$，$t^5$ 消失但余下 $t$；模 $t-2$，余式是 $2^5+2=34$。因此
$$
 f(A)=AE_1+34 E_2
 =\begin{pmatrix}0&1&0\\0&0&0\\0&0&34\end{pmatrix}.
$$
第一项 $AE_1$ 在第二列保留了一个非零上三角条目，说明该块虽然 $A^2$ 在它上面为零，$A$ 在它上面却并非零。只凭“特征根是零”就丢掉这个一次项会得到错误矩阵。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 置 $a_m=1$，取 $g(t)=-a_0^{-1}\sum_{j=1}^m a_jt^{j-1}$。逐系数检查 $t g(t)=-a_0^{-1}(p(t)-a_0)=1-a_0^{-1}p(t)$，故 $Ag(A)=I$，而两者都是 $A$ 的多项式，交换给 $g(A)A=I$。若 $a_0=0$ 且 $p$ 不一定最小，则不能断言不可逆；例如 $A=I$ 可由 $p=t(t-1)$ 消去，该式常数为零但矩阵本身可逆，零因子只是人为多给的因子。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 新的 $e'_2=t^3/8$ 模 $t^3$ 为零，代入 $t=2$ 等于一，因此是新分块下的投影多项式。它与旧的 $e_2=t^2/4$ 之差
$$
 e'_2-e_2=\frac{t^3-2t^2}{8}=\frac{t^2(t-2)}8
$$
恰是已知旧消去式的倍数；代入 $A$ 即为零。所以二者同给 $E_2=\operatorname{diag}(0,0,1)$。需要相等的是模矩阵消去关系的作用，不是多项式在有理多项式环中逐系数相等。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 赋值后的 $x$ 为旧 $x$ 加 $1$，因此属于后置集合当且仅当 $x+1\ge5$，等价于旧 $x\ge4$。若旧 $x=3$，更新给 $4$，证明不能把这个门槛再往下放。其余坐标保持原值，且后置条件没有提到它们，所以前置集合也不对它们施加额外限制；这里的原像检查的是整个状态，只是这个断言恰好忽略了未用坐标。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 记旧状态里的两值为 $p,q$。顺序执行先使状态成为 $(q,q)$，随后右侧的 $x$ 已是新值 $q$，再次得到 $(q,q)$；故每个初态都满足后置。同步更新的右侧都在同一个旧状态读值，所得 $(q,p)$，两值相等当且仅当旧的 $p=q$。区别不是写法美观，而是后一次赋值用的初态已改变；若本意交换，不能用这两个顺序赋值冒充一次同步更新。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 初始化后为 $(0,14)$，三次更新后依次为 $(1,10),(2,6),(3,2)$，每次都满足 $4q+r=14$。前三个入口的 $r$ 分别是 $14,10,6$，都至少为 $4$；到 $(3,2)$，$2<4$，守卫为假而退出。于是这份有限状态序列给出这个输入的实际结束推导，带商 $3$、余数 $2$。它不能证明别的输入也有有限推导；那需要像下一章的下降证书那样同时覆盖所有合法入口。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 对 $x\ge1$，任何一次循环体后状态仍相同，守卫仍真。若有有限返回推导，去掉首轮会得到同一初态下更短的返回推导，重复到最短推导就矛盾；因此不存在返回。部分三元组成立，因为找不到一个“从前置返回却不在后置”的反例，虽然空后置本身无任何终态。完全正确性不成立，它要求这些输入交付终态。$x=0$ 时守卫初次就假，空次循环直接返回零。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 初始化给 $r=N$，故满足 $I'$。在守卫 $r\ge M$ 下，更新后 $r'=r-M$ 满足 $0\le r'\le r\le N$，而 $M>0$ 保持，所以它确是不变式。可是退出只额外给 $r<M$，没有把旧值与 $q$ 连接。例如 $(N,M,q,r)=(14,4,0,1)$ 同时满足 $I'$、$r<M$，却使 $qM+r=1$ 而非 $14$。此状态不必从实际初始化可达；正因为弱证书包含了未排除的状态，第三条证书义务才无法验证。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** $Z_0=\varnothing$，$Z_1=\{0\}$。若 $Z_n=\{x:x<n\}$，对 $x>0$ 一次更新得到 $x-1$，它在 $Z_n$ 当且仅当 $x-1<n$，即 $x<n+1$；再并入 $x=0$ 的直接退出集合，所以归纳得所有 $Z_n=\{x:x<n\}$。它们的并是整个 $\mathbb N$，故 $\operatorname{wp}_W(Q)=\mathbb N$。所有这些状态都有合格返回，也就在允许不退出的前置集合里；最大也只有 $\mathbb N$，所以 $\operatorname{wlp}_W(Q)$ 同为全体。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 守卫处处为真，$Q\setminus B$ 为空；空操作的两种前置函数都是恒等，所以 $\Phi_{\mathrm{par}}(Z)=Z=\Phi_{\mathrm{tot}}(Z)$。每个状态集合都是不动点，而部分正确性取最大的 $S$，完全正确性取最小的 $\varnothing$。这与执行相符：程序从任一状态都不返回，因此不论 $Q$ 是什么，部分正确没有反例，完全正确却没有一个合格入口。仅看两个公式长得相同，不能跳过“取哪种不动点”的问题。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** 内层循环守卫恒真且空操作保持原态，故没有任何有限返回。于是“若返回到 $t$ 则 $r(t)<r(s)$”的前件永不成立，随便给一个自然数秩都不会遇到反例。可是外层在真守卫处的有限推导必须先含一次内层返回推导，前件不可能提供这份推导，所以外层同样不能返回。定理 34.2 要的是循环体**会**返回且新秩更小，把这两个部分拆开可见缺的一半是存在性，而不只是更精细的下降幅度。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** $x=0$ 时直接退出；每个正自然数在真守卫时只会变得更大，所以有限次更新后仍守卫为真，不能退出。故 $\operatorname{wp}_W(\{0\})=\{0\}$，而 $\operatorname{wlp}_W(\{0\})=\mathbb N$，因为其余状态都无坏返回。两个算子都为 $\Phi(Z)=\{0\}\cup\{x>0:x+1\in Z\}$（循环体本身总定义）。从空集先到 $\{0\}$，随后不变；从全体出发仍是全体，正好是各自的最小和最大不动点。不同来自循环的返还要求，不是赋值的定义域不同。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 初始秩 $r=17$，只用每步至少减一可给 $17$ 步上界；实际余数依次是 $17,12,7,2$，三步就退出。一般 $M>0$ 时，做完 $k$ 次更新的状态满足 $q=k,r=N-kM$，这是初始化和每步精确减去 $M$ 的归纳。循环体恰在旧余数至少为 $M$ 时执行，故停止于唯一的 $k$ 使 $0\le N-kM<M$，也即 $k=\lfloor N/M\rfloor$。用下降证书已保证某个终点会到来，精确等式才把这个终点的步数确定下来。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 删去顶点三的行与列后，两个保留顶点的带权度分别为 $a+c$ 与 $a+b$，它们之间只有权为 $a$ 的边，因此 $L_r=\begin{pmatrix}a+c&-a\\-a&a+b\end{pmatrix}$。行列式为 $(a+c)(a+b)-a^2=ab+ac+bc$。选择两条边共三种，都连成三点树：前一项选 $12,23$，第二项选 $12,13$，第三项选 $23,13$。减掉的平方项不能被当成一棵特别的树，它只来自对角乘积和非对角乘积之间的抵消。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 权重为零的边不对 $L$ 作贡献。删根后只有边 $12$ 的贡献，$L_r=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$，行列式为零。虽然边 $12,23$ 一起构成无权树，但该树的权重是一乘零。正权支撑图中，顶点 $3$ 孤立而另外两点相连；删掉孤立根这一坐标后，另一个分支的常值方向仍在核中，所以矩阵必奇异。无权连通不能取代正权支撑连通。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** 单条边贡献 $w_e B_{\cdot,e}B_{\cdot,e}^\mathsf T$。反向只把这一关联列乘以 $-1$，外积带来的两个负号抵消，故 $L$ 不变。在 Cauchy–Binet 中，如果选列集合 $S$ 不含 $e$，任何因子都不改；若含 $e$，一个关联子式的该列换号，另一个转置子式的对应行也换号。于是平方项不变。这解释了为何任意记账方向可用于证明相关性，树权重却不带任何人工的方向符号。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** 删一行一列后，$L_r=nI_{n-1}-J_{n-1}$，其中 $J$ 是全一矩阵。常值方向上，$J_{n-1}$ 把常向量乘 $n-1$，所以 $L_r$ 的对应特征值为 $1$；零和子空间上 $J_{n-1}$ 为零，所以剩下的 $n-2$ 个特征值均为 $n$。于是 $\det L_r=1\cdot n^{n-2}$，矩阵树公式得同一数量。$n=2$ 时零和子空间为零维，乘积只留特征值一，正好是唯一一棵生成树。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 若 $Lx=0$，能量恒等式迫使每条正权边的两端取值相同，故每个正权分支各有一个常值。反过来，任何分支常值列在每条正权边差为零，经 $BWB^\mathsf T$ 得零，故 $\dim\ker L=k$。对 $L_r$ 的核，把候选列在根坐标填回零，再应用同一条能量恒等式。这样仍然必须分支常值，但含 $r$ 的分支常值已经固定为零，其他 $k-1$ 个可独立选择。反过来这些列确由 $L$ 的核限制而来，所以 $\dim\ker L_r=k-1$。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 把两边均按 $u$ 到 $v$ 的路径方向定向。流量守恒迫使两条边的单位流值同为 $1$，没有可以变更的路线，故能量、也即电阻为 $1/a+1/b$。只有一棵生成树，权为 $ab$；分离两端的两分森林可只取前一条边或只取后一条边，权总和 $a+b$。故比值 $(a+b)/(ab)$ 相同。$1/(a+b)$ 会把两条边当成各自连接同一对端点的平行渠道，这里两边串联，不能替代彼此承担单位流。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 令 $v$ 的势为零，两条边都从 $u$ 指向 $v$，若 $u$ 的势为 $R$，边流依次为 $aR,bR$，守恒给 $(a+b)R=1$。故最优流分别是 $a/(a+b)$ 与 $b/(a+b)$，且 $R=1/(a+b)$。生成树从这两条平行边中任选其一，总权为 $a+b$；两分森林不取任何边，两个孤点分开，空乘积为一。比值仍为 $1/(a+b)$，也说明单位流按导通权而非按边数平分。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 令 $\phi_v=0$，保留 $u,w$ 两行，方程为 $2\phi_u-\phi_w=1$、$2\phi_w-\phi_u=0$。后一式给 $\phi_u=2\phi_w$，代入得 $\phi_u=2/3,\phi_w=1/3$，所以 $R_{uv}=2/3$。三条边任选两条得到三棵树，权总和三。恰两分支的生成森林只有一条边；允许 $uw$ 或 $wv$，但 $uv$ 会把两端放进同一分支，必须排除。因此其总权为二，比值核对一致。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 权重变化不改顶点、边的关联矩阵，所以可行集仍是相同的 $Bj=b$。对每个固定的可行 $j$，增大分母 $w_e$ 使每项能量不增加，因而新可行最小值不大于旧最小值。若在旧最优流的某个非零分量所在边把权重严格增大，则同一旧流被拿到新系统计算时，该平方项严格减小且其他项不增。新最优值至多为这个新能量，已严格小于旧最小能量，因此电阻严格下降。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 各边都加同一个 $\lambda$ 时，这个增量在每个顶点一进一出相抵，故净流出仍原样为 $b$。交叉项恰为 $\phi^\mathsf TBh=0$，因为增量 $h$ 无散；三条边的单位权使增量能量为 $3\lambda^2$。所以新能量为 $2/3+3\lambda^2$。任意非零 $\lambda$ 都给出一份和最优流一样通过所有守恒检查、但能量严格偏高的流；必须再查势与边流的相容性才足以断言最优。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** 设第一块标签 $c$，第二块 $d'$，给 $\lambda(c)=0,\lambda(d')=1$。第一块从根出发走 $r\to a\to b$，故 $p_{\rm out}(a)=r,p_{\rm out}(b)=a$，深度按 $r,a,b$ 为 $0,1,2$。回根走 $a\to b\to r$，故 $p_{\rm in}(a)=b,p_{\rm in}(b)=r$，深度按同样 $r,a,b$ 顺序为 $0,2,1$。第二块根就是 $d$，两深度都为零且不需父边。唯一跨块边 $b\to d$ 的位次由零升一，全部检查成立。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 用仅有边 $r\to a$ 的两点图，把两点报成一块，根为 $r$。从根方向的证书完全合法：令 $p_{\rm out}(a)=r$、$d_{\rm out}(r)=0$、$d_{\rm out}(a)=1$。但 $a$ 没有任何出去的边，从 $a$ 不能返回 $r$，两点是不同分量。此时如果正确检查另一份证书，无论给 $a$ 选哪个父点，都不可能提供一条 $a$ 指向它的原边。因此不是从根那份深度写得不够详细，而是从根可达与可返回的逻辑要求不同。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** 每个单点块都可以以自身作根，两种深度取零，没有任何非根父边要查，因而所有块内检查均通过。不过两条原边分别从块 $c$ 到 $d$、从 $d$ 到 $c$，所以证书必须同时满足 $\lambda(c)<\lambda(d)$ 与 $\lambda(d)<\lambda(c)$，不可能。正因为块内检查只说明每个被报的块内部互相可达，它允许把较大的真实分量拆成单点；跨块位次精确排除这种错误。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** 取两个孤立点 $a,b$。它们各自是单点分量，可共同取位次零，因为没有跨边需要检查。再添一条 $a\to b$ 的边；现在能从 $a$ 到 $b$，但不能从 $b$ 返回 $a$，因此仍是两个分量。证书应改为例如 $\lambda(\pi(a))=0,\lambda(\pi(b))=1$，原来的同位次会被新添边拒绝。由此可见位次并不是必须逐分量赋唯一整数；只有箭头所比较的两块才需要严格大小。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** 空图取 $C=\varnothing$，标签、根、深度与位次全部都是空表，无点无边可查。若有若干孤立点，取每点一标签、该点作根、两深度皆零，所有位次也可取零，非根父指针为空。给某点添自环后，扫描原边的检查多处理这一条，但两端标签相同，故位次蕴涵的前件为假。零步原本已允许该点到本身，自环也没有引入到其他点的路，所以分量、根和位次证书均不必改。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** 把 $\{a,b\}$、$\{c,d\}$、$\{e\}$ 分别记为 $P,Q,R$。凝聚图唯一跨边为 $P\to Q$，故 $B(P)=\{P,Q\}, B(Q)=\{Q\}, B(R)=\{R\}$。从 $a$ 到 $d$ 的正证书为 $a,b,c,d$，每相邻对都按正确方向属于原边。对从 $d$ 到 $a$ 的否定，取 $S=\{c,d\}$；它含 $d$ 而不含 $a$，两点的出边都只到彼此。虽然有 $b\to c$ 进入这个割，它并没有从割内漏出，所以不妨碍否定证书成立。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 若每一行都报 $\{s,u,t\}$，右侧一定包含在对应左行中，却会报告从 $t$ 可达 $s$，这是错误的。反过来，每一行只报自己的单点：$B(s)=\{s\}$、$B(u)=\{u\}$、$B(t)=\{t\}$。左行都包含于各自右式，但从 $s$ 到 $u$ 的原凝聚边已经说明该处有假阴性。前一检查只逼真值不能被遗漏，后一只禁不沿递推来的元素；若想同时没有漏报和多报，实际核验需要比较两行的全体内容。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 若分量中有一点 $x\in S$，那么同分量任一点 $y$ 都能由 $x$ 沿原边到达；反复使用前向封闭得 $y\in S$，所以 $S$ 只能整块地包含各分量。其标签集 $D=\pi(S)$ 若含 $c$ 且有凝聚边 $c\to d$，选对应的原边 $x\to y$。起点因在块 $c$ 而属于 $S$，所以 $y\in S$，目标标签 $d$ 在 $D$。反向若 $D$ 在凝聚图上前向封闭，取 $\pi^{-1}(D)$；块内边不换标签，跨块边由 $D$ 的封闭保在逆像中，故得到原图的封闭集。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 每一条凝聚边的目标位次都严格大于起点。非零步游走至少应用一次严格不等式，后续仍严格上升，所以不能终止在与起点同位次的标签。于是降位次核对递推时，一行只读取已经核过的严格较大位次各行；位次相同的几行互不依赖，可以任意先后核对，甚至一起并行核对。这个结论也表明验证器不必为了获得递推顺序再强迫 $\lambda$ 对所有标签为单射。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 设游走中 $v_i=v_j$ 且 $i<j$。删去从 $v_{i+1}$ 到 $v_j$ 的段，保留 $v_i$。若 $j<k$，原边 $v_j\to v_{j+1}$ 同时就是合法新相接边 $v_i\to v_{j+1}$；若 $j=k$，新的终点是 $v_i=v_k$，不改变终点值。起点一直属于保留的前缀。每次至少删一点，故有限次后所有顶点各出现至多一次。长度等于剩余点数减一，而点数至多 $|V|$，所得证书至多 $|V|-1$ 边（有实际起终点的查询非空图）。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 目标和可达点为 $R=\{a,u,v\}$，$U=\{u,v\}$；补集仅有 $f$，它的正边没有离开该集合。两条路径可分别取 $u\to a$、$v\to a$，最大长度为 $1$，最小概率为 $1/4$。边界值是 $h(a)=1,h(f)=0$。两个内部方程为 $h(u)=h(v)/2+1/4$ 与 $h(v)=h(u)/3+1/3$。求解给 $h(u)=h(v)=1/2$；代入第一行右侧为 $1/4+1/4=1/2$，第二行右侧为 $1/6+1/3=1/2$。路径、补集及有理等式三部分已各自验收，唯一性保证这份解确实是命中概率。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** 令四个点的值全部为 $1$。它满足 $a$ 上的固定值，而每个状态的下一步加权平均都为 $1$，故满足遗漏边界后的所有方程。但从 $f$ 出发始终只会留在 $f$，实际 $h(f)=0$；其余内部两点实际概率都是 $1/2$。两组向量不同，且方程是线性的，所以它们的任意凸组合仍为解，真正的概率在这个代数解集中也不是孤立的。遗漏的约束正是由不可达证书推出的零边界，而不是一个未知的求解器选项。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 两行残差按 $b+Q\widehat h-\widehat h$ 计算：第一行是 $1/4+(1/2)(7/16)-9/16=-3/32$，第二行是 $1/3+(1/3)(9/16)-7/16=1/12$。最大绝对值为 $3/32$。给出的路径参数是 $L=1,\alpha=1/4$，故误差证书为 $4(3/32)=3/8$。实际概率为 $(1/2,1/2)$，两个分量的偏差分别为 $1/16,-1/16$，最大绝对偏差是 $1/16$。证书包住真实误差，但并不紧；路径数据和候选残差各有保守余量。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 唯一内部状态满足 $h(u)=p+(1-p)h(u)$，所以 $h(u)=1$。可取路径 $u\to a$、$L=1,\alpha=p$，而候选为零时残差就是 $p$。命题的上界为 $(1/p)p=1$，等于真正误差 $|1-0|$。这包括 $p=1$ 的完全吸收情形；对于很小的正 $p$，残差自身很小却仍对应误差一，故不能省掉反映留存时间的比例因子。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 从每个 $x\in U$ 开始反复沿其选定的下降正边走。秩为非负整数且每步至少下降一，故在不超过 $d(x)$ 步后到达零秩，只能属于 $A$。此前经过的点仍在 $R$ 且非目标，正是 $U$。若 $U$ 非空，令 $L=\max_{x\in U}d(x)$，令 $p>0$ 为所有选定下降边的最小概率。每条路径长度 $\ell_x\le L$，概率乘积至少 $p^{\ell_x}\ge p^L$，因为 $0<p\le1$。故可取统一 $\alpha=p^L$，本章矩阵幂界随即成立。不可达补集的封闭条件仍应另核对；秩下降只证明里面的点确能到达。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** 已验收 $h(u)=h(v)=1/2$，且目标与不可达补集的分子为零。因此 $g(u)=1/2+g(v)/2$，$g(v)=1/2+g(u)/3$。将第二式代入第一式，得 $(5/6)g(u)=3/4$，故 $g(u)=9/10$，再得 $g(v)=4/5$。条件均值分别为 $(9/10)/(1/2)=9/5$、$(4/5)/(1/2)=8/5$。两个点的命中概率都不到一，所以普通命中时间以正概率取无穷，普通均值均为无穷；不能通过把失败分支乘零来得到普通均值。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** 由于 $h(u)=1/2,h(a)=1$，有 $P^h_{uu}=(1/2)(1/2)/(1/2)=1/2$，$P^h_{ua}=(1/4)\cdot1/(1/2)=1/2$；从目标点按停时约定吸收。条件链的普通命中均值满足 $t(u)=1+t(u)/2$，即 $t(u)=2$。原点 $f$ 的 $h(f)=0$，从它出发的成功事件概率是零，公式中的行分母也为零；不能任意给这一行赋值后声称得到从 $f$ 出发的条件分布。真正的条件链只在 $R=\{u,a\}$ 上定义。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 在 $u,v$ 的奖励分子方程中，第一步贡献分别为 $2(1/2)=1$ 与 $-1(1/2)=-1/2$。故记 $g_u,g_v$ 为两分子，有 $g_u=1+g_v/2,\ g_v=-1/2+g_u/3$，代入得 $(5/6)g_u=3/4$，所以 $g_u=9/10$，$g_v=-1/5$。条件期望分别为 $9/5,-2/5$。负的第二个结果允许出现，因为奖励可以取负而非失败概率。由于题设只计目标命中前的奖励，所以进入 $a$ 的那一刻及之后都不计它的奖励；修改 $r(a)$ 不改变方程右端和答案。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** 首次命中在进入 $a$ 那一步便已结束，后续转移与该停止时刻的定义无关。故从 $a$ 出发，哪怕实际链下一步会返回 $u$，仍然有 $T_A=0$。从 $u$ 出发有 $h(u)=2/3+h(u)/3$，故 $h(u)=1$；普通平均命中时间满足 $t(u)=1+t(u)/3$，所以 $t(u)=3/2$。从 $a$ 出发的均值为零。条件链在 $a$ 改为吸收是一种停止后的便利约定，而不是对原矩阵所有行作无条件改变。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** $h(u)=1/2,\ Q=(1/2)$，故分子候选的残差为 $1/2+(1/2)(7/8)-7/8=1/16$。路径界给条件误差至多 $L\|e_r\|_\infty/(\alpha h(u))=8/16=1/2$。但实际方程左端为 $(1-1/2)g(u)$，于是直接用 $\|Q\|_\infty=1/2$ 可取逆范数为 $2$，条件误差界改善为 $2(1/16)/(1/2)=1/4$。精确分子为一，候选条件均值为 $(7/8)/(1/2)=7/4$，真实条件均值为二，实际误差恰为 $1/4$；改善后的证书达到实际界。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** $U^{-1}=U$（平方为单位矩阵），$V^{-1}=\begin{pmatrix}1&2\\0&1\end{pmatrix}$，两个逆均为整数。直接乘得
$$
UA=\begin{pmatrix}2&4\\0&4\end{pmatrix},\qquad
UAV=\begin{pmatrix}2&0\\0&4\end{pmatrix}.
$$
对角正且 $2\mid4$。$c=Ub=(6,8)^{\mathsf T}$，故新未知量为 $(3,2)^{\mathsf T}$；乘 $V$ 得 $x=(-1,2)^{\mathsf T}$。原第一行 $-2+8=6$，原第二行 $-6+16=10$，确为指定右端。对角全非零且每个新坐标唯一，所以这是唯一整数解。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 新右端 $c=U(2,3)^{\mathsf T}=(2,3)^{\mathsf T}$，第二坐标不被四整除。因此取 $U$ 的第二行 $u=(3,-1)$ 与 $h=4$。独立检查得 $uA=(6-6,12-8)=(0,4)$，逐坐标模四为零；$ub=6-3=3$，模四不为零。即使不查看上题 Smith 证书，只核验这两个乘积也已经足以否定任意整数解。它不是有理无解见证；例如有理消元仍能产生一个分数解。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 取 $U=\begin{pmatrix}1&0\\-2&1\end{pmatrix}$，逆为 $\begin{pmatrix}1&0\\2&1\end{pmatrix}$。$UA=(2,0)^{\mathsf T}$ 而 $Ub=(0,1)^{\mathsf T}$，第二行要求 $0=1$，已在有理数域中不可能。对应整数行 $u=(-2,1)$ 给 $uA=-4+4=0$ 与 $ub=1$。取 $h=2$ 后仍为模障碍，因 $0\equiv0$、$1\not\equiv0\pmod2$。与整除链某个正值造成的失败不同，这里失败来自一个零行的右端并非零。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 取 $U=I_2$、$V=\begin{pmatrix}1&0&-2\\0&1&0\\0&0&1\end{pmatrix}$（逆矩阵把 $-2$ 改成 $2$ 即可）。则 $AV=\begin{pmatrix}2&0&0\\0&6&0\end{pmatrix}$，且 $2\mid6$。对角方程给 $y_1=5,y_2=2$，第三坐标可为任意整数 $t$。故原全部解为 $(5-2t,2,t)^{\mathsf T}$；代回第一行得到 $2(5-2t)+4t=10$，第二行是 $12$。齐次整数解群恰由 $V$ 的末列 $(-2,0,1)^{\mathsf T}$ 整数生成且该表示唯一，因此这一个列向量就是整数基。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 若素数为二，原方程化成 $0=0$，任一模二类都可；若素数 $p$ 为奇数，四与 $p$ 互素，存在模 $p$ 的逆，所以总有一解 $x\equiv4^{-1}\cdot2$。但在整数中四不整除二。取行向量 $u=(1)$ 与模数四，有 $uA=4\equiv0$、$ub=2\not\equiv0$。这正是一个非素数模障碍。模任意素数有解仍不足以推出整数有解，因为素数模可能无法区分不同的整除指数。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1** $\gcd(6,15)=3$，且三整除九，所以等价于 $2y\equiv3\pmod5$。二的模五逆为三，故 $y\equiv9\equiv4\pmod5$，所有模十五的类正是 $4,9,14$。代回可见 $24,54,84$ 均模十五等于九。若右端十，三不整除十，不存在模十五解；更短的见证是将原式降到模三，左边恒为零，而右边十模三为一，直接矛盾。这份障碍有效正因为三整除原模十五。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2** 由已核验的 Smith 形式，新右端为 $(6,8)^{\mathsf T}$，对角元为二、四。第一坐标需 $2y_1\equiv6\pmod{12}$，即 $y_1\equiv3\pmod6$，可取 $3,9$；第二坐标需 $4y_2\equiv8\pmod{12}$，即 $y_2\equiv2\pmod3$，可取 $2,5,8,11$。每个有序对恰产生一个原解 $x=(y_1-2y_2,y_2)^{\mathsf T}$ 模十二，且幺模列变换不识别不同对。共有 $2\cdot4=8$ 解。例如选 $(3,2)$ 得原解模十二为 $(11,2)$，乘原矩阵得 $(30,82)^{\mathsf T}\equiv(6,10)^{\mathsf T}$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3** 模三时二、四均与三互素，所以只要右端指定，每个新坐标各有唯一解，总解数一。模四时 $\gcd(2,4)=2$ 及 $\gcd(4,4)=4$，且新右端六、八分别被这两个公因数整除，故可行且有 $2\cdot4=8$ 解。因三与四互素，逐坐标的中国剩余定理使模十二解和两个因子上的有序解对一一对应，故解数为 $1\cdot8=8$，与直接使用模十二计算完全一致。这里不是把模数三、四的解数简单相加，两个因子选择必须同时满足。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** 原矩阵 $A=\begin{pmatrix}1&1\\1&-1\end{pmatrix}$，辅助矩阵 $M=\operatorname{diag}(2,4)$，扩展整数矩阵为 $\begin{pmatrix}1&1&2&0\\1&-1&0&4\end{pmatrix}$、右端 $(1,2)^{\mathsf T}$。取 $u=(1,1),h=2$，有 $uA=(2,0)$、$uM=(2,4)$，全部分量均为偶数，但 $ub=3$ 是奇数。故扩展整数系统无解，原两条不同模数的方程也无解。直观上第二条降到模二得 $x-y$ 偶，而模二中减号与加号相同，与第一条要求奇数冲突。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 最小公倍数为四，第一行乘二、第二行不变，得到
$$
A'=\begin{pmatrix}2&2\\1&-1\end{pmatrix},\qquad b'=(2,1)^{\mathsf T}.
$$
第二行要求 $x\equiv y+1\pmod4$，代入第一行为 $2(x+y)\equiv4y+2\equiv2$，自动满足。$y$ 可任取四个剩余类，分别确定唯一 $x$，所以恰有四解。另取 $U=\begin{pmatrix}0&1\\1&-2\end{pmatrix}$ 与 $V=\begin{pmatrix}1&1\\0&1\end{pmatrix}$，两行列式分别为负一、一，且 $UA'V=\operatorname{diag}(1,4)$，$Ub'=(1,0)^{\mathsf T}$。定理的两个公因数为一、四，右端均满足整除条件，无额外自由坐标，计数同样为 $1\cdot4=4$。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1** 坐标变换 $C=\begin{pmatrix}1&1\\1&-1\end{pmatrix}$，有理逆为 $C/2$，因为 $C^2=2I$。直接乘得
$$
C^{\mathsf T}AC=\begin{pmatrix}4&0\\0&-4\end{pmatrix}.
$$
因此正、负、零惯性三元组为 $(1,1,0)$，原二次型的最大严格正、负子空间各有一维，核平凡。两条原坐标基向量的二次型原来都为零，但它们的和与差分别产生正和负方向，这说明零对角元并不等同于核或零惯性数。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2** 首主元 $p=2$，其余块 $H=0$，交叉项 $r=1$，Schur 补为 $S=0-1/2=-1/2$。于是
$$
E=\begin{pmatrix}1&-1/2\\0&1\end{pmatrix},
\quad E^{-1}=\begin{pmatrix}1&1/2\\0&1\end{pmatrix},
\quad E^{\mathsf T}AE=\operatorname{diag}(2,-1/2).
$$
两矩阵确实互逆；也可直接配为 $q_A(x,y)=2(x+y/2)^2-y^2/2$，在新坐标下正负项已分离。故惯性为 $(1,1,0)$，正、负方向各一维。Schur 补虽为负，但它恰是新对角元，并不妨碍任意符号的合同惯性证书。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3** 所给列组成
$$
C=\begin{pmatrix}1&-1&0\\0&1&0\\0&0&1\end{pmatrix},
\qquad C^{-1}=\begin{pmatrix}1&1&0\\0&1&0\\0&0&1\end{pmatrix}.
$$
用原二次型 $q_A(x,y,z)=(x+y)^2-2z^2$ 代入 $C(s,t,u)^{\mathsf T}=(s-t,t,u)^{\mathsf T}$，得到 $s^2-2u^2$，故合同证书是 $\operatorname{diag}(1,0,-2)$。正子空间基为 $e_1$，负子空间基为 $e_3$，核基为 $e_2-e_1$；逐列乘原矩阵也可确认最后指出的核向量确被送为零。三个惯性数都等于一，从而这些子空间具有各自的最大所需维数。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4** 虽然 $C^{\mathsf T}I_2C=D$，但 $C$ 的第二列为零，所以没有逆矩阵，不能通过证书的逆关系核验。该变换把一个坐标方向彻底抹去，无法把新对角型上的核与原矩阵的核建立双射。因 $q_{I_2}(x,y)=x^2+y^2$ 在每个非零向量上严格为正，原惯性为 $(2,0,0)$；候选人从奇异变换得到的 $(1,0,1)$ 并非原二次型的惯性。合同等式必须和坐标可逆性同时成立，单独检查乘积等式不足以验收。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5** 投影到前两个正对角坐标，把任意三维子空间线性映入二维空间，因维数关系必有非零核元素 $v=(0,0,v_3,v_4)$。它的二次型值为 $-v_3^2\le0$，故任意三维子空间都不是严格正子空间。另一方面取 $u=(1,0,\sqrt2,0)$，则 $q_D(u)=2-2=0$，但 $Du=(2,0,-\sqrt2,0)\ne0$。真正的核只由第四坐标张成。这里有无穷多个零值向量来自正负项抵消，但这不增加真正的核维数或零惯性数。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1** 在阈值一，移位对角为 $(0,2,2,4)$，故按正、负、零顺序惯性为 $(3,0,1)$。在阈值三，移位对角为 $(-2,0,0,2)$，惯性为 $(1,1,2)$；在阈值五，移位对角为 $(-4,-2,-2,0)$，惯性为 $(0,3,1)$。于是 $(1,3]$ 的计数为 $(\iota_-(3)+\iota_0(3))-(\iota_-(1)+\iota_0(1))=3-1=2$；$[3,5)$ 的计数为 $\iota_-(5)-\iota_-(3)=3-1=2$；$(3,5)$ 的计数再扣掉左端重数二而为零。两份半开区间虽然端点不同，在本例都只包含两个值为三的重复特征值。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2** 权矩阵 $B$ 是正对角矩阵，其正惯性数为二，符合定理假设。阈值 $5/2$ 下移位为
$$
A-\tfrac52B=\operatorname{diag}(-1/2,3/2).
$$
它本身就是对角证书（坐标变换取单位矩阵），正、负、零惯性为 $(1,1,0)$。故恰有一个广义特征值严格小于 $5/2$，另一个严格大于它，均不等于阈值。原方程分别满足 $2v_1=\lambda v_1$ 与 $9v_2=3\lambda v_2$，非零向量给谱值二和三，这与移位证书的两侧判断一致。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3** 最大绝对行和 $M=3$，$B-\beta I=0$ 可取 $\beta=1$，因而所有谱值在 $[-3,3]$、外区间可取 $[-4,4]$。而原二次型可配平为 $2(x+y/2)^2+3y^2/2$，确为正定，故给定的 $[0,4]$ 也包含全谱。第一次中点二给 $A-2I=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，合同到 $\operatorname{diag}(2,-2)$，惯性 $(1,1,0)$。故第一特征值在 $[0,2]$、第二个在 $[2,4]$。前一区间中点一的移位二次型是 $(x+y)^2$，惯性 $(1,0,1)$，从而第一个特征值恰为一。后一区间中点三的移位二次型是 $-(x-y)^2$，惯性 $(0,1,1)$，从而第二个值恰为三。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4** 在阈值二时 $A-2I=\operatorname{diag}(0,0,2)$，取单位坐标变换即可证惯性 $(1,0,2)$；零核的有理基就是 $e_1,e_2$，逐列乘移位矩阵均为零。由于负惯性为零，谱没有值小于二；零惯性为二，故前两个编号都恰等于二，不必以极小区间分辨两个相同的根。阈值四的移位为 $\operatorname{diag}(-2,-2,0)$，$\iota_-(4)=2,\iota_0(4)=1$，所以闭区间 $[2,4]$ 中按重数计数为 $2+1-\iota_-(2)=3$，两个端点都必须包含。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5** 此时
$$
A-tB=\begin{pmatrix}-t&1\\1&t\end{pmatrix},
\qquad\det(A-tB)=-t^2-1 .
$$
对任意实数 $t$，行列式严格为负，矩阵对称且两实特征值之积为负，所以其惯性恒为 $(1,1,0)$。原广义特征方程 $\det(A-\lambda B)=0$ 在复数域只给 $\lambda=\pm i$，没有实根可按大小排序。若错误运用定理 44.1，会在每个实阈值处声称有一个广义特征值比它小且一个比它大，而实际不存在实广义根。权矩阵 $B$ 有一负方向，无法产生证明中那种对称正定实平方根；正定性不是可以随意删去的条件。

</div>

## 第四十五章

[返回第四十五章习题](45_natural_deduction_certificate_checker.md#习题)

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1** 从空语境进入两层 $\mathsf{lam}$，语境先成为 $[P]$，再成为 $[Q,P]$。最内层 $\mathsf{var}(1)$ 返回 $P$，内层 $\mathsf{lam}$ 返回 $Q\to P$，外层返回 $P\to(Q\to P)$，所以原树通过检查。若改为 $0$，引用返回 $Q$，整树返回 $P\to(Q\to Q)$。由于 $P,Q$ 两个原子不同，返回公式与外部目标的最后一项不同，检查不通过。若改为 $2$，只有两个元素的表中没有这项，子调用返回 $\mathsf{err}$，失败传到两层 $\mathsf{lam}$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2** 记 $H=P\land(P\to Q)$，取候选树

$$
\mathsf{lam}\bigl(H,\mathsf{inl}(R,\mathsf{app}(\mathsf{snd}(\mathsf{var}(0)),
      \mathsf{fst}(\mathsf{var}(0))))\bigr).
$$

两处 $\mathsf{var}(0)$ 在语境 $[H]$ 中都取到 $H$。右投影 $\mathsf{snd}$ 返回 $P\to Q$，左投影 $\mathsf{fst}$ 返回 $P$。应用节点对齐前件，返回 $Q$。析取引入返回 $Q\lor R$，外层返回 $H\to(Q\lor R)$。若用 $\mathsf{inr}(R,\cdots)$，$R$ 成为析取左项，子树给出的 $Q$ 成为右项，整树返回 $H\to(R\lor Q)$。因 $Q\ne R$，与原目标的比较失败。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3** 可取

$$
\mathsf{case}\bigl(\mathsf{var}(0),
 \mathsf{app}(\mathsf{var}(2),\mathsf{var}(0)),
 \mathsf{app}(\mathsf{var}(3),\mathsf{var}(0))\bigr).
$$

根的第一棵子树在 $\Gamma$ 中返回 $P\lor Q$。左支语境 $[P,P\lor Q,P\to R,Q\to R]$ 中，位置 $2$ 取到 $P\to R$，位置 $0$ 取到 $P$，所以返回 $R$。右支语境 $[Q,P\lor Q,P\to R,Q\to R]$ 中，位置 $3$ 取到 $Q\to R$，位置 $0$ 取到 $Q$，也返回 $R$。若原样复制左支到右支，复制后的蕴含为 $P\to R$，实参来自右支位置 $0$，是 $Q$。应用节点比较前件 $P$ 和输入 $Q$ 时失败，根节点也失败。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4** 取 $\mathsf{case}(\mathsf{var}(0),\mathsf{var}(0),\mathsf{var}(0))$。根先在 $[P\lor Q]$ 取到析取，左支在 $[P,P\lor Q]$ 取到 $P$，右支在 $[Q,P\lor Q]$ 取到 $Q$。两支各自都能推断出公式，所以修改后的检查器返回 $P$，从而接受目标 $P$。取 $W=\{x\}$ 且 $V(P)=\varnothing,\ V(Q)=\{x\}$，其他原子可取空迫真集。在该模型中 $x\Vdash P\lor Q$ 且 $x\nVdash P$。故修改确实破坏了保真性。在 $x$ 处应用析取消去时只有右支可用，而右支返回的公式是 $Q$。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5** 可取

$$
\mathsf{lam}\bigl(P\to\bot,\mathsf{lam}(P,\mathsf{abort}(Q,
  \mathsf{app}(\mathsf{var}(1),\mathsf{var}(0))))\bigr).
$$

在语境 $[P,P\to\bot]$ 中，两次引用分别取 $P\to\bot$ 和 $P$，因此 $\mathsf{app}$ 返回 $\bot$。这正是 $\mathsf{abort}$ 所需的返回值。矛盾消去返回 $Q$，内、外两次蕴含引入依次返回 $P\to Q$ 和 $(P\to\bot)\to(P\to Q)$。

改动外层注释后，引用发生在 $[P,P\to Q]$ 中，故应用节点返回原子 $Q$。$\mathsf{abort}$ 检查它是否为 $\bot$ 时失败。对任意 $y\ge x$，一旦 $y\Vdash P\to Q$，同一个迫真判断就满足外层蕴含的后件，所以修改后的目标仍在每个状态 $x$ 迫真。证书 $\mathsf{lam}(P\to Q,\mathsf{var}(0))$ 在单元素语境 $[P\to Q]$ 中引用假设，通过这一目标的检查。

</div>
