# 第一章　运算签名、子代数与同态

从非负整数 $\mathbb N_0=\{0,1,2,\ldots\}$ 中删掉 $0$，剩下的正整数照样能相加：任取两个正整数，它们的和仍是正整数。如果只做加法，这次删减没有造成麻烦。可是，若还允许不选任何输入、直接取出指定的数 $0$，删减后的集合就做不了这一步。这个区别也会出现在映射上：一个映射即使能把每一次加法正确地转成目标集合里的运算，也未必会把指定的元素送到指定的元素。因此，在问一个子集或一个映射保留了什么之前，要先列清楚哪些操作算在内。清单定下来以后，还有一个问题：如果把这些操作套用好几层，逐个保留基本操作，是否就能保留整道算式的结果？

## 1.1　先列运算，再给解释

写下一个符号 $m$，并说明它需要两个输入，还没有规定这两个输入该怎么处理。它可以在整数上表示加法，也可以在集合上表示取交集。输入的个数是签名的一部分；怎样从输入算出结果，是代数的一部分。

**定义 1.1（运算签名与代数）** 单排序有限元运算签名 $\Sigma$ 是一组运算符号，每个符号 $f$ 都配有一个元数 $n(f)\in\mathbb N_0$。有限元指每个符号的元数有限，不要求符号的总数有限。记号 $f:n$ 表示 $n(f)=n$。

一个 $\Sigma$-代数 $\mathbf A$ 由非空载体 $A$ 和每个符号 $f$ 的解释 $f^{\mathbf A}:A^{n(f)}\to A$ 组成。单排序指所有输入与输出都使用同一个载体。

约定 $A^0=\{()\}$，其中 $()$ 是唯一的空元组。因此，零元运算是一个从 $\{()\}$ 到 $A$ 的函数，完全由它的值 $f^{\mathbf A}()$ 决定。$f$ 称为常元符号，$f^{\mathbf A}()$ 是它在 $\mathbf A$ 中指定的常元。“零元”说的是输入个数，并不是说输出必须是数字 $0$。

**例 1.2（半群和带单位元半群）** 取签名 $\Sigma_{\mathrm s}=\{m:2\}$，把 $m^{\mathbf A}(a,b)$ 写成 $a\cdot b$。如果对所有 $a,b,c\in A$ 都有
$$
(a\cdot b)\cdot c=a\cdot(b\cdot c),
$$
那么 $\mathbf A$ 是一个半群。加法满足结合律，所以 $(\mathbb N_0,+)$ 是这个签名下的半群。尽管加法有单位元，签名 $\Sigma_{\mathrm s}$ 并没有为它安排符号。

改用签名 $\Sigma_{\mathrm u}=\{m:2,e:0\}$，令 $u=e^{\mathbf A}()$。除了结合律，还要求对所有 $a\in A$ 有 $u\cdot a=a=a\cdot u$，才得到带单位元半群。在 $\mathbb N_0$ 上解释 $m$ 为加法、$e$ 为 $0$，就得到 $(\mathbb N_0,+,0)$。若改把 $e$ 解释为 $1$，仍然得到一个 $\Sigma_{\mathrm u}$-代数，却不是带单位元半群，因为 $1+0=1\ne 0$。签名能指定一个常元，但不能单凭名字保证它是单位元。

## 1.2　项怎样得到值

表达式 $m(m(x,y),e)$ 先把 $x,y$ 作为两个输入，再把算出的结果与常元作为外层运算的两个输入。只看表达式就能认出这个次序；要知道最后的值，还得给出代数与变量的取值。

**定义 1.3（项与项的求值）** 固定一列与运算符号不同的变量符号 $x,y,z,x_1,x_2,\ldots$。一个 $\Sigma$-项是按以下规则经过有限次构造得到的表达式：

- 每个变量都是项。
- 每个零元符号 $f$ 本身就是项。
- 若 $n(f)=n>0$，且 $t_1,\ldots,t_n$ 都是项，则 $f(t_1,\ldots,t_n)$ 是项。

设 $\mathbf A$ 是 $\Sigma$-代数，$V$ 是包含项 $t$ 中全部变量的有限变量集。赋值是一个映射 $v:V\to A$。项在该赋值下的值 $t^{\mathbf A}(v)\in A$ 递归地规定如下：若 $t$ 是变量 $x$，取 $v(x)$；若 $t$ 是零元符号 $f$，取 $f^{\mathbf A}()$；若 $t=f(t_1,\ldots,t_n)$ 且 $n>0$，则取
$$
t^{\mathbf A}(v)
=f^{\mathbf A}\bigl(t_1^{\mathbf A}(v),\ldots,t_n^{\mathbf A}(v)\bigr).
$$
递归每次只进入直接子项，因而会在有限步内停在变量或常元处。变量处只读取那个变量的值，常元处不读取赋值。所以给未出现的变量多赋几个值，不会改变结果。

**定义 1.4（等式与满足）** 同一签名下的两个项 $s,t$ 写成等式 $s\approx t$。设 $V$ 是两项中出现的全部变量组成的集合。称 $\Sigma$-代数 $\mathbf A$ 满足这个等式，记作 $\mathbf A\models s\approx t$，如果对每个赋值 $v:V\to A$ 都有 $s^{\mathbf A}(v)=t^{\mathbf A}(v)$。若两项都不含变量，$V=\varnothing$，此时只需在唯一的空赋值下比较两项的值。

这样，例 1.2 的结合律可以写成 $m(m(x,y),z)\approx m(x,m(y,z))$。加入符号 $e$ 后，两个单位元等式写成 $m(e,x)\approx x$ 和 $m(x,e)\approx x$。这些式子是否成立，要看代数怎样解释符号。

**例 1.5（在幂集格中算一项）** 对集合 $U$，记 $\mathbf P(U)$ 为以幂集 $\mathcal P(U)$ 为载体的代数，签名为 $\{\wedge:2,\vee:2,\bot:0,\top:0\}$。两个二元运算分别是交集和并集，两个常元分别是 $\varnothing$ 和 $U$。按包含关系，交集是最大的共同子集，并集是最小的共同超集。即使 $U=\varnothing$，载体也并非空集：它还有一个元素 $\varnothing$。

取 $U=\{1,2,3\}$，令 $t=(x\vee y)\wedge(x\vee\bot)$。在 $v(x)=\{1,2\}$、$v(y)=\{2,3\}$ 时，按定义 1.3 从内往外计算：
$$
t^{\mathbf P(U)}(v)
=(\{1,2\}\cup\{2,3\})\cap(\{1,2\}\cup\varnothing)
=U\cap\{1,2\}=\{1,2\}.
$$
这次算出的值恰好是 $v(x)$。要判断 $t\approx x$，还得检查任意赋值。对任意 $P,Q\subseteq U$，都有 $P\cup\varnothing=P$，且 $P\subseteq P\cup Q$，故 $(P\cup Q)\cap(P\cup\varnothing)=P$。由定义 1.4，$\mathbf P(U)\models t\approx x$。相比之下，$x\vee y\approx\top$ 虽在刚才的赋值下成立，却在 $x,y$ 都取 $\varnothing$ 时失败。

## 1.3　把运算限制到子集上

选了一个子集，原有运算并不会随之改变。要在子集里继续做这些运算，得保证输入来自子集时，在原代数中算出的结果也留在子集里。

**定义 1.6（子代数）** 设 $\mathbf A$ 是 $\Sigma$-代数，$B\subseteq A$ 非空。若对每个 $f\in\Sigma$ 和每个 $\boldsymbol b\in B^{n(f)}$，都有 $f^{\mathbf A}(\boldsymbol b)\in B$，就说 $B$ 对基本运算封闭。此时在 $B$ 上规定
$$
f^{\mathbf B}(\boldsymbol b)=f^{\mathbf A}(\boldsymbol b)
\qquad\bigl(f\in\Sigma,\ \boldsymbol b\in B^{n(f)}\bigr),
$$
得到的 $\Sigma$-代数 $\mathbf B$ 称为 $\mathbf A$ 的子代数，记作 $\mathbf B\le\mathbf A$。载体一旦选定，子代数的运算只能这样限制，不能另选。

若 $n(f)=0$，闭性要求就是 $f^{\mathbf A}()\in B$：没有输入，也得接住输出。另一方面，若没有零元符号，空集对每个基本运算都满足闭性条件，因为没有可供检查的输入元组。定义中的非空要求仍将它排除。

**例 1.7（闭于加法还不够）** 记 $\mathbb N_{>0}=\{1,2,\ldots\}$。任意两个正整数相加仍是正整数，所以按定义 1.6，$\mathbb N_{>0}$ 带原来的加法是 $(\mathbb N_0,+)$ 的子代数。但在签名 $\Sigma_{\mathrm u}$ 下，它不包含 $(\mathbb N_0,+,0)$ 的指定常元，不能成为后者的子代数。也不能把 $1$ 改作常元来补救：子代数必须继承原来的常元。再看偶数集 $2\mathbb N_0=\{2k:k\in\mathbb N_0\}$。它既包含 $0$，又因 $2r+2s=2(r+s)$ 而闭于加法，所以在这两个签名下都能承载相应的子代数。

## 1.4　映射要保留哪些运算

子代数里的运算直接从原代数继承。若是两个各自给定的代数，就不能靠限制来比较了。对一个给定映射，可以问：先算再映过去，和先把输入映过去再算，结果是否一样？

**定义 1.8（同态）** 设 $\mathbf A,\mathbf B$ 是同一签名 $\Sigma$ 的代数。映射 $h:A\to B$ 称为同态，记作 $h:\mathbf A\to\mathbf B$，如果对每个 $f\in\Sigma$，令 $n=n(f)$，对所有 $(a_1,\ldots,a_n)\in A^n$ 都有
$$
h\bigl(f^{\mathbf A}(a_1,\ldots,a_n)\bigr)
=f^{\mathbf B}\bigl(h(a_1),\ldots,h(a_n)\bigr).
$$
在 $n=0$ 时，这条要求是 $h(f^{\mathbf A}())=f^{\mathbf B}()$。这里比较的是两边同名的运算，并不要求 $h$ 是单射或满射。

**例 1.9（保二元运算，不一定保常元）** 在 $M=\{0,1\}$ 上用 $\max$ 作二元运算。三个元素无论怎样加括号，取到的都是三者中最大的；且对每个 $a\in M$ 都有 $\max(0,a)=a=\max(a,0)$。因此 $(M,\max)$ 是半群，$(M,\max,0)$ 是带单位元半群。令 $h:M\to M$ 恒取 $1$。对每个 $a,b\in M$，
$$
h(\max(a,b))=1=\max(1,1)=\max(h(a),h(b)).
$$
按定义 1.8，$h$ 是 $(M,\max)$ 到自身的同态，却不是 $(M,\max,0)$ 到自身的同态，因为 $h(0)=1\ne 0$。这里并没有换映射，只是签名多了一条要核对的要求。

**例 1.10（把集合截到 $W$ 上）** 给定 $W\subseteq U$，令 $h:\mathcal P(U)\to\mathcal P(W)$ 为 $h(S)=S\cap W$。对任意 $S,T\subseteq U$，
$$
\begin{aligned}
h(S\cap T)&=(S\cap W)\cap(T\cap W),\\
h(S\cup T)&=(S\cap W)\cup(T\cap W).
\end{aligned}
$$
在第一个等式中，属于任一边都意味着同时属于 $S,T,W$，反过来也成立。在第二个等式中，两边都是 $W$ 中至少属于 $S,T$ 之一的元素组成的集合。又有 $h(\varnothing)=\varnothing$、$h(U)=W$，所以按定义 1.8，$h:\mathbf P(U)\to\mathbf P(W)$ 是同态。注意，目标中的 $\top$ 解释为 $W$，并不解释为 $U$。例如在例 1.5 的 $U$ 中取 $W=\{1,3\}$，则 $\{1,2\}$ 被送到 $\{1\}$，而 $U$ 被送到 $\{1,3\}$。

## 1.5　从基本运算到整项

检验同态时只核对了签名列出的符号，并没有逐一检查由它们拼成的项。之所以不用重做这些检查，是因为项的每一层都只是对更小的项再做一次基本运算。

**命题 1.11（同态保持项求值）** 设 $\Sigma$ 是单排序有限元运算签名，$\mathbf A,\mathbf B$ 是 $\Sigma$-代数，$h:\mathbf A\to\mathbf B$ 是同态。对任意 $\Sigma$-项 $t$、任意包含其全部变量的有限变量集 $V$ 及任意赋值 $v:V\to A$，都有
$$
h\bigl(t^{\mathbf A}(v)\bigr)=t^{\mathbf B}(h\circ v).
$$

**证明。** 按定义 1.3 中项的构造作结构归纳。若 $t$ 是变量 $x$，左边是 $h(v(x))$，右边是 $(h\circ v)(x)$，两者相等。若 $t$ 是零元符号 $f$，所需等式是 $h(f^{\mathbf A}())=f^{\mathbf B}()$，正是定义 1.8 的零元情形。

若 $t=f(t_1,\ldots,t_n)$，其中 $n=n(f)>0$，设结论已对每个直接子项 $t_i$ 成立。$V$ 也包含这些子项的全部变量，因而可以对它们使用同一赋值 $v$。于是
$$
\begin{aligned}
h\bigl(t^{\mathbf A}(v)\bigr)
&=h\bigl(f^{\mathbf A}(t_1^{\mathbf A}(v),\ldots,t_n^{\mathbf A}(v))\bigr)\\
&=f^{\mathbf B}\bigl(h(t_1^{\mathbf A}(v)),\ldots,h(t_n^{\mathbf A}(v))\bigr)\\
&=f^{\mathbf B}\bigl(t_1^{\mathbf B}(h\circ v),\ldots,t_n^{\mathbf B}(h\circ v)\bigr)\\
&=t^{\mathbf B}(h\circ v).
\end{aligned}
$$
第一、四个等号来自定义 1.3，第二个来自定义 1.8，第三个来自归纳假设。三种情形覆盖了项的所有有限构造，结论成立。

用例 1.10 的 $W=\{1,3\}$ 来核对例 1.5 的计算：先在 $U$ 中算出 $\{1,2\}$，再映过去得到 $\{1\}$；若先映变量的值，则在 $W$ 中算得 $(\{1\}\cup\{3\})\cap(\{1\}\cup\varnothing)=\{1\}$。

**命题 1.12（同态的像是子代数）** 设 $\Sigma$ 是单排序有限元运算签名，$\mathbf A,\mathbf B$ 是 $\Sigma$-代数，$h:\mathbf A\to\mathbf B$ 是同态。则像集 $I=h[A]=\{h(a):a\in A\}$ 非空，且在继承 $\mathbf B$ 的基本运算后成为 $\mathbf B$ 的子代数。

**证明。** 由定义 1.1，$A$ 非空。取 $a_0\in A$，就有 $h(a_0)\in I$。对任意元数 $n>0$ 的 $f\in\Sigma$，任取 $b_1,\ldots,b_n\in I$。按像集的定义，对每个 $i$ 选 $a_i\in A$ 使得 $h(a_i)=b_i$。由定义 1.8，
$$
f^{\mathbf B}(b_1,\ldots,b_n)
=h\bigl(f^{\mathbf A}(a_1,\ldots,a_n)\bigr)\in I,
$$
因为 $f^{\mathbf A}$ 的输出在 $A$ 中。若 $f$ 是零元符号，则 $f^{\mathbf B}()=h(f^{\mathbf A}())\in I$，同样由定义 1.8 得出。于是 $I$ 对每个基本运算都封闭，由定义 1.6 得到 $\mathbf B$ 的子代数。

像是**目标代数**的子代数。回到例 1.10，每个 $T\subseteq W$ 都满足 $h(T)=T$，所以像集是整个 $\mathcal P(W)$。但当 $W\subsetneq U$ 时，$\mathcal P(W)$ 虽是 $\mathcal P(U)$ 的子集，却不包含源代数的常元 $U$，因而不是 $\mathbf P(U)$ 的子代数的载体。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1**　在签名 $\{m:2,e:0\}$ 下，令代数 $\mathbf A$ 的载体为 $\mathbb Z$，$m^{\mathbf A}(a,b)=a-b$，$e^{\mathbf A}()=0$。设 $s=m(m(x,e),y)$，$t=m(x,m(e,y))$。在 $v(x)=a,\ v(y)=b$ 时求两项的值，并判断 $\mathbf A$ 是否满足 $s\approx t$。它满足 $m(x,e)\approx x$ 和 $m(e,x)\approx x$ 中的哪些等式？

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2**　取 $U=\{1,2,3\}$。求例 1.5 的 $\mathbf P(U)$ 中包含元素 $\{1,2\}$ 与 $\{2,3\}$ 的最小子代数，这里的最小是指载体按包含关系最小。若去掉 $\bot,\top$ 两个符号，只保留交、并两个运算，答案怎样改变？分别证明所得子代数确实最小。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3**　找出从 $(\mathbb N_0,+)$ 到 $(\{0,1\},\max)$ 的所有 $\Sigma_{\mathrm s}$-同态，并写出每个同态的像集。若双方都加入符号 $e$，并都把它解释为 $0$，哪些映射仍是同态？

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4**　设 $h:\mathbf A\to\mathbf B$ 是同态，$\mathbf D\le\mathbf B$ 的载体为 $D$。证明：若原像 $C=h^{-1}(D)$ 非空，则 $C$ 承载 $\mathbf A$ 的子代数。说明为什么签名中有零元符号时 $C$ 必非空，并举出没有零元符号且 $C=\varnothing$ 的例子。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5**　设 $h:\mathbf A\to\mathbf B$ 是同态，$\mathbf A\models s\approx t$。证明：像集 $h[A]$ 继承 $\mathbf B$ 的运算后，也满足 $s\approx t$。由此说明 $h$ 满射时 $\mathbf B$ 满足该等式，并举例说明去掉满射条件后，$\mathbf B$ 可以不满足该等式。

</div>
