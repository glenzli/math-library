# 第二章　Tarski–Vaught 判据的量词见证

只准比较大小时，在 $1$ 和 $2$ 之间找一个数，选 $\sqrt{2}$ 或选 $3/2$ 都行。如果要求答案是有理数，换成后一个就解决了。可是，如果要找的数还得满足一句带量词的条件，比如“对每个数……还存在另一个数……”，刚才的换法就需要理由了。这里有两件事要分开：先问能不能找一个有理数，仍在实数中核对条件；再问把条件里的量词也改到有理数中取值，会不会改变真假。第一章 1.2 讲过，公式的真假要在指定结构中，按给定的赋值来计算。现在把同一组参数放进一大一小两个结构，问题是：这两次计算什么时候总能给出同一个答案？

## 2.1 同一组参数，两种量词范围

**定义 2.1（子结构与初等子结构）。** 设 $\mathcal A,\mathcal B$ 是同一带等号的一阶语言 $L$ 的结构，论域分别为 $A,B$。称 $\mathcal A$ 是 $\mathcal B$ 的**子结构**，记作 $\mathcal A\subseteq\mathcal B$，如果 $A$ 是 $B$ 的非空子集，且符号的解释满足下列条件：

- 每个常元在 $\mathcal B$ 中的值都在 $A$ 中，并且在 $\mathcal A$ 中取同一值。
- 对每个函数符号，用 $A$ 中的元素作输入，在 $\mathcal B$ 中算出的结果仍在 $A$ 中，也正是 $\mathcal A$ 中的运算结果。
- 对每个 $n$ 元关系符号 $R$，有 $R^{\mathcal A}=R^{\mathcal B}\cap A^n$。也就是说，从 $A$ 取出的一组元素，在两边要么都满足这个关系，要么都不满足。

若还有下列真值条件，就称 $\mathcal A$ 是 $\mathcal B$ 的**初等子结构**，记作 $\mathcal A\preccurlyeq\mathcal B$：对每个 $m\ge 0$，每个自由变量都在互异变量表 $\bar u=(u_1,\ldots,u_m)$ 中的 $L$-公式 $\varphi(\bar u)$，以及每个 $\bar a\in A^m$，都有
$$
\mathcal A\models\varphi(\bar a)
\quad\Longleftrightarrow\quad
\mathcal B\models\varphi(\bar a).
$$

这里 $\varphi(\bar a)$ 表示依次给变量表中的变量赋值，并不是把 $\bar a$ 写成语言里的新常元。赋值的各坐标可以相同。$m=0$ 时，$A^0$ 只有空元组，此时比较的是句子的真值。

**命题 2.2（无量词公式的真值）。** 设 $L$ 是带等号的一阶语言，$\mathcal A$ 是 $\mathcal B$ 的非空 $L$-子结构。对每个无量词 $L$-公式 $\varphi(\bar u)$ 及其每组来自 $A$ 的自由变量赋值 $\bar a$，$\mathcal A\models\varphi(\bar a)$ 当且仅当 $\mathcal B\models\varphi(\bar a)$。

**证明。** 先沿项的构造归纳。变量按同一赋值取值，常元按定义 2.1 取同一值，这些值都在 $A$ 中。若输入的各子项在两边都取相同的值，且值都在 $A$ 中，定义 2.1 的函数条件保证复合项也是如此。因此每个项在两边都得到同一个属于 $A$ 的值。

等式比较的是同样的两个值；关系原子式则在两边用同一组值检验关系，定义 2.1 的关系条件保证结果相同。这就处理了所有原子公式。再沿无量词公式的构造归纳：否定把相同的真值变成相同的真值，合取等布尔联结词在输入真值相同时也给出相同的结果。

**例题 2.3（区间里的见证丢了）。** 在只含二元关系符号 $<$ 的语言中，令 $\mathcal A=(\{0,2\},<)$、$\mathcal B=(\{0,1,2\},<)$，均取通常的严格次序。则 $\mathcal A$ 是 $\mathcal B$ 的子结构，但不是初等子结构。

**解。** 这里没有常元或函数需要检查，$\mathcal A$ 中的 $<$ 是 $\mathcal B$ 中的 $<$ 在 $\{0,2\}$ 上的限制，故有子结构包含。令 $\eta(x,u,v)$ 为 $u<x\land x<v$，给 $u,v$ 分别赋值 $0,2$。在 $\mathcal B$ 中，$x=1$ 使两条不等式都成立，所以 $\exists x\,\eta(x,0,2)$ 为真。在 $\mathcal A$ 中，$x=0$ 不满足第一条，$x=2$ 不满足第二条，再没有其他取值。因此同一个存在式在 $\mathcal A$ 中为假，不满足定义 2.1 的初等性条件。

比较号没有变，变的是量词可以选取的数。这个例子只丢了一个区间里的点。一般的公式还可能有好几层量词，怎样把这些情形一起处理？

## 2.2 见证留在小结构，条件先在大结构检验

**定理 2.4（Tarski–Vaught 判据）。** 设 $L$ 是带等号的一阶语言，$\mathcal A$ 是 $\mathcal B$ 的非空 $L$-子结构，论域分别为 $A,B$。则 $\mathcal A\preccurlyeq\mathcal B$ 当且仅当：对每个 $m\ge 0$、每个自由变量都在互异的 $x,u_1,\ldots,u_m$ 中的 $L$-公式 $\psi(x,\bar u)$，以及每组 $\bar a\in A^m$，都有
$$
\mathcal B\models\exists x\,\psi(x,\bar a)
\quad\Longrightarrow\quad
\text{存在 }b\in A\text{ 使得 }\mathcal B\models\psi(b,\bar a).
\tag{2.1}
$$

使 $\psi$ 为真的取值就是这个存在式的**见证**。式 (2.1) 要求见证来自 $A$，但仍在 $\mathcal B$ 中检验它是不是真的满足 $\psi$。这里没有要求 $\psi$ 无量词。右边推出左边不需要额外条件：$b$ 既然在 $A$ 中，也就在 $B$ 中。

**证明。** 先设 $\mathcal A\preccurlyeq\mathcal B$。若 $\mathcal B\models\exists x\,\psi(x,\bar a)$，由定义 2.1，这个存在式在 $\mathcal A$ 中也为真。按存在量词的取值规则，有 $b\in A$ 使 $\mathcal A\models\psi(b,\bar a)$。现在把 $b$ 和 $\bar a$ 一起作为参数。它们全在 $A$ 中，再用一次定义 2.1，得到 $\mathcal B\models\psi(b,\bar a)$。

反过来，设式 (2.1) 成立。沿公式的构造归纳，证明每个公式在**所有来自 $A$ 的自由变量赋值**下，两边真值都相同。原子公式由命题 2.2 处理。对否定与合取，归纳假设给出子公式的真值相同，再用真值表即可。其余布尔联结词可用否定和合取表达；全称式 $\forall x\,\theta$ 等价于 $\neg\exists x\,\neg\theta$，因为两者都断言找不到使 $\theta$ 为假的取值。因此只剩存在量词这一步。

考虑 $\exists x\,\psi(x,\bar u)$，固定 $\bar a\in A^m$。若这个存在式在 $\mathcal A$ 中为真，取它在 $\mathcal A$ 中的见证 $b\in A$。归纳假设适用于子公式 $\psi$ 和赋值 $(b,\bar a)$，所以 $\mathcal B\models\psi(b,\bar a)$，从而存在式在 $\mathcal B$ 中也为真。

若这个存在式在 $\mathcal B$ 中为真，式 (2.1) 给出 $b\in A$，使 $\mathcal B\models\psi(b,\bar a)$。此时才能对整个赋值 $(b,\bar a)$ 使用归纳假设，得到 $\mathcal A\models\psi(b,\bar a)$，从而存在式在 $\mathcal A$ 中也为真。归纳完成，由定义 2.1，$\mathcal A\preccurlyeq\mathcal B$。

后一方向正是判据起作用的地方：先在大结构里找到一个属于小结构的见证，归纳假设才允许把检验这个见证的公式转到小结构中。

## 2.3 纯线序：移动见证，固定参数

在实数的纯线序中，可以移动一个点，又让有限个指定的点原地不动。关键是要把移动扩展成整条数轴上的保序双射。这样，变化的就不只是几条不等式中的取值，量词所遍历的整条数轴也有了对应。

**引理 2.5（数轴上的有限点插值）。** 设 $P\subseteq\mathbb R$ 是有限集，$b,c\in\mathbb R$。若对每个 $p\in P$，$b$ 与 $p$ 的比较结果（小于、等于或大于）都同 $c$ 与 $p$ 的比较结果相同，则存在严格递增的双射 $h:\mathbb R\to\mathbb R$，使 $h(b)=c$，且对每个 $p\in P$ 都有 $h(p)=p$。

**证明。** 若 $b\in P$，比较条件给出 $c=b$，取恒等映射即可。否则 $c$ 也不在 $P$ 中。把 $P\cup\{b\}$ 和 $P\cup\{c\}$ 分别排成
$$
s_1<\cdots<s_n,\qquad t_1<\cdots<t_n.
$$
在两列中，排在 $b$ 和 $c$ 之前的是 $P$ 中的同一批点，所以 $b$ 和 $c$ 占同一位置。去掉这两个点后，两列都是 $P$ 的递增排列。因此按位置把 $s_i$ 配给 $t_i$，会把 $b$ 配给 $c$，并把每个 $p\in P$ 配给自身。

在相邻点之间用一次函数连接，两端用平移：
$$
h(x)=
\begin{cases}
t_1+x-s_1, & x\le s_1,\\[2pt]
t_i+\dfrac{t_{i+1}-t_i}{s_{i+1}-s_i}(x-s_i),
   & s_i\le x\le s_{i+1},\quad 1\le i<n,\\[6pt]
t_n+x-s_n, & x\ge s_n.
\end{cases}
$$
相邻公式在公共端点 $s_i$ 给出同一个值 $t_i$。每一段的斜率都为正。若 $x<y$，用落在 $[x,y]$ 中的端点把这段区间切开，每一段上像值都随取值增加，且至少有一段长度为正，所以 $h(x)<h(y)$。两端的平移分别覆盖以 $t_1,t_n$ 为端点的对应射线；对任意 $y\in[t_i,t_{i+1}]$，取
$$
\frac{x-s_i}{s_{i+1}-s_i}
=
\frac{y-t_i}{t_{i+1}-t_i}
$$
就得到 $x\in[s_i,s_{i+1}]$ 且 $h(x)=y$。所以所有段的像合起来覆盖 $\mathbb R$，而严格递增保证单射。若 $P$ 为空，则 $n=1$，没有中间段，两端公式都是 $h(x)=x+c-b$。

**例题 2.6（有理数与实数的纯线序）。** 在只含二元关系符号 $<$ 的语言中，令 $\mathcal Q=(\mathbb Q,<)$、$\mathcal R=(\mathbb R,<)$，均取通常的严格次序。则 $\mathcal Q\preccurlyeq\mathcal R$。

**解。** $\mathbb Q$ 非空，且有理数上的 $<$ 正是实数上的 $<$ 的限制，所以按定义 2.1，$\mathcal Q\subseteq\mathcal R$。为检验定理 2.4，任取公式 $\psi(x,\bar u)$ 及有理参数 $\bar a$。假设 $\mathcal R\models\exists x\,\psi(x,\bar a)$，取一个实数见证 $b$。

先给 $b$ 定位。把参数中不同的值排成 $p_1<\cdots<p_k$，记它们的集合为 $P$。排序只为了定位，不改变 $\bar a$ 在公式中的赋值顺序。若 $k=0$，取 $c=0$。若 $k>0$，按 $b$ 的位置选取 $c$：
$$
c=
\begin{cases}
p_i, & b=p_i,\\
p_1-1, & b<p_1,\\
(p_i+p_{i+1})/2, & p_i<b<p_{i+1},\quad 1\le i<k,\\
p_k+1, & b>p_k.
\end{cases}
$$
每个选出的 $c$ 都是有理数。中间一格的取法严格夹在两端之间，因为中点到两端的距离都是 $(p_{i+1}-p_i)/2>0$；两头的取法则分别比最左的参数小 $1$、比最右的参数大 $1$。因此 $c$ 和 $b$ 相对于每个参数的比较结果都相同。

再用引理 2.5 把 $b$ 送到 $c$，同时固定 $P$。例如参数为 $1,2$、$b=\sqrt{2}$ 时，由 $1^2<2<2^2$ 知 $b$ 在中间一格，于是取 $c=3/2$。插值把 $(1,\sqrt{2},2)$ 依次配到 $(1,3/2,2)$。在左边一段 $[1,\sqrt{2}]$ 上，
$$
h(x)=1+\frac{x-1}{2(\sqrt{2}-1)},
\qquad h(\sqrt{2})=1+\frac12.
$$
对区间条件而言，这一步就是把 $1<\sqrt{2}<2$ 换成 $1<3/2<2$。要保住任意公式的真假，还要用到 $h$ 在整条数轴上都是双射。

严格递增的双射保留并反映 $<$：若 $s\ge t$，就有 $h(s)\ge h(t)$，所以 $h(s)<h(t)$ 也能推出 $s<t$。因此 $h$ 是纯线序 $\mathcal R$ 到自身的同构。第一章 1.3 的同构保真说的是：同一语言的结构之间若有同构，把自由变量的赋值逐坐标送过去，任意公式的真值不变。这里各参数都被固定，故
$$
\mathcal R\models\psi(b,\bar a)
\quad\Longleftrightarrow\quad
\mathcal R\models\psi\bigl(h(b),h(\bar a)\bigr)
\quad\Longleftrightarrow\quad
\mathcal R\models\psi(c,\bar a).
$$
这就找到了在 $\mathcal R$ 中检验合格的有理见证。定理 2.4 给出 $\mathcal Q\preccurlyeq\mathcal R$。这里并不要求 $h$ 把整个 $\mathbb Q$ 映回 $\mathbb Q$；只需要它固定这次用到的参数，并把这一个见证送到有理数中。

## 2.4 加入乘法：同一位置不再足够

**例题 2.7（加入乘法的反例）。** 在含二元关系符号 $<$ 和二元函数符号 $\cdot$ 的语言中，令 $\mathcal Q_\times=(\mathbb Q,<,\cdot)$、$\mathcal R_\times=(\mathbb R,<,\cdot)$，均取通常的次序与乘法。则 $\mathcal Q_\times$ 是 $\mathcal R_\times$ 的子结构，但不是初等子结构。

**解。** 次序仍是限制。两个有理数在实数中相乘，结果是它们通常的有理数乘积，仍属于 $\mathbb Q$。所以定义 2.1 的子结构条件都成立。

这次给区间条件添上一条等式：
$$
\psi(x,u,v)=(u<x)\land(x<v)\land(x\cdot x=v).
$$
仍给 $u,v$ 分别赋值 $1,2$。实数中 $2$ 的正平方根 $b=\sqrt{2}$ 满足 $b\cdot b=2$。平方在非负实数上严格递增：若 $0\le s<t$，则 $t^2-s^2=(t-s)(t+s)>0$。因而 $1^2<2<2^2$ 给出 $1<b<2$。所以 $\mathcal R_\times\models\exists x\,\psi(x,1,2)$。

若有理数 $m/n$ 是实数结构中的见证，把它写成最简分数，取 $m\in\mathbb Z$、$n\in\mathbb Z_{>0}$。由乘法等式得到
$$
m^2=2n^2.
$$
于是 $m^2$ 是偶数。奇数的平方仍是奇数，所以 $m$ 是偶数。写 $m=2k$，代入得 $n^2=2k^2$，同理 $n$ 也是偶数。这和分数已经最简矛盾。因此实数结构中的这个存在式没有有理见证，定理 2.4 的条件失败。

也可以直接看出例题 2.6 的移动在哪里失效。那个 $h$ 固定 $2$，把 $\sqrt{2}$ 送到 $3/2$，所以
$$
h(\sqrt{2}\cdot\sqrt{2})=h(2)=2,
\qquad
h(\sqrt{2})\cdot h(\sqrt{2})=\frac94.
$$
两边不同。这个双射还是保序的，却已不是带乘法的结构的同构。

## 2.5 为指定参数补足量词见证

上一节以有理数作候选论域，发现它没有留下实数结构中 $x\cdot x=2$ 的正根。若我们只要求小结构含有指定参数，可以从这些参数出发，遇到在大结构中成立的存在式就收进一个见证。新元素本身也会成为参数，所以要重复这个过程。

**定理 2.8（向下 Löwenheim–Skolem 定理）。** 设 $L$ 为带等号的一阶语言，逻辑变量可数，每个非逻辑符号的元数有限。设 $\mathcal B$ 是论域为 $B\ne\varnothing$ 的 $L$-结构，$C\subseteq B$。在经典集合论中，有初等子结构 $\mathcal A\preccurlyeq\mathcal B$，其论域 $A$ 满足
$$
C\subseteq A,\qquad
\lvert A\rvert\le\max\{\aleph_0,\lvert L\rvert,\lvert C\rvert\}.
$$
这里 $\lvert L\rvert$ 计非逻辑符号的个数。若 $\kappa$ 是无限基数且 $\lvert L\rvert\le\kappa\le\lvert B\rvert$、$\lvert C\rvert\le\kappa$，则 $A$ 可以取恰好大小 $\kappa$。

**证明。** 写 $\mu=\max\{\aleph_0,\lvert L\rvert,\lvert C\rvert\}$。取 $b_0\in B$，令 $A_0=C\cup\{b_0\}$，用来处理 $C$ 为空的情形。在第 $n+1$ 步保留 $A_n$，并向其中加入两类元素。

1. 对每个函数符号 $f$，加入一切 $f^{\mathcal B}(\bar a)$，其中 $\bar a$ 取自 $A_n$ 且长度恰是 $f$ 的元数。常元的值也加入，可把它看作零元函数的值。
2. 对每个公式 $\psi(x,\bar u)$ 与参数元组 $\bar a\in A_n^{|\bar u|}$，若 $\mathcal B\models\exists x\,\psi(x,\bar a)$，加入一个在 $\mathcal B$ 中实际满足 $\psi(x,\bar a)$ 的元素。可预先良序化 $B$，每次取最靠前的见证。

若 $|A_n|\le\mu$，有限元组的总数至多 $\mu$。一条公式虽可包含任意多的符号，但每条只用有限多个，故公式可以编码为至多 $\mu$ 个字母上的有限字，总数至多 $\mu$。两类请求各至多有 $\mu$ 个，每个只增加至多一个元素。由无限基数的有限幂及可数并计数，得到 $|A_{n+1}|\le\mu$，以及 $A=\bigcup_{n<\omega}A_n$ 也满足 $|A|\le\mu$。

$A$ 非空。任一有限元组的坐标全都在某个共同的 $A_n$ 中，所以 $A$ 在每个函数下封闭，且包含全部常元。把函数与关系限制在 $A$ 上便有 $L$-子结构 $\mathcal A$。同理，任何在大结构中成立、参数来自 $A$ 的存在式，其所有参数都已在同一轮出现，下一轮就有一个见证进入 $A$。定理 2.4 因而给出 $\mathcal A\preccurlyeq\mathcal B$。

若要取恰好大小 $\kappa$，先选 $D\subseteq B$，$|D|=\kappa$，对种子集 $C\cup D$ 应用刚证的上界。得到的 $A$ 含有 $D$，上界与下界都为 $\kappa$。

**例题 2.9（从有理种子扩到可数初等子结构）。** 沿用例题 2.7 的实数结构 $(\mathbb R,<,\cdot)$，任给至多可数个需保留的实数构成的集合 $S$。能否保留 $S$ 与所有有理数，同时把论域缩为可数？

**解。** 把 $\mathbb Q\cup S$ 作为种子交给定理 2.8，所得初等子结构至多可数。它包含无穷的 $\mathbb Q$，所以恰可数。在所有允许的见证选择下，$1,2$ 已进入种子，而上一节的公式 $\psi(x,1,2)$ 在实数中有唯一见证 $\sqrt2$，故这个点也必在所得子结构中。存在不意味着任选一个包含 $\mathbb Q\cup S$ 的可数子结构都可用，上一节已说明只取 $\mathbb Q$ 会漏掉什么。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（忘掉一些符号）。** 设 $L_0\subseteq L$ 是带等号的一阶语言，记 $\mathcal A|_{L_0}$ 为只保留 $\mathcal A$ 中 $L_0$ 符号的解释、论域不变的结构。证明：若 $\mathcal A\preccurlyeq\mathcal B$ 是 $L$ 中的初等子结构包含，则 $\mathcal A|_{L_0}\preccurlyeq\mathcal B|_{L_0}$。反过来，即使已知 $\mathcal A$ 是 $\mathcal B$ 的 $L$-子结构，能否由它们在 $L_0$ 中的初等性推出在 $L$ 中的初等性？

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（截取数轴的一段）。** 设 $S$ 是 $\mathbb R$ 的非空子集，在只含 $<$ 的语言中赋予它限制次序。证明 $(S,<)\preccurlyeq(\mathbb R,<)$ 当且仅当：$S$ 没有最小元，也没有最大元，并且任意两个不同的 $S$ 中元素之间还有 $S$ 中的元素。用这个结论分别判断 $S=\mathbb Q\cap(0,1)$ 和 $S=\mathbb Q\cap[0,1)$。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（能不能只查无参数的公式）。** 在纯线序语言中，令 $\mathcal A=(\{0\},<)$、$\mathcal B=(\mathbb R,<)$。证明：对每个自由变量至多为 $x$ 的公式 $\psi(x)$，若 $\mathcal B\models\exists x\,\psi(x)$，则 $\mathcal B\models\psi(0)$。再给出一个带参数的存在式，说明 $\mathcal A$ 不是 $\mathcal B$ 的初等子结构。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（能不能只查无量词的条件）。** 语言只含一个二元关系符号 $E$，另有逻辑等号。取 $A=\mathbb N\times\mathbb N$，其中 $\mathbb N=\{0,1,2,\ldots\}$；令 $B=A\cup\{\ast\}$，其中 $\ast\notin A$。在 $\mathcal B$ 中，两个数对满足 $E$ 当且仅当它们第一坐标相同；$\ast$ 只和自身满足 $E$，与数对在两个方向上都不满足 $E$。令 $\mathcal A$ 上的 $E$ 为限制关系。

证明：对每个无量词公式 $\psi(x,\bar u)$ 和每组 $\bar a\in A^m$，若 $\mathcal B\models\exists x\,\psi(x,\bar a)$，就有 $b\in A$ 使 $\mathcal B\models\psi(b,\bar a)$。再写出一个句子，证明 $\mathcal A$ 不是 $\mathcal B$ 的初等子结构。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（有限多个解能否全部留下）。** 设 $\mathcal A\preccurlyeq\mathcal B$。证明：对任意公式 $\psi(x,\bar u)$ 和参数 $\bar a$（各坐标都在 $A$ 中），如果
$$
\{b\in B:\mathcal B\models\psi(b,\bar a)\}
$$
是有限集，那么它的每个元素都在 $A$ 中。反过来，若只知 $\mathcal A$ 是 $\mathcal B$ 的非空子结构，且对所有这样的公式与参数，凡在 $\mathcal B$ 中只有有限多个解，解就全在 $A$ 中，能否推出 $\mathcal A\preccurlyeq\mathcal B$？

</div>

<div data-mb-exercise="ch02-ex06">

**练习 2.6（语言本身也占用基数）。** 设 $\kappa$ 是不可数基数，$L$ 只有等号和 $\kappa$ 个常元名。在论域大小严格超过 $\kappa$ 的结构 $\mathcal B$ 中，把不同常元解释为不同元素。求 $\mathcal B$ 的初等子结构可能达到的最小基数。说明即便种子为空，为什么一般也不能把定理 2.8 的上界改成 $\max\{\aleph_0,\lvert C\rvert\}$。

</div>
