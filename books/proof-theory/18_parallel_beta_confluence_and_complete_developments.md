# 第十八章　两条规约路径先后不同，为什么仍能碰头

把 $(\lambda x.(g\,x)\,x)N$ 的最外层先缩掉，$N$ 会变成两份；先缩掉 $N$ 中的一处红式，却只做了一份工作。这两条分支未必各走一步就能相等，因为较慢的分支要在两个副本上补做。要证明它们仍可在未来合流，与其要求普通一步有菱形，不如定义一种可以在同一个树形证明里处理多个红式 的平行步。

## 18.1　“一起缩掉”是一条新的关系，不是执行顺序

采用[第一章](01_introduction_to_proof_theory.md)的变量、抽象、应用与避免捕获替换，式按绑定变量改名识别。本章写 $\to_\beta$ 为单红式规约，$\to_\beta^*$ 为其自反传递闭包。类型标记暂略：以下证明不检查类型；保留简单类型的标记也可用同一组规则，缩约不改写标记本身。

定义**平行一步** $M\Rightarrow N$ 为以下规则生成的关系：
$$
\begin{array}{c}
x\Rightarrow x,\\
M\Rightarrow M'\ \Longrightarrow\ \lambda x.M\Rightarrow\lambda x.M',\\
M\Rightarrow M',\ N\Rightarrow N'\ \Longrightarrow\ MN\Rightarrow M'N',\\
M\Rightarrow M',\ N\Rightarrow N'\ \Longrightarrow\
(\lambda x.M)N\Rightarrow M'[N'/x].
\end{array}
$$
第三条即使遇到根部红式也可以用；第四条则让缩约根部与缩约体、实参同在一个推导里。结构归纳给 $M\Rightarrow M$，所以允许“这部分暂时不动”。普通一步包含在平行一步中：在所选 β 位置用第四条，其余部分取自反。这关系的另一边是 $\Rightarrow\ \subseteq\ \to_\beta^*$：按规则归纳，前三条分别在子式内做有限步即可，第四条可先把体、实参缩成 $M',N'$，最后再缩根。

**引理 18.1（平行替换）。** 若 $M\Rightarrow M'$ 且 $N\Rightarrow N'$，则
$$
M[N/x]\Rightarrow M'[N'/x].
\tag{18.1}
$$

**证明。** 对 $M\Rightarrow M'$ 的规则推导归纳。变量恰为 $x$ 时结论是 $N\Rightarrow N'$，其余变量自反。抽象下先把绑定名换新，进入体用归纳；不缩根的应用对两支分别用归纳。剩下根部缩约情形，记 $M=(\lambda y.P)Q$、$M'=P'[Q'/y]$，其中 $P\Rightarrow P'$、$Q\Rightarrow Q'$。先改名使 $y\ne x$ 且 $y$ 不在 $N,N'$ 中自由出现。两条归纳假设及平行 β 规则给
$$
(\lambda y.P[N/x])\,Q[N/x]\Rightarrow
P'[N'/x]\bigl[Q'[N'/x]/y\bigr].
$$
由[第九章引理 9.5](09_strong_normalization_for_implication.md)证明中使用的避免捕获替换交换式，右边就是 $(P'[Q'/y])[N'/x]$。因此根部缩约也满足 (18.1)。即便原来的 $x$ 有多份副本，式 (18.1) 也能用一次平行规则送完这些副本。

## 18.2　全部发展：先看原式里的红式，不追刚长出来的红式

按结构定义 $M^\star$：
$$
\begin{aligned}
x^\star &= x,\\
(\lambda x.M)^\star &=\lambda x.M^\star,\\
((\lambda x.M)N)^\star &=M^\star[N^\star/x],\\
(MN)^\star&=M^\star N^\star &&(M\text{ 在原式中不是抽象}).
\end{aligned}
\tag{18.2}
$$
最后一行按**原**函数位置判断；如果 $M^\star$ 才变成抽象，不再追加一次新的根部缩约。例如 $((\lambda x.x)(\lambda y.y))a$ 的完全发展是 $(\lambda y.y)a$，还没有正规。这样定义是为了给所有**从同一原式出发的平行一步**一个共同接点，不是为了宣布一招就正规化。

**定理 18.2（完全发展的三角性质）。** 只要 $M\Rightarrow N$，便有 $N\Rightarrow M^\star$。

**证明。** 按 $M\Rightarrow N$ 的推导归纳。变量与抽象直接用定义。若末条为平行 β，原式为 $(\lambda x.R)S$，结果为 $R'[S'/x]$。归纳给 $R'\Rightarrow R^\star$、$S'\Rightarrow S^\star$，再用 (18.1)，得到 $R'[S'/x]\Rightarrow R^\star[S^\star/x]=M^\star$。

若末条是普通应用的平行规则，有两种情况。原函数位置不是抽象时，$M^\star$ 也按最后一行构造，直接对两支用归纳，再做应用的平行规则；即便结果函数位置此刻是抽象，也可以选不缩根。原函数位置本来就是抽象时，这一步漏做了根部，结果仍形如 $(\lambda x.R')S'$；函数位置的抽象规则以 $R\Rightarrow R'$ 为前提。对这条前提和实参的前提应用归纳，再在现在这一步同时缩根，恰好到 $R^\star[S^\star/x]$。所以选择“现在不缩根”只延后了工作，没有丢掉共同接点。

## 18.3　从一个菱形铺成任意有限的两条路径

**引理 18.3（菱形铺格）。** 若一个关系 $R$ 对每个一步峰 $B\leftarrow_R A\to_R C$ 都有一步共同后继，则 $R^*$ 汇合：从同一点出发的两条有限路径有共同后继。若允许其中一边是零步，给 $R$ 加上自反步后同样成立。

**证明。** 若两条路径长度为 $m,n$，把它们放在方格阵的左、上两边。由一步菱形补出左上角小格的第四点，再逐行或逐列补其后的格子。每一步补格只用已经存在的两条出边；最终右下角同时接在两条原路径的末尾。某条路径长度为零时，另一条末尾本身就是共同后继。

**定理 18.4（Church–Rosser 与正规式唯一）。** $\to_\beta^*$ 汇合。两个式可由允许反向的有限 β 链相连，当且仅当它们有一个共同 β 后继。特别地，若一个式有 β 正规式，它至多有一个（按绑定改名识别）；对有简单类型的式，正规式实际存在，且任何一直规约下去的策略都会停在同一个正规式。

**证明。** 若 $M\Rightarrow N_1,N_2$，三角性质将二者都送到 $M^\star$，所以平行一步具菱形。引理 18.3 给 $\Rightarrow^*$ 汇合，而 $\to_\beta\subseteq\Rightarrow\subseteq\to_\beta^*$ 意味着两个多步关系相同。要允许反向，记 $A\sim B$ 为“有共同后继”。其自反、对称显然；若 $A,B$ 汇合于 $P$、$B,C$ 汇合于 $Q$，就从 $B$ 的这两条路用汇合性让 $P,Q$ 再碰头，证明传递。所以 $\sim$ 是包含所有 β 步的等价关系，因而包含所有 β 转换；反向显然。两个正规式若有共同后继，它们都不能再缩，必为同一式。最后，[第九章](09_strong_normalization_for_implication.md)的强正规化给有类型的式终止；终止与刚才的唯一性合用，才有最后一句。

这条结论不意味着无类型的式都会停：若 $\Omega=(\lambda x.xx)(\lambda x.xx)$，则 $(\lambda z.a)\Omega$ 有正规式 $a$，但也可反复在被丢弃的实参中缩 $\Omega$。汇合断言的是两条**有限**规约路径能再会合，并没有声称任何走法都有限。平行规约和完全发展的原始处理可对读 [Takahashi 的论文](https://doi.org/10.1006/inco.1995.1057)。[下一章](19_eta_commutation_and_canonical_typed_forms.md)还会把只转发实参的抽象识别掉，再核对两种规约是否互相干扰。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 对 $M=((\lambda x.x)(\lambda y.y))a$，计算 $M^\star$ 和 $(M^\star)^\star$，说明哪一个红式是完全发展中新出现的。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 令 $M=\lambda y.(\lambda z.z)x$、$N=(\lambda u.u)y$，取 $M'=\lambda y.x$、$N'=y$。写出 (18.1) 在此处的两边及一条平行推导，明确何处需要先改绑定名。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 令 $M=(\lambda x.(\lambda z.z)x)((\lambda w.w)a)$。分别在平行一步中保留和缩掉外层红式，给出两个不同结果，使二者都通过三角性质到达 $M^\star$；指出哪一条平行边同时缩了两处。

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 设 $f,a,b,c$ 为互异自由标记。判断 $(\lambda x.x)(f((\lambda y.y)b))$ 与 $f((\lambda y.b)c)$ 是否 β 等价。把后一个式里的自由 $b$ 改为 $a$ 后，结论如何？

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 给 $(\lambda z.a)\Omega$ 写出一条到达正规式的路径和一条无限 β 路径。为什么第二条路径不违反 Church–Rosser？它的任意有限前缀仍能怎样到达同一个正规式？

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
