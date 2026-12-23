# 第十九章　只用等式矩形，能认出群里的交换子吗

在群里，交换子量化的是两个方向的变化不交换。到了别的代数结构，上来写 $x^{-1}y^{-1}xy$ 可能连语法都没有，但「一个方向上的等式，换了另一个方向的输入还保不保得住」仍然能问。本章先把这句话写成项条件，再证明在群里它恰好读出通常的正规子群交换子。关键是一个矩形的第四角如何由另外三角决定。

## 19.1 把项的两个输入块各换一次

令 $\alpha,\beta,\gamma$ 为同一代数的同余。若对任意项 $t(\mathbf x,\mathbf y)$（允许带固定参数），以及逐坐标满足 $\mathbf a\equiv_\alpha\mathbf a'$、$\mathbf b\equiv_\beta\mathbf b'$ 的两组输入，都成立
$$
t(\mathbf a,\mathbf b)\equiv_\gamma t(\mathbf a,\mathbf b')
\quad\Longrightarrow\quad
t(\mathbf a',\mathbf b)\equiv_\gamma t(\mathbf a',\mathbf b'),
$$
就记作 $C(\alpha,\beta;\gamma)$。可把四个值排成矩形：横向让 $\mathbf y$ 沿 $\beta$ 变化，纵向让 $\mathbf x$ 沿 $\alpha$ 变化；上行一旦模 $\gamma$ 相等，就要求下行也相等。

定义 $[\alpha,\beta]_{\rm tc}$ 为使这个条件成立的最小同余。这个定义确实有意义：最大同余一定符合；若若干个同余各自符合，上行对它们的交相等就会让下行对每一个都相等，所以交也符合。这里并不从矩形定义预先假定交换对称，群和环的对称性将在计算后得到。

## 19.2 群上的答案

对群 $G$ 中正规子群 $M,N$，写 $[M,N]$ 为由 $[m,n]=m^{-1}n^{-1}mn$（$m\in M,n\in N$）生成的子群。共轭会把两元素仍送回各自的正规子群，故 $[M,N]$ 正规。正规子群 $K$ 对应的同余写作「模 $K$ 相等」。

**定理 19.1（群的项条件）。** 若 $\alpha,\beta,\gamma$ 分别对应 $M,N,K$，则
$$
C(\alpha,\beta;\gamma)\quad\Longleftrightarrow\quad [M,N]\subseteq K.
$$
从而群的项条件交换子恰对应通常的群交换子。

**证明。** 必要性取项 $t(x,y)=[x,y]$、两输入分别为 $1,m$ 与 $1,n$。上行两个值都是 $1$，所以下行也应模 $K$ 相同，即 $[m,n]\in K$。

对充分性，先到 $G/K$ 中计算；各正规子群换成它们的像。现在 $M$ 的元素与 $N$ 的元素两两交换。考虑以下类型的矩形：
$$
\begin{pmatrix}g&gn\\ gm&gmn\end{pmatrix},
\qquad m\in M,\quad n\in N.
$$
单个 $\mathbf x$ 变量给左右相同的矩形，单个 $\mathbf y$ 变量给上下相同的矩形，常参数给四角相同的矩形；三种都属于所列类型。它们逐格相乘也保留该类型。具体地，若再乘以基角为 $h$、变化为 $m'\in M,n'\in N$ 的矩形，令 $m^h=h^{-1}mh,\ n^h=h^{-1}nh$，则新基角为 $gh$，新两个变化分别为 $m^h m'$ 与 $n^h n'$。右下角原本为 $gh\, m^h n^h m'n'$；因 $n^h$ 与 $m'$ 交换，它正是所需的次序。

任意群项可以展开成变量及其逆、常参数及其逆的有限乘积。对变量取逆以后，它仍只沿原来的方向变化，且新差仍在相应正规子群；故这类项给出的四角总在上述类型中。若上行相等，$gn=g$ 强制 $n=1$，所以下行也相等。回到商前，就是所求的模 $K$ 条件。

因此这里的矩形检验没有漏掉比二元交换子更复杂的项：单个交换子的条件一旦集合起来，就已经足够控制任意群项。

## 习题

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 若 $\alpha$ 或 $\beta$ 是相等同余，直接由项条件证明在任何代数上其项条件交换子为相等同余。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 证明 $[M,N]\subseteq M\cap N$；若 $M\cap N=\{1\}$，两个方向的项比较有什么结论？

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 在八阶二面体群 $D_8=\langle r,s\mid r^4=s^2=1,\ srs=r^{-1}\rangle$ 中取 $M=\langle r\rangle$、$N=\langle r^2,s\rangle$，算它们的交换子和允许的最小 $K$。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 在 $S_3$ 中比较 $[A_3,A_3]$ 与 $[S_3,A_3]$。为什么知道 $A_3$ 自身交换，还不够证明它与整个 $S_3$ 的项方向相容？

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 对满群同态 $f:G\to H$，证明 $f([M,N])=[f(M),f(N)]$。项条件模 $f(K)$ 成立何时可推出原来的模 $K$ 条件？给出不满足你的假设时的反例。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
