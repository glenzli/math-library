# 第十章　无限分配格的分离与 Priestley 对偶

给一个集合 $A$，问“指定的点在不在 $A$ 里”，就能用两个答案算出并集与交集的答案。对一个没有预先写成集合族的分配格，可以反过来做：把所有能正确处理并、交的二值判断收集起来，把它们当作点。关键有两步：先证明有足够多的点分开格元素，再说明点集上的哪些子集确实来自格元素。

先修第七章的理想、素滤子。有限格中“每个理想都有最大元”的论证不能直接移到无限格；本章用 Zorn 引理建立分离，用紧性完成表示。

## 10.1　不相交的两侧可以同时保留

仍记 $\mathbf 2=\{0<1\}$。对任意有界分配格 $L$，把定义 7.1、7.3 中的条件原样用作理想、滤子和素性定义，不要求集合有限。命题 7.4 的证明只动用了两界和二元运算，所以素滤子仍恰是有界格同态 $h:L\to\mathbf 2$ 的取 $1$ 集。

**定理 10.1（素滤子分离）。** 设 $L$ 为有界分配格，理想 $I$ 和滤子 $F$ 不相交。存在互为补集的素理想 $M$ 与素滤子 $G$，使 $I\subseteq M$ 且 $F\subseteq G$。特别地，
$$
a\nleq b \quad\Longleftrightarrow\quad
\text{存在素滤子 }G\text{ 含 }a\text{ 而不含 }b.
$$

**证明。** 在包含 $I$ 且不交于 $F$ 的理想中，按包含关系取极大元 $M$。Zorn 引理可用：任一非空包含链的并集仍是理想，因为两个并项同时落入链中的某一项；这个并集仍避开 $F$。空链以 $I$ 为上界。由于 $1\in F$，$M$ 为真理想。

若 $x,y\notin M$，含 $M$ 与 $x$ 的最小理想为
$$
M_x=\{z\in L:\ \text{存在 }m\in M,\ z\le m\vee x\}.
$$
它下闭，且两个见证 $m,n$ 取并后仍在 $M$，故该集合也对并封闭。它包含 $M$ 与 $x$（取 $m=0$ 可见 $x$ 在内），而任何包含两者的理想都必须包含右式中的每个 $z$。同理可得 $M_y$。这两个理想都严格包含 $M$，故都与 $F$ 相交。取 $f_x,f_y\in F$ 和 $m_x,m_y\in M$，使 $f_x\le m_x\vee x$、$f_y\le m_y\vee y$。如果 $x\wedge y\in M$，分配律给出
$$
f_x\wedge f_y\le (m_x\vee x)\wedge(m_y\vee y)
\le m_x\vee m_y\vee(x\wedge y)\in M,
$$
于是 $f_x\wedge f_y$ 同时落在 $M$ 和 $F$，矛盾。因此 $x,y\notin M$ 蕴含 $x\wedge y\notin M$，恰是素理想条件。取 $G=L\setminus M$ 即可。最后 $\uparrow a$ 与 $\downarrow b$ 不相交恰当 $a\nleq b$；若 $a\le b$，任何含 $a$ 的滤子都含 $b$，得到逆向。$\square$

## 10.2　哪些点集能成为格元素

**定义 10.2（谱及其拓扑）。** 令 $X_L$ 为 $L$ 的素滤子全体，按包含关系排序。写
$$
\widehat a=\{P\in X_L:a\in P\},
$$
以 $\widehat a$ 及其补集为开集子基。每个 $\widehat a$ 都是既开又闭的上闭集，后文简称**闭开上集**。对带偏序的拓扑空间 $X$，记闭开上集格为 $\operatorname{CU}(X)$，其序与运算由集合包含、并、交给出。

把 $X_L$ 看成 $\mathbf 2^L$ 中的有界格同态集，给 $\mathbf 2$ 离散拓扑。上述拓扑就是乘积拓扑的限制。保持 $0,1$ 的条件各只看一个坐标；例如保持交只看 $a,b,a\wedge b$ 三个坐标。每个这样的条件都给出闭集（事实上也是开集），同态集是所有这些闭集的交。离散二点空间紧，Tychonoff 定理给出乘积紧，所以 $X_L$ 紧且 Hausdorff。若 $P\nsubseteq Q$，取 $a\in P\setminus Q$，则 $P\in\widehat a$ 而 $Q\notin\widehat a$。

**定理 10.3（Priestley 表示）。** 对任意有界分配格 $L$，映射 $a\mapsto\widehat a$ 把 $L$ 同构到 $\operatorname{CU}(X_L)$。

**证明。** 同态条件逐点给出 $\widehat{a\wedge b}=\widehat a\cap\widehat b$、$\widehat{a\vee b}=\widehat a\cup\widehat b$，以及 $\widehat 0=\varnothing,\widehat 1=X_L$。定理 10.1 保证反映序：若 $\widehat a\subseteq\widehat b$，就不可能有 $a\nleq b$。

取闭开上集 $U\subseteq X_L$。固定 $P\in U$，对任意 $Q\notin U$ 都有 $P\nsubseteq Q$，因为 $U$ 上闭。因此所有 $\widehat a$（其中 $a\in P$）的补集覆盖 $X_L\setminus U$。这个被覆盖集合闭且紧，从覆盖中取有限部分，令 $b$ 为这些坐标的交，则 $P\in\widehat b\subseteq U$。若 $X_L\setminus U$ 为空，可以取空交 $b=1$。现在这样的 $\widehat b$ 覆盖 $U$；$U$ 也紧，再取有限部分，得 $U=\widehat c$，其中 $c$ 是所取的有限并。$U$ 为空时取 $c=0$。$\square$

**例题 10.4（无限链的额外点）。** 令 $L=\{d_0<d_1<\cdots<d_\infty\}$。求其谱和闭开上集；说明为何不能用“全部上集”代替“闭开上集”。

**解。** 这是良序链，每个素滤子非空，故有最小元；每个非底元 $d_n$（允许 $n=\infty$）给出一个真主滤子 $P_n=\uparrow d_n$，它是素的，因为两项的并就是较大的那一项。除此无别。$P_\infty$ 最小，有限标号的次序反转：$P_j\subseteq P_i$ 恰当 $i\le j$。对有限 $k$，$\widehat{d_k}=\{P_1,\ldots,P_k\}$，故 $P_k$ 是孤立点。$P_\infty$ 的邻域必须包含某个 $\widehat{d_k}$ 的补集（有限多个这类限制只需取最大 $k$）。所以所有有限标号的点组成一个上集，却不是闭集：$P_\infty$ 在其闭包中。闭开上集恰是有限首段和整个 $X_L$；无限上集若不含 $P_\infty$，就必须含全部有限标号而不闭。这个例子也区分了有限并与任意并：集合并 $\bigcup_{k<\infty}\widehat{d_k}$ 不等于 $\widehat{d_\infty}$。

## 10.3　从空间恢复点，从同态反向取点

**定义 10.5（Priestley 空间）。** 一个紧 Hausdorff 空间 $X$ 带偏序，若每当 $x\nleq y$ 时，存在闭开上集含 $x$ 而不含 $y$，就称为 Priestley 空间。允许空空间。其态射是连续保序映射。

**定理 10.6（点的恢复与反向映射）。** 若 $X$ 是 Priestley 空间，则
$$
e_X:X\longrightarrow X_{\operatorname{CU}(X)},\qquad
e_X(x)=\{U\in\operatorname{CU}(X):x\in U\}
$$
是同胚且是序同构。若 $h:L\to M$ 保持两界、二元并与交，则 $X_h:X_M\to X_L$、$P\mapsto h^{-1}(P)$ 连续保序；若 $g:X\to Y$ 连续保序，则 $U\mapsto g^{-1}(U)$ 是 $\operatorname{CU}(Y)\to\operatorname{CU}(X)$ 的有界格同态。这些构造在表示同构下互逆，故给出反向对偶。

**证明。** 每个 $e_X(x)$ 是点取值的取 $1$ 集。映射保序；若 $x\nleq y$，空间的分离条件给出一个属于 $e_X(x)$ 而不属于 $e_X(y)$ 的闭开上集，所以它反映序，特别是单射。它连续，因为 $e_X^{-1}(\widehat U)=U$，取补集亦然。

对任一素滤子 $P$，考虑闭集族
$$
\{U:U\in P\}\ \cup\
\{X\setminus V:V\in\operatorname{CU}(X)\setminus P\}.
$$
任意有限部分有非空交：若该交为空，则所取的有限个 $U$ 的交，被所取的有限个 $V$ 的并包含。前一集合在 $P$ 中（空交取 $X$），后一集合不在 $P$ 中（空并取 $\varnothing$；非空并用素性），与上闭性矛盾。由紧性，整个族有公共点 $x$，而 $e_X(x)=P$。紧空间到 Hausdorff 空间的连续双射是同胚。

同态 $h$ 的反像为素滤子是因为复合 $M\to\mathbf 2$ 的二值判断仍是同态。它显然保序，且 $X_h^{-1}(\widehat a)=\widehat{h(a)}$，所以连续。$g$ 的反像保留闭开性、上闭性、集合并交与两界。在格的一侧，刚才的等式说明双重取反像就是原来的 $h$（用定理 10.3 识别格元素）；在空间的一侧，沿 $g^{-1}$ 拉回 $e_X(x)$ 得到 $e_Y(g(x))$，因为 $x\in g^{-1}(U)$ 当且仅当 $g(x)\in U$。反像把复合次序倒过来，也保留恒等映射。这给出了对象与态射两侧所需的对应。$\square$

一元格的谱为空，空空间只有一个闭开上集，所以退化情形也包含在内。若把有限下闭集格写成点的取值表示，点到素滤子的对应会反转原点序；本章在谱上固定用滤子包含序，因此表示用的是**上集**。定理的原始出处可参阅 [Priestley 的 1970 年论文](https://doi.org/10.1112/blms/2.2.186)。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 令 $Q=\{0,b,c,1\}$ 为菱形偏序，$0<b,c<1$，$b,c$ 不可比。令 $L$ 为 $Q$ 的全部上集所成的格。列出格元素以及全部素滤子，判断这些滤子间的包含关系，并找出分离 $P_1$ 与 $P_b$ 的一个闭开上集，其中 $P_q=\{U\in L:q\in U\}$。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 证明 $X_{L\times M}$ 由 $X_L$ 和 $X_M$ 的不交并给出：两个空间嵌入后都是闭开子空间，不同部分的点不可比。提示：先检查滤子如何判断 $(1_L,0_M)$ 与 $(0_L,1_M)$。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 证明有界分配格 $L$ 是 Boolean 代数当且仅当 $X_L$ 里的任意不同点都不可比。解释空谱对应的情形。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 设 $h:L\to M$ 为有界格同态。证明 $h$ 单射当且仅当 $X_h$ 满射。对单射方向，给定 $L$ 的素滤子 $P$，在 $M$ 中写出由 $h[P]$ 生成的滤子和由 $h[L\setminus P]$ 生成的理想；用它们延拓 $P$。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 证明 $h:L\to M$ 满射当且仅当 $X_h$ 为序嵌入，即保序并反映序。提示：若 $Y\subseteq X_L$ 是闭子空间，沿用原序，证明 $Y$ 的每个闭开上集都是 $X_L$ 某个闭开上集在 $Y$ 上的限制。再给出 $X_h$ 仅为集合双射而 $h$ 不满射的例子。

</div>
