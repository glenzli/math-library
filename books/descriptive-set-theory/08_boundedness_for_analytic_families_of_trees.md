# 第八章　同一解析树族，能否用同一轮次剪空

第七章允许剪叶经过任意可数轮次，并给出了根秩任意大的良基树。可是如果一批树由同一个闭关系选出，并且保证选出来的每棵树都没有无限分支，情况就不同了：这批树可以用同一个可数序数控制。关键不在计算某棵树的秩，而在把这批树装进一棵新的可数树；新树的一个节点同时记录树的代码、证人的前缀，以及正在尝试延伸的分支。三个记录同时延伸，才不会把不同树中的片段误拼成一条分支。

## 8.1 先把树内的比较和树族的描述分开

记 $X=\mathbb N^{\mathbb N}$，$\mathsf{Tr}$ 是用逐节点成员资格编码的树空间，沿用第七章的空串 $o$、根秩 $\rho_T(o)$ 和剪叶算子 $D$。 空树也允许出现，谈根秩时只取非空树。记 $b(T)\in 2^{\mathbb N}$ 为树 $T$ 的代码；一开始固定对所有有限自然数串的枚举。代码的第 $m$ 位只判定第 $m$ 个有限串是否是成员，不要求枚举按层次进行。

**引理 8.1（逐边映射不降低可容纳的秩）。** 设 $T,S$ 是良基树，映射 $h:T\to S$ 将每条父子边送到一条父子边。则 $\rho_T(t)\le\rho_S(h(t))$ 对每个 $t\in T$ 成立。若 $h$ 将根送到根，根秩亦可比较。这里不要求映射在同一层单射。

**证明。** 对 $\rho_T(t)$ 作超限归纳。子节点 $t'$ 的秩严格小于 $\rho_T(t)$；由归纳假设和 (7.1)，
$$
\rho_T(t)=\sup_{t'\text{ 为 }t\text{ 的子节点}}(\rho_T(t')+1)
\le\sup_{t'\text{ 为 }t\text{ 的子节点}}(\rho_S(h(t'))+1)
\le\rho_S(h(t)).
$$
叶子时第一项的空上确界为零，仍成立。

**例 8.2（紧树族可以先取并集）。** 若 $\mathcal K\subseteq\mathsf{WF}$ 紧，则 $S=\bigcup_{T\in\mathcal K}T$ 是一棵良基树。事实上，若 $x$ 的每个前缀都在 $S$，集合 $\{T\in\mathcal K:x\upharpoonright n\in T\}$ 就是一列非空、递减的相对闭集。紧性给一个共同成员，这棵树便包含 $x$ 的所有前缀，矛盾。因此非空成员的根秩均不超过 $S$ 的根秩，或在全为空时无需比较。这个办法不能直接推广到一般解析族：全部有限零链的并集包含全零的无限分支，尽管这族树的每个成员都良基。

## 8.2 三份记录必须一起延伸

**定理 8.3（解析良基树族的有界性）。** 若 $\mathcal A\subseteq\mathsf{Tr}$ 是解析集，且 $\mathcal A\subseteq\mathsf{WF}$，则存在可数序数 $\theta$，使每个 $T\in\mathcal A$ 都有 $D^\theta(T)=\varnothing$。特别地，非空成员的根秩都严格小于 $\theta$。

**证明。** 若 $\mathcal A$ 没有非空成员，取 $\theta=0$。否则选闭关系 $F\subseteq\mathsf{Tr}\times X$，投影为 $\mathcal A$。在可数字母表 $\{0,1\}\times\mathbb N\times\mathbb N$ 上定义树 $S$。把长为 $n$ 的节点写成 $(u,v,t)$，三个有限串均长 $n$，规定
$$
(u,v,t)\in S
\quad\Longleftrightarrow\quad
\exists(T,y)\in F:\quad
u=b(T)\upharpoonright n,\quad v=y\upharpoonright n,\quad t\in T.
\tag{8.1}
$$
同一 $(T,y)$ 也证明截短后的记录属于 $S$，故这是树。它有根，因为 $\mathcal A$ 中有非空树。

假设 $S$ 有无限分支 $(b,y,x)$。对每个正整数 $n$，按 (8.1) 取一个 $(T_n,y_n)\in F$，代码和见证分别与 $b,y$ 的前 $n$ 位一致，且 $x\upharpoonright n\in T_n$。这些前缀条件使 $b(T_n)\to b$、$y_n\to y$；$\mathsf{Tr}$ 在代码空间中闭，所以 $b=b(T)$ 对某棵树 $T$ 成立。由 $F$ 的闭性有 $(T,y)\in F$。固定任意 $m$：当 $n\ge m$ 时，$x\upharpoonright m\in T_n$；而对这个固定有限串，成员资格在取极限时最终一致。于是 $x\upharpoonright m\in T$ 对每个 $m$ 成立，$T$ 非良基，与 $T\in\mathcal A$ 矛盾。这里不要求代码前 $n$ 位恰好包含分支的前 $n$ 个节点；只需要每个固定节点终会被读到。

因此 $S$ 良基。任取非空树 $T\in\mathcal A$，固定一个见证 $y$ 使 $(T,y)\in F$。对长度为 $n$ 的 $t\in T$，送到 $(b(T)\upharpoonright n,y\upharpoonright n,t)$。这是保持根和父子边的映射。由引理 8.1，
$$
\rho_T(o)\le\rho_S(o)<\rho_S(o)+1<\omega_1.
$$
最后两项可数是因为字母表可数，可以固定编号把 $S$ 视作第七章的自然数树。取 $\theta=\rho_S(o)+1$，根被删时整棵树已空，空树也满足要求。

**例 8.4（有限零链，为什么证人不能丢）。** 令 $T_m$ 只含 $o$ 及长度至多 $m$ 的全零串。以闭关系
$$
F=\{(T_m,y):m\in\mathbb N,\ y(0)=m\}
$$
见证 $\{T_m:m\in\mathbb N\}$ 的解析性：若一列这样的对收敛，第二坐标的第一位最终固定，第一坐标也必须在同一棵树上。取并集会得到全零的无限分支，但在 (8.1) 中，第一级就写下了 $m$；此后的分支记录不能超过长度 $m$。每个第一级节点若对应 $m\ge1$，都有延伸到长度 $m$ 的路径，且再不能延伸。故这样的节点秩是 $m-1$，根秩是 $\sup_{m\ge1}m=\omega$。这里树族的秩无有限统一上界，但统一剪空阶段可以取 $\omega$；定理的通用取法 $\rho_S(o)+1=\omega+1$ 是安全上界，不一定最早。

## 8.3 有界的是解析族，不是良基树空间

第七章已构造任意可数根秩的良基树。因此若 $\mathsf{WF}$ 本身解析，定理 8.3 给出的统一可数界就会与这些例子矛盾。于是 $\mathsf{WF}$ 不解析；而第七章已知它余解析。这是一个独立于通用解析集对角论证的解释：要一次包含全部良基秩，没有一个解析族足够大。

反过来，每个解析 $\mathcal A\subseteq\mathsf{WF}$ 都包含在某个 Borel 的 $\{T:D^\theta(T)=\varnothing\}$ 中，这是定理 8.3 和命题 7.5 的直接组合。这个 Borel 上包络并不使 $\mathcal A$ 自动变成 Borel：习题 8.5 连只在秩一的树中选取，也能选出一个解析非 Borel 集。关于更一般的良基关系有界定理，见 [Kechris，《经典描述集合论》第 31 节](https://link.springer.com/book/10.1007/978-1-4612-4190-4)；本章证明的是树空间上的情形。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 引理 8.1 中，若对每个 $t\in T$，$h(t)$ 的每个子节点都是 $t$ 的某个子节点的像，证明两边的节点秩相等。举一个这样的映射并非单射的有限例子。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 令 $K_m$ 由长度 $m+1$ 的串 $(m,0,\ldots,0)$ 及其全部前缀组成。证明 $\{K_m:m\in\mathbb N\}\cup\{\{o\}\}$ 是紧树族，求它的并集树的根秩，并确定这族树第一次同时剪空的轮次。注意各成员逐节点趋于只含根的树，不代表秩趋于根树的秩。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 对一列非空良基树 $T_m$，构造新树 $S=\{o\}\cup\bigcup_m\{(m)^\frown t:t\in T_m\}$。证明它良基并算出根秩。分别取每棵 $T_m$ 的根秩为 $\omega$、和第 $m$ 棵的根秩为 $m$，求两个新树的根秩。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 设 $A\subseteq X$ 解析，$T:X\to\mathsf{Tr}$ 是 Borel 可测映射，且 $T(x)$ 对 $x\in A$ 都良基。证明可以用同一轮次剪空所有这些 $T(x)$。若只知道每棵被选树良基，却对参数集不加任何描述条件，结论如何？给出反例。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 固定一个自然数对的编号 $\langle m,n\rangle$。令
$$
H(x)=\{o,(0)\}\cup\{(\langle m,x(m)\rangle+1):m\in\mathbb N\},\qquad x\in X,
$$
括号表示长度为一的串。证明 $H$ 连续且单射，像中的树均有根秩一；用第三章的解析非 Borel 集构造一个全由这种树组成的解析非 Borel 族。

</div>
