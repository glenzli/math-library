# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** $u,v$ 首次在坐标 $2$ 不同，$u,w$ 和 $v,w$ 都首次在坐标 $1$ 不同。由定义 1.1，
$$
d(u,v)=\tfrac14,\qquad d(u,w)=d(v,w)=\tfrac12.
$$
因为非零距离只取 $2^{-j}$，所以 $d(u,x)<1/4$ 等价于 $d(u,x)\le 1/8$。由命题 1.2，这要求前 $3$ 项相同。非严格不等式 $d(u,x)\le 1/4$ 则只要求前 $2$ 项相同。故
$$
B(u,1/4)=[\langle 2,0,1\rangle],\qquad
\{x\in X:d(u,x)\le 1/4\}=[\langle 2,0\rangle].
$$
$v$ 只属于右边的柱集，$w$ 两个都不属于。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** $b_m$ 与 $\mathbf 0$ 首次在坐标 $m$ 不同，因此按定义 1.1，$d(b_m,\mathbf 0)=2^{-m}\to0$。固定 $n$ 后，只有 $m=n$ 时 $b_m(n)$ 非零，所以从 $m=n+1$ 起恒为零。没有对所有坐标都适用的起点：若取起点 $M$，在 $m=M$ 时仍有 $b_M(M)=M+1\ne0$。

任一收敛到 $x$ 的子列最终都应与 $x$ 的距离小于 $1$。由定义 1.1，第一项不同就会使距离等于 $1$，所以该子列最终必须具有相同的第一项 $x(0)$。但 $(a_m)$ 中不同项的第一项各不相同，任何子列也如此，故没有收敛子列。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 充要条件是：对每个满足 $2n<|s|$ 的 $n\in\mathbb N$，都有 $s(2n)=0$。如果有一个已经固定的偶数坐标不为零，任何续写都不在 $P$ 中；如果已固定的偶数坐标都为零，在 $s$ 后补零便得到 $[s]\cap P$ 的一个点。

若 $x\notin P$，取 $x(2n)\ne0$ 的坐标，则 $[x\upharpoonright(2n+1)]$ 完全落在 $X\setminus P$ 中。由命题 1.5，$X\setminus P$ 开，所以 $P$ 闭。对任意 $s$，又可在尚未固定的偶数坐标 $2|s|$ 填一个 $1$，得到 $[s]$ 中不属于 $P$ 的点。因此 $X\setminus P$ 稠密，且没有柱集包含于 $P$。由于 $\mathbf 0\in P$，由命题 1.5 知 $P$ 不开，故 $X\setminus P$ 不闭。最后，$[\langle 1\rangle]$ 与 $P$ 不交，故 $P$ 不稠密。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 对任意 $x\in X$，有
$$
\{x\}=\bigcap_{k\in\mathbb N}[x\upharpoonright k].
$$
因为一个序列若与 $x$ 的每个有限前缀都相同，就在每个坐标上都与 $x$ 相同。由命题 1.5，右侧是闭集的交，因而闭，也是开集的可数交。所以单点集既闭又是 $G_\delta$ 集。每个柱集至少有两种不同的续写，例如在下一坐标分别填 $0$ 和 $1$ 后再补零。因此每个柱集都与 $X\setminus\{x\}$ 相交，这个单点补集稠密且开。

若 $A$ 非空，将 $A$ 列为 $\{x_j:j\in\mathbb N\}$，有限时允许重复。则 $A$ 是单点闭集的可数并，$X\setminus A$ 是稠密开集 $X\setminus\{x_j\}$ 的可数交。由定义 1.11 和命题 1.9，这分别给出了 $F_\sigma$ 性质和稠密的 $G_\delta$ 性质。若 $A=\varnothing$，把空集重复取并，把 $X$ 重复取交，即得同样结论。

若 $A$ 稠密且也是 $G_\delta$ 集，则它的开集交表示中，每一项都包含 $A$，从而都稠密。将这列开集与 $X\setminus A$ 的稠密开集交表示交错排列，由命题 1.9 可得 $A\cap(X\setminus A)$ 稠密，与交集为空矛盾。单点集便是不能省去稠密假设的例子：它已经证为 $G_\delta$ 集，但 $\{x\}$ 与 $[\langle x(0)+1\rangle]$ 不交。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 先证明第三层的两种表示。若 $C$ 既开又闭，则 $C$ 与 $F_\sigma$ 集的交仍是 $F_\sigma$ 集：把 $C$ 分配到可数并的每一项，与每个闭集相交仍闭。$C$ 与 $G_\delta$ 集的交仍是 $G_\delta$ 集：把开集 $C$ 加入原来的可数交即可。由命题 1.5，$C_0,C_1$ 既开又闭；$X\setminus(C_0\cup C_1)$ 也既开又闭，因为它和它的补集都可写成首项柱集的并。又有
$$
X\setminus E
=(C_0\cap(X\setminus D))\cup(C_1\cap D)\cup\bigl(X\setminus(C_0\cup C_1)\bigr).
$$
由例题 1.13，$D$ 是 $F_\sigma$ 集，$X\setminus D$ 是 $G_\delta$ 集。故 $E$ 和 $X\setminus E$ 的并式里，每一项或者是 $F_\sigma$ 集，或者是 $G_\delta$ 集；最后一个既开又闭的项也可重复取交，写成 $G_\delta$ 集。由命题 1.12，这些项都在 $\Sigma^0_3(X)$ 中。有限个 $\Sigma^0_3(X)$ 集的并仍是 $\Sigma^0_3(X)$ 集，因为把各自的 $\Pi^0_2(X)$ 项交错排成一列即可。于是 $E$ 及其补集都属于 $\Sigma^0_3(X)$，故 $E\in\Delta^0_3(X)$。

接下来，对 $a\in\mathbb N$ 定义 $p_a:X\to X$，使 $p_a(x)(0)=a$，$p_a(x)(n+1)=x(n)$。空串柱集的原像是 $X$。若 $s$ 非空且首项不是 $a$，则 $p_a^{-1}([s])=\varnothing$；若首项是 $a$，原像就是删去 $s$ 首项后所得的柱集。由命题 1.5，任意开集是柱集的并，所以开集的原像是开集。原像与取补、取并、取交交换，故闭集的原像是闭集，$F_\sigma$ 集和 $G_\delta$ 集的原像也各自保留这两种性质。

在开头添一项不会改变一个序列是否最终为零。因此 $p_0^{-1}(E)=D$，而 $p_1^{-1}(E)=X\setminus D$。若 $E$ 是 $G_\delta$ 集，第一个原像说明 $D$ 是 $G_\delta$ 集；若 $E$ 是 $F_\sigma$ 集，第二个原像说明 $X\setminus D$ 是 $F_\sigma$ 集。两者都与例题 1.13 矛盾，所以 $E$ 不属于第二层的任一类。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 至多有一个 $1$ 的二元串取前缀后仍有这个性质。$0^j{}^\frown\langle2\rangle$ 的所有真前缀只含零，因此也已在树中。额外的串 $0^j{}^\frown2$ 没有任何后继，所以分支不会遇见它。剩下的二元串恰给出
$$
[T]=\{x\in\{0,1\}^{\mathbb N}:\text{至多一项为 }1\}.
$$
若一条序列出现两个 $1$，固定到第二个 $1$ 的前缀就可排除；若至多出现一次，每个前缀都合法。任意至多一个 $1$ 的二元串都可在末尾补零，从而延成该集合的一条分支。因此其前缀树是原树中不带 $2$ 的那部分。该树至多二叉，由定理 2.5，分支集紧。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 对每个 $n\ge0$，
$$
T^{(n)}=\{\langle\rangle\}\cup
\{\langle m\rangle^\frown 0^k:k+n\le m,\ k,m\in\mathbb N\}.
$$
$n=0$ 时是原定义。非根节点 $\langle m\rangle^\frown0^k$ 只有一个可能的直接后继，即把 $k$ 加 $1$；该后继在第 $n$ 轮后仍在，恰好要求 $k+1+n\le m$。根节点在每个有限阶段都有后继，例如在第 $n$ 阶段可取 $m=n$ 作为第一项，所以根在下一阶段也保留。这完成归纳。任一非根节点在 $n>m-k$ 时都被删去，故所有有限阶段的交只含根。原树的任何假设分支从第一项 $m$ 出发至多再填 $m$ 个零，故没有无限分支。这个例子也表明，即使已进行任意多轮有限削叶，存下来的根仍可能没有实际分支。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** $K_a$ 外的点在某个坐标违反上界，固定该坐标及之前的项就排除其柱集，所以 $K_a$ 闭。其前缀树在第 $n$ 层有 $\prod_{i<n}(a(i)+1)$ 个节点；每个满足前 $n$ 项约束的串可在末尾补零，故都被计入。定理 2.5 给出紧性。

若 $K\subseteq X$ 紧，固定 $i$，所有 $\{x\in X:x(i)=j\}$（$j\in\mathbb N$）构成开覆盖。这些集合两两不交，有限子覆盖意味着 $K$ 在第 $i$ 项只能取有限多个值。令 $a(i)$ 为这些值与 $0$ 的最大值，连 $K=\varnothing$ 也给出定义，则 $K\subseteq K_a$。

若 $X=\bigcup_m K^{(m)}$ 且每个 $K^{(m)}$ 紧，取上面得到的 $a^{(m)}$ 使 $K^{(m)}\subseteq K_{a^{(m)}}$。令 $x(m)=a^{(m)}(m)+1$。这样 $x$ 在第 $m$ 项不符合第 $m$ 个盒子的约束，对每个 $m$ 都不在 $K^{(m)}$，矛盾。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 若 $(x,y)\in[S]$，取 $t=y\upharpoonright n$ 即得每个有限见证。反过来，用
$$
T_x=\{t:(x\upharpoonright |t|,t)\in S\}.
$$
它是树，因为 $S$ 对同步取前缀封闭。每个长为 $n$ 的节点的下一项至多为 $x(n)$，后继有限；题设的各层有限见证正给出任意深的节点。引理 2.4 得到一条分支 $y$，使 $(x,y)\in[S]$。若一个 $x$ 不在投影中，必有某个长度 $n$ 没有有限见证。在 $[x\upharpoonright n]$ 内该层的第一坐标前缀都一样，仍没有见证，所以投影的补集开。

在具体约束下，任何无限见证都满足
$$
y(i)\ge\sum_{j<i}x(j)
$$
（从 $y(0)\ge0$ 归纳），而 $y(i)\le x(i)$，故必要条件为 $x(i)\ge\sum_{j<i}x(j)$ 对每个 $i$ 成立。若此条件成立，就令 $y(i)=\sum_{j<i}x(j)$，其中空和为零。这个选择同时满足上界与增长条件，所以也是充分的。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 如果 $y=r(x)$，幂等关系给 $r(y)=r(r(x))=r(x)=y$；若 $r(y)=y$，则直接有 $y\in r(X)$。因而像正是所有不动点的集合。若 $y$ 不是不动点，取一个坐标 $i$ 使 $y(i)\ne r(y)(i)$。固定 $y(i)$ 给出一个开邻域，连续性再给出一个使 $r(\cdot)(i)$ 仍等于 $r(y)(i)$ 的开邻域；两者的交不含不动点。因此像的补集开。结合定理 2.6，$X$ 的非空子集能成为这种连续回缩像，当且仅当它是闭集。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 对每个 $m$，「有一个 $i\ge m$ 使 $x(i)=1$」定义开集，所以
$$
E=\bigcap_{m\in\mathbb N}\bigcup_{i\ge m}\{x:x(i)=1\}
$$
是 $G_\delta$ 集。对 $E$ 的闭见证关系取
$$
C=\{(x,y):\forall j,\ y(j)<y(j+1)\ \text{且}\ x(y(j))=1\}.
$$
任一违例只涉及 $y$ 的一两个坐标和 $x$ 的一个坐标，故补集开。若 $x\in E$，可依次选择大于上一个坐标的最小合格坐标，得到 $y$；若已有 $y$，其严格递增保证出现无穷多个合格坐标。对补集用
$$
C'=\{(x,y):\forall i\ge y(0),\ x(i)\ne1\}.
$$
违例由 $y(0)$ 与某一个 $x(i)$ 见证，故同样闭。若不再有 $1$ 的起点为 $m$，取任意第一项为 $m$ 的 $y$；反之有此 $y$，就只能在它指定的起点之前出现 $1$。故两投影分别为 $E$ 与其补集。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 第一种情形组成的集合 $\{\mathbf0\}\times[\langle0\rangle]$ 闭。第二种情形既开又闭：固定 $y(0)=0$ 时全不满足；固定 $y(0)=k+1$ 时再检查 $x(k)>0$，其真值由一个坐标确定，故满足和不满足都能用开邻域见证。两种情形的并于是闭。给 $\mathbf0$ 取首项为 $0$ 的见证，给任意非零 $x$ 取 $k$ 使 $x(k)>0$ 并令 $y(0)=k+1$，所以投影为 $X$。

若 $s$ 连续且总能作证，$s(\mathbf0)(0)$ 必为 $0$。记 $x_m$ 在第 $m$ 项为 $1$、其他项为 $0$，则 $x_m\to\mathbf0$，因为任意固定前缀最终是全零。但非零 $x_m$ 唯一可能的见证首项为 $m+1$，故 $s(x_m)$ 永不落在开邻域 $[\langle0\rangle]$ 中，与 $s(x_m)\to s(\mathbf0)$ 矛盾。故不存在这样的连续选择。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 令 $W_{i,j}=\{y\in X:y(i)=j\}$，它既开又闭。图像为
$$
G_f=\bigcap_{i\in\mathbb N}\bigcup_{j\in\mathbb N}\bigl(f^{-1}(W_{i,j})\times W_{i,j}\bigr).
$$
若 $(x,y)$ 属于右侧，则每个 $i$ 都有某个 $j$ 同时等于 $f(x)(i)$ 与 $y(i)$，故 $f(x)=y$；反之直接代入。$f^{-1}(W_{i,j})$ 是 Borel 集，矩形也是 Borel 集，因为它是两个坐标投影的相应原像的交。连续原像保 Borel 的理由是原像对取补和可数并可交换，且连续原像保开。按 Borel 的封闭性，$G_f$ 为 Borel 集。

集合 $A\times X$ 是解析集 $A$ 的连续原像；$G_f$ 按推论 3.3 也是解析集。二者的交解析，再取第二坐标投影即为 $f(A)$。交换两坐标是同胚，故命题 3.2 的第一坐标投影结论也适用于这里。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 假设 $B$ 是这样的 Borel 集，令 $E=\{x:(x,x)\notin B\}$。补集与连续原像都保 Borel（原像对补和可数并可交换），故 $E$ 是 Borel 集。按假设取 $p$ 使 $E=B_p$。由对角定义，$p\in E$ 当且仅当 $(p,p)\notin B$，也就是 $p\notin B_p=E$，矛盾。这与定理 3.7 使用的是同一个对角机制；此题额外假设表本身是 Borel，从而使反对角也留在同一类内。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 一个序列不是树代码，或者某个坐标不是 $0,1$，或者给一个串写了 $1$、却给它的某个前缀写了 $0$。两类违例都可由有限个坐标见证，所以 $\mathrm{Tr}$ 闭。关系
$$
H=\{(p,y)\in\mathrm{Tr}\times X:\forall n,\ p(e_0(y\upharpoonright n))=1\}
$$
在 $X\times X$ 中闭：先要求 $p\in\mathrm{Tr}$，再排除由有限前缀与一个代码位见证的违例。其投影正是 $\mathrm{IF}$，故 $\mathrm{IF}$ 解析。

对任意解析 $A=\pi_X(C)$，取闭关系 $C$ 的配对前缀树 $S$。定义
$$
\varphi(x)(e_0(t))=
\begin{cases}
1,& (x\upharpoonright |t|,t)\in S,\\
0,& \text{否则}.
\end{cases}
$$
同步取前缀的封闭性保证这是树代码；每个输出坐标只依赖 $x$ 的有限前缀，故映入 $X$ 连续，也作为映入子空间 $\mathrm{Tr}$ 的映射连续。它编码的树有一条分支 $y$，当且仅当 $(x,y)\in[S]=C$，所以 $A=\varphi^{-1}(\mathrm{IF})$。若 $\mathrm{IF}$ 是 $\mathrm{Tr}$ 中的相对 Borel 集，连续原像会使每个解析 $A$ 都是 Borel 集，与定理 3.7 矛盾。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 取每对的 $F_\sigma$ 分离集 $H_{ij}$。它们都属于 $\Sigma^0_2(X)$。于是对固定 $i$，$\bigcap_j H_{ij}$ 的补集是可数个 $\Pi^0_2(X)$ 集的并，属于 $\Sigma^0_3(X)$；故该交属于 $\Pi^0_3(X)$。引理 4.2 构造的 $\bigcup_i\bigcap_j H_{ij}$ 因此属于 $\Sigma^0_4(X)$。

若 $J$ 有限，设 $H_{ij}=\bigcup_{k\in\mathbb N} F_{ijk}$，其中每个 $F_{ijk}$ 闭。分配交与并得
$$
\bigcap_{j\in J} H_{ij}
=\bigcup_{(k_j)_{j\in J}\in\mathbb N^J}\ \bigcap_{j\in J} F_{ij k_j}.
$$
有限个可数集的积至多可数，右边为可数个闭集的并，故每个这样的交是 $F_\sigma$ 集；再对有限的 $I$ 取并仍是 $F_\sigma$ 集（这一方向其实允许 $I$ 可数）。若 $J$ 为空，交为 $X$，是闭集；若 $I$ 为空，分离集是 $\varnothing$。这只是给出了分离集的层级上界，不排除还存在更低层的分离集。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 对 $a\in\{0,1\}$ 令
$$
A_a=\bigcup_{m\in\mathbb N}\bigcap_{i\ge m}\{x:x(i)=a\}.
$$
固定坐标的条件闭，所以每个 $A_a$ 是 $F_\sigma$ 集。若同一序列在某个起点后全为零，在另一个起点后全为一，取大于等于两个起点的坐标即矛盾，故 $A_0\cap A_1=\varnothing$。任意柱集中的前缀之后都可全填 $a$，所以每个 $A_a$ 都稠密。

包含 $A_0$ 的开集非空，必遇到 $A_1$，不能分离；包含 $A_0$ 的闭集为 $X$，也不能分离。$F_\sigma$ 分离集可取 $H=A_0$。另取 $G=X\setminus A_1$，它是 $G_\delta$ 集且包含 $A_0$。序列 $x(i)=2$（对所有 $i$）既不最终全零，也不最终全一，所以 $x\in G\setminus H$；这说明 $G$ 严格大于 $A_0$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 若所有 $A_n$ 都 Borel，$E$ 是可数并，故 Borel。反过来，设 $E$ Borel，固定 $n$。由不交性，
$$
X\setminus A_n=(X\setminus E)\cup\bigcup_{m\ne n}A_m.
$$
右边每项解析：$X\setminus E$ 为 Borel 集，其余按假设。因此 $X\setminus A_n$ 解析。定理 4.4 可用于 $A_n$，故 $A_n$ Borel。

反例取定理 3.7 的解析而非 Borel 集 $P$。令 $A_0=\{x:x(0)=0,\ \operatorname{tail}(x)\in P\}$，$A_1=[\langle 1\rangle]$，其他 $A_n=\varnothing$。$A_0$ 是解析集：$\operatorname{tail}$ 连续，再与一个开闭柱集相交。它不是 Borel 集，否则连续的添首项映射 $u\mapsto\langle 0\rangle^\frown u$ 将给出 Borel 原像 $P$。这些 $A_n$ 两两不交，并集解析，却至少有 $A_0$ 这一块不是 Borel 集。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 对固定 $s$，$f^{-1}(X\setminus[s])=X\setminus f^{-1}([s])$。定理 4.4 因而说明 $f^{-1}([s])$ 是 Borel 集。任意开集是至多可数个柱集的并，原像保持并，故每个开集的原像都 Borel。这就是 Borel 可测性。

即使只给定所有柱集的原像解析，也有
$$
X\setminus[s]=\bigcup_{\substack{|t|=|s|\\t\ne s}}[t].
$$
因为每个序列恰有一个长度为 $|s|$ 的前缀。这列 $t$ 至多可数，所以补集的原像是解析集的可数并，仍解析。当 $s$ 为空串时，右边为空并，原像为空集。由前半部分再得 $f$ 为 Borel 可测。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 取定理 3.7 的解析但非 Borel 集 $P$，令 $Q=X\setminus P$。$Q$ 是余解析集，且与 $P$ 不交。如果 $H$ 包含 $P$ 且与 $Q$ 不交，则 $H\subseteq X\setminus Q=P$，故 $H=P$，不可能 Borel。可见不能只要求一方解析、另一方余解析。

再把 $P$ 分解为 $(\{x\})_{x\in P}$，把 $Q$ 分解为 $(\{y\})_{y\in Q}$。每一对 $x\in P,\ y\in Q$ 都可由闭集 $\{x\}$ 分离，因为 $x\ne y$ 且单点集闭；但总体仍是上述不可分离的 $P,Q$。这说明任意指标集版本的引理 4.2 不成立。这里两族确实都不可数，否则某一方为可数个单点闭集的并，成为 Borel 集，其补集也会是 Borel 集。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 一个输出 $y$ 必须每个坐标都是偶数，而且有无穷多个坐标等于 $2$。反过来，若这两点成立，则 $x(i)=y(i)/2$ 定义了 $D$ 中的输入，并且 $f(x)=y$。所以
$$
f(D)=
\left(\bigcap_i\{y:y(i)\in 2\mathbb N\}\right)
\cap
\left(\bigcap_m\bigcup_{i\ge m}\{y:y(i)=2\}\right).
$$
第一组括号中的每个因子是固定坐标取偶数的开集，第二组括号中的每个因子是开集的并，故整体是 $G_\delta$ 集。上述逐项除以二的逆连续，因为输出前缀只需读输入的同样长的前缀。

在全空间令 $g(y)(i)=\lfloor y(i)/2\rfloor$。若 $y(i)=3$ 对所有 $i$ 成立，则 $g(y)$ 全为 $1$，属于 $D$，但 $y$ 不在 $f(D)$ 中。只有同时要求 $g(y)\in D$ 且 $f(g(y))=y$，才保证它真是一个原像；在本例，等式恰好检查每项为偶数。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 对每个开集 $O\subseteq X$，
$$
h^{-1}(O)=\pi_1\bigl(R\cap(X\times O)\bigr),\qquad
X\setminus h^{-1}(O)=\pi_1\bigl(R\cap(X\times(X\setminus O))\bigr).
$$
第一个等式来自 $h(x)$ 的定义。第二个等式用到了截面在每一点都存在并且唯一：如果唯一值不在 $O$，它必在补集；反过来能在补集找到值，就不可能又在 $O$ 找到值。两个交集都解析，因为 $R$ 解析、两个乘积是 Borel 集，故解析。由投影封闭性，两边给出的原像及其补集都解析；定理 4.4 说明 $h^{-1}(O)$ Borel。于是 $h$ 为 Borel 映射。

反例令 $P$ 为定理 3.7 的解析非 Borel 集，并取 $R=P\times\{\mathbf 0\}$。$R$ 解析，因为是第一坐标的连续解析原像与闭集 $X\times\{\mathbf 0\}$ 的交。它的截面不是空集就是单点，投影域却是 $P$，不是 Borel 集。这不与推论 5.4 矛盾，因为后者要求 $R$ 本身 Borel。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** $T^2$ 是恒等映射，所以 $T$ 为双射且 $T^{-1}=T$（作为逆映射）。给定开集 $O$，它的原像由 $O\setminus\{\mathbf0,\mathbf1\}$ 加上至多两个单点得到：$\mathbf0$ 加回当且仅当 $\mathbf1\in O$，$\mathbf1$ 加回当且仅当 $\mathbf0\in O$。单点闭且 Borel 集对差和有限并封闭，故两个方向都 Borel 可测。

在 $\mathbf0,\mathbf1$ 以外，开集 $X\setminus\{\mathbf0,\mathbf1\}$ 是一个 $T$ 保持恒等的邻域，所以 $T$ 在这些点连续。令 $u_m$ 仅第 $m$ 项为 $1$、其余为零，$v_m$ 仅第 $m$ 项为 $0$、其余为一（$m\ge1$）。它们不等于 $\mathbf0,\mathbf1$，故 $T(u_m)=u_m\to\mathbf0$，$T(v_m)=v_m\to\mathbf1$；但 $T(\mathbf0)=\mathbf1$，$T(\mathbf1)=\mathbf0$。分别看第一坐标的柱集就知，这两个极限都不是连续性所要求的，故不连续点恰为 $\mathbf0,\mathbf1$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** $f|_{D_n}$ 是 Borel 映射，因为其任一开集原像只需把 $f$ 的相应原像与 $D_n$ 相交。它在 $D_n$ 上单射，故按定理 5.3，$B_n=f(D_n)$ 是 Borel 集，且存在 Borel 逆 $g_n:B_n\to D_n$。于是 $f(D)=\bigcup_n B_n$ Borel。令
$$
E_n=B_n\setminus\bigcup_{m<n} B_m.
$$
各 $E_n$ 两两不交并覆盖 $f(D)$。对 $y\in E_n$ 定义 $s(y)=g_n(y)$，这就是选取最小编号的分块中的原像；由逆映射定义，$f(s(y))=y$。对 $D$ 中相对开集 $W$，每个 $W\cap D_n$ 是 $D_n$ 中相对开集，因此
$$
s^{-1}(W)=\bigcup_n\bigl(E_n\cap g_n^{-1}(W\cap D_n)\bigr)
$$
在 $f(D)$ 中相对 Borel，因为各 $B_n$ 本来就是 $X$ 中的 Borel 集。故 $s$ 是 Borel 映射。这里得到的是右逆，不是逐点恢复所有原像：若某个 $y$ 有两个不同原像，$s(y)$ 只挑出其中一个。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 令 $P\subseteq X$ 是定理 3.7 给出的解析非 Borel 集。

(a) 取 $D=P$，$f:D\to X$ 为包含映射。它在子空间拓扑下连续（开集 $O$ 的原像为 $O\cap D$）且单射，其像 $P$ 不是 $X$ 中的 Borel 集。像在它自己的子空间里是相对 Borel 集，不是定理 5.3 要求的环境 Borel 性。

(b) 由解析性，取闭集 $C\subseteq X\times X$ 使 $\pi_1(C)=P$。用交错同胚 $\iota:X^3\to X$ 把 $(x,y,z)$ 编成 $w$，使 $w(3i)=x(i)$、$w(3i+1)=y(i)$、$w(3i+2)=z(i)$。取 $D=\iota(C\times X)$，这是闭集。令 $f(w)(i)=w(3i)$，它连续且 $f(D)=P$：属于 $P$ 的 $x$ 有一个 $C$ 中的见证 $y$，任选 $z$ 就能编码；反向则直接由 $D$ 定义。$P$ 非空，因为空集是 Borel 集。固定一个 $(x,y)\in C$，给 $z$ 两个不同取值会产生两个不同的 $w$，但输出都为 $x$，故 $f$ 非单射。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 对 $i\in\{0,1\}$ 和 $N\in\mathbb N$，令 $U_{i,N}=\{x:\exists n\ge N,\ x(n)=i\}$。固定一个坐标为 $i$ 是开条件，所以 $U_{i,N}$ 开。给定任意柱集的前缀 $s$，选 $n\ge\max(N,|s|)$，把尚未指定的第 $n$ 位设为 $i$，得到 $U_{i,N}$ 与该柱集的交点。故每个 $U_{i,N}$ 稠密。题中集合正是 $\bigcap_{i=0,1}\bigcap_N U_{i,N}$，按定理 6.1 为稠密 $G_\delta$。常零序列不在其中，故交集并非全空间。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 任意开区间 $(a,b)$ 可取自然数 $m$ 使 $m(b-a)>1$，于是存在整数 $n$ 严格夹在 $ma$、$mb$ 之间，故 $n/m$ 落在区间内。于是 $\mathbb Q$ 稠密。它又可数，且每个单点在 $\mathbb R$ 中既闭又无内部，所以 $\mathbb Q$ 稀少并且是 $F_\sigma$。若它是 $G_\delta$，写成 $\mathbb Q=\bigcap_j U_j$，则每个 $U_j$ 因包含稠密的 $\mathbb Q$ 而是稠密开集。因此 $\mathbb R\setminus\mathbb Q$ 也稀少，导致 $\mathbb R$ 为两个稀少集之并，与定理 6.1 矛盾。所以 $\mathbb Q$ 不是 $G_\delta$，本身反而就是一个稠密 $F_\sigma$ 的例子。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** $f$ 的两个非平凡开原像是 $\mathbb Q$ 与 $\mathbb R\setminus\mathbb Q$，都 Borel，故 $f$ 是 Borel 映射。每个开区间既含有理点，又含无理点（无理点集是稠密 $G_\delta$，也可把有理点整体平移一个无理数以得到一个稠密无理子集）。因此不论 $f(x)$ 取何值，在 $x$ 的任意邻域都出现另一值，故 $f$ 作为全空间上的映射不连续。令 $G=\mathbb R\setminus\mathbb Q$，它是稠密 $G_\delta$，且 $f|_G$ 恒为零，所以连续。连续性的两种说法差在允许邻近点来自哪里。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 对整数 $j\ge2,N\ge1$，分别取开集
$$
U_{j,N}^-=\bigcup_{m\ge N}\{x:d_m(x)<1/j\},\qquad
U_{j,N}^+=\bigcup_{m\ge N}\{x:d_m(x)>1-1/j\}.
$$
其中每个固定 $m$ 的条件只看有限前缀，故是开条件。对任一二元前缀，补足够多的零可使某个 $m\ge N$ 的平均数小于 $1/j$，补足够多的一可使平均数大于 $1-1/j$；因此两种开集均稠密。所求的集恰为所有这两种开集的交：对每个阈值，要求任意靠后还能看到一次相应偏离；且 $d_m$ 恒在 $[0,1]$ 内。$2^{\mathbb N}$ 是首异位完备空间的闭子空间，故该交稠密且为 $G_\delta$。平均数收敛的集合与它不交，因此稀少。修改固定有限个坐标只能改变每个平均数至多 $C/m$，所以收敛与否确是尾不变性质。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 若 $U$ 不包含于 $\overline V$，则 $U\setminus\overline V$ 是一个非空开集，且包含于 $U\setminus V\subseteq U\triangle V$，所以稀少。这与 $Y$ 是 Baire 空间矛盾。于是 $U\subseteq\overline V$；交换 $U,V$ 得 $V\subseteq\overline U$，故两闭包相等。取 $Y=\mathbb R$、$U=(-1,1)$、$V=(-1,0)\cup(0,1)$，两者确有相同闭包且差一个稀少的单点，却不相等。若两者都等于自身闭包的内部，则闭包相等立即推出 $U=\operatorname{int}\overline U=\operatorname{int}\overline V=V$。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 链末端没有后继，秩为 $0$；向根每退一步，式（7.1）使秩加 $1$。故长度 $\ell$ 的节点秩为 $m-\ell$。对整数 $0\le j\le m$，$D^j(T)$ 是该链的前 $m-j$ 项及其所有前缀构成的树，最长节点长度是 $m-j$；在 $j=m$ 只剩根。在 $m+1$ 阶段剪空，所有后续阶段也为空。$m=0$ 时从只含根的树出发，恰好一步剪空，同样满足公式。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 前缀 $(0)$ 下面的子树与原树等同，因此它的秩为 $\omega$，严格在它下面的节点秩仍为有限序数。新根只有一个直接后继 $(0)$，故式（7.1）给根秩 $\omega+1$。所以 $D^\omega(T')=\{o,(0)\}$，下一阶段先删 $(0)$，只留根；到 $\omega+2$ 才剪空。序数加法不可交换，添在整个子树上方的一层是在子树根秩后取后继 $\omega+1$，不是 $1+\omega=\omega$。也可直接从 $\omega$ 和 $\omega+1$ 阶段剩下的不同节点数辨认。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 输出树的某串 $s$ 在不在，按单步定义是条件 $\exists n,\ s^\frown n\in T$。它是输入树坐标柱集的可数并，故开，其反条件为闭。有限个这类输出坐标条件的原像因而 Borel；输出树空间有可数的这类基本邻域，任一开集为可数并，所以 $D$ 是 Borel 映射。另一方面，令 $T_j=\{o,(j)\}$。给任意有限个坐标，$T_j$ 对足够大的 $j$ 在那些坐标上的成员资格与 $\{o\}$ 一样，故 $T_j\to\{o\}$。但 $D(T_j)=\{o\}$ 对每个 $j$ 都成立，$D(\{o\})$ 是空树，所以在 $\{o\}$ 处不连续。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 判断一个有限位置串是否严格递增只需读该串本身；若递增，再读输入序列截至所列的最大位置即可判断那些位是否都是一。因此每个树坐标都连续，映射也连续。若一的位置有无穷多个，将它们按递增顺序排出即得一条分支；反之分支本身就是无穷多个互不相同的一的位置。若只有 $r$ 个一，最长节点长度为 $r$，故根秩不超过 $r$（从叶到根按剩余最大长度归纳）。从最早的一开始依次取所有一可得到长度 $r$ 的一条链，由后继秩必严格小于父秩，根秩不小于 $r$。所以根秩正好为 $r$；当 $r=0$，$S_x$ 只含根，结论也对。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 任取 $\mathsf{Tr}_*$ 中一个非空基本开集，它只指定了有限个串的成员资格。选一棵满足这些条件的树 $T$。取所有被指定为在内的串及其前缀，再加根，得到一个有限子树；它包含所有指定的“在内”，也不会多出指定为“不在”的串，因为它包含在 $T$ 中。故良基树稠密。若要在同一开集找到非良基树，从一个未在任何被指定非空串中用作首项的自然数开始，添一条无限分支（此后的项可全取零），把它的前缀加到上述有限树里即可；没有指定的排除项会被新分支碰到。因此非良基树也稠密。

固定 $s$ 后，条件 $U_s=\{T:s\notin T\text{，或 }\exists n,\ s^\frown n\in T\}$ 是开集。在上述基本开集中，如果所选 $T$ 不含 $s$，它已在 $U_s$。若 $T$ 含 $s$，可取一个没有被指定排除的直接后继加入 $T$；该后继的前缀已在 $T$ 中，且可选的编号中只有有限个被排除，故仍满足有限指定。于是 $U_s$ 稠密。对所有 $s$ 取可数交，所得树含根且无叶子，所以按定义 2.1 有无限分支。稠密开交的补集稀少，故非良基树作为该交的超集也余稀少。可见良基树虽然稠密，却能同时是稀少的、非 Borel 的。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 对 $\rho_T(t)$ 作超限归纳。如果 $t$ 是叶子，子节点覆盖条件使 $h(t)$ 也是叶子，两者的秩都为零。一般地，$\rho_T(t')=\rho_S(h(t'))$ 对每个子节点 $t'$ 已知；而 $h(t')$ 遍历 $h(t)$ 的全部子节点，代入 (7.1) 的两边给出相同上确界，重复项没有影响。可取 $T=\{o,(0),(1)\}$、$S=\{o,(0)\}$，根送根、两个叶子都送到 $(0)$，满足覆盖但不是单射，根秩都是一。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 对任意固定的非空串 $t$，若 $t\in K_m$，其第一项必为 $m$，所以给定 $t$ 最多在一个 $K_m$ 中出现。故其成员资格逐节点趋于零，根始终在，$K_m\to\{o\}$。一条收敛列和其极限形成紧集：任何覆盖它的开覆盖中，盖住极限的一个开集已覆盖全部但有限项，再选有限多个即可。并集树根的第 $m$ 个子节点下面是一条长度 $m$ 的链，秩为 $m$，故根秩是 $\sup_m(m+1)=\omega$。每个 $K_m$ 的根秩是 $m+1$，剪空轮次是 $m+2$，而只含根的树第一轮剪空。因此全部成员第一次同时剪空是在 $D^\omega$，不是并集树的 $\omega+1$。极限树根秩为零，而 $\rho_{K_m}(o)=m+1$ 无有限上界，并不连续。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 首项 $m$ 决定新树中进入哪一侧，去掉该首项即可得到 $T_m$ 的节点。若 $S$ 有无限分支，去掉首项 $m$ 就给出 $T_m$ 的无限分支，矛盾。取任何侧，子节点关系在去掉首项后完全对应，由 (7.1) 或习题 8.1 的两向比较得 $\rho_S((m))=\rho_{T_m}(o)$。于是根秩是 $\sup_m(\rho_{T_m}(o)+1)$。若各侧秩都是 $\omega$，上确界为 $\omega+1$；若侧秩分别为 $m$，上确界为 $\omega$。这里要先对每侧的秩加一再取上确界，不能一律先取上确界后加一。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 将 $\mathsf{Tr}$ 当作 $X$ 的闭子空间，$T$ 是到 $X$ 的 Borel 映射：开集的原像等于其在 $\mathsf{Tr}$ 中交的原像。按第三章的 Borel 图像论证，$T(A)$ 解析；具体地，与 Borel 图像相交的解析集 $A\times X$ 仍解析，再投影到代码坐标即可。因 $T(A)\subseteq\mathsf{WF}$，定理 8.3 给统一剪空轮次。没有参数集的描述假设时，取一个从 $X$ 到 $\mathsf{Tr}$ 的连续满射 $T$：第二章的非空闭子空间表示可用于 $\mathsf{Tr}$。令 $A=T^{-1}(\mathsf{WF})$，则确有所有被选树良基，但 $T(A)=\mathsf{WF}$，根秩遍及所有可数序数，不存在统一的可数轮次。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 根及 $(0)$ 总在树内，长度超过一的串总不在，其他一级串如果编号为 $\langle m,n\rangle+1$，它在树中当且仅当 $x(m)=n$，这是开闭条件。故 $H$ 到逐节点代码空间连续。若 $x,x'$ 在第 $m$ 项不同，则 $(\langle m,x(m)\rangle+1)$ 能区分二者的树，所以 $H$ 单射。每棵树都有一级叶子却无二级节点，根秩为一。取第三章构造的解析非 Borel 集 $A=X\setminus D$，其像 $H(A)$ 解析（闭见证中加入连续映射的闭图像即可，或用习题 3.3）。若这个像是 $\mathsf{Tr}$ 中的 Borel 集，则 $H^{-1}(H(A))=A$ 由连续性也是 Borel，矛盾。这同时表明被固定 Borel 秩层包含，并不推出所选子集 Borel。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** 固定可数基，$Z\setminus P$ 正是所有满足 $V\cap E$ 可数的基元素 $V$ 的并：不在 $P$ 的点可由一个这样的基元素覆盖，反过来该基元素自身就是有可数交的邻域。故 $P$ 闭，且 $E\setminus P$ 是可数个可数集的并。若 $z\notin E$，$E$ 闭保证 $z$ 在一个与 $E$ 不交的开集里，故 $P\subseteq E$。若 $p\in P$ 在 $P$ 中孤立，存在开集 $U$ 使 $U\cap P=\{p\}$，但这样 $E\cap U$ 包含在可数的 $(E\setminus P)\cup\{p\}$ 中，与 $p\in P$ 矛盾。对一般解析集，其凝聚点未必要属于它自己，例如实区间 $(0,1)$ 的凝聚点集是 $[0,1]$。所以直接取全部凝聚点不能保证得到原集的子集；定理 9.2 保留见证正是为了保证成员资格。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** 若 $(1/(m_j+1),y_j)\in F$ 收敛到 $(r,y)$，则 $m_j=y_j(0)$ 最终等于 $y(0)=m$。因此 $r=1/(m+1)$，极限仍在 $F$，在度量空间中这证明了闭性。投影却正是 $K$，有极限点 $0\notin K$。按题给的顺序 $y_m(0)=m$ 发散，每个子列的第一坐标也不可能最终固定，所以在 $X$ 中无收敛子列。这是空间点可以趋近而证人从所有固定首位柱集逃出的情形。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** $f$ 的图像在 $X^2$ 中 Borel，因为其中的一对 $(x,y)$ 满足全部坐标的等式 $f(x)(j)=y(j)$；每条等式是关于可能值 $k$ 的可数并，包含 $f^{-1}\{z:z(j)=k\}$ 与柱集 $\{y:y(j)=k\}$ 的乘积，最后对 $j$ 取交。于是限制图像 $G=\operatorname{graph}(f)\cap(A\times X)$ 解析（Borel 集解析，且解析集对交封闭），并且与不可数的 $A$ 等势。对 $G\subseteq X^2$ 用定理 9.2 得紧 Cantor 子集 $C\subseteq G$。第一投影 $\pi_1|_C$ 单射，因为 $C$ 在函数的图像中；从紧空间到 Hausdorff 空间的连续单射是到其像的同胚。故 $P=\pi_1(C)$ 闭且同胚于 Cantor 空间，包含于 $A$。在 $P$ 上 $f=\pi_2\circ(\pi_1|_C)^{-1}$，所以连续。这里没有说 $f$ 在 $P$ 的点对原来全域拓扑都连续。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** 在 $\mathbb R$ 的分裂中，围绕两处凝聚点可取开区间，仍能满足引理 9.1；把第 $n$ 层（$n\ge1$）每个区间的长度限制为 $4^{-n}$。原来的构造保持闭包嵌套、兄弟分开、见证前缀延伸，照样得到紧 Cantor 子集 $P\subseteq A$。第 $n$ 层用 $2^n$ 个区间的闭包覆盖 $P$，总长至多 $2^n4^{-n}=2^{-n}$，所以外测度为零，$P$ 是闭集因而 Lebesgue 可测。零测集不包含正长开区间，所以 $P$ 的内部空；闭集内部空就等于无处稠密。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** 记二元公平积测度为 $\nu$，推前测度为 $\mu(B)=\nu(p^{-1}(B))$，其中 $B\subseteq Z$ 为 Borel 集。若 $s$ 为长度 $n$ 的二元串，$P_s=p([s])$ 是紧集，因 $p$ 单射，$\mu(P_s)=\nu([s])=2^{-n}$。任意 $z\in P$ 都属于一列这样的、概率趋零的小片，故 $\mu(\{z\})=0$；$P$ 外的点也没有质量。更直接地，如果可测集 $B$ 有正质量，令 $2^{-n}<\mu(B)$，用长度 $n$ 的小片将 $B\cap P$ 分成有限个可测部分，每部分至多 $2^{-n}$，且至少一个质量为正，故 $B$ 不会是原子。若 $z\notin P$，闭性给不交 $P$ 的零测邻域。若 $z=p(b)\in P$，任一开邻域的原像都包含含 $b$ 的一个二元柱集，故其概率正。按支撑的邻域定义，支撑就是 $P$。

</div>
