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

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 可取
$$
d_*(x,y)=|x-y|+\left|\frac1x-\frac1y\right|
 +\left|\frac1{1-x}-\frac1{1-y}\right|.
$$
这等于把 $x$ 送到 $(x,1/x,1/(1-x))$ 后取三维的 $\ell^1$ 距离；第一坐标和两个连续倒数都保证它诱导通常相对拓扑。$d_*$-Cauchy 列的三个坐标各为 Cauchy 列，第一坐标极限在 $[0,1]$。若极限为 $0$ 或 $1$，两个倒数中有一个发散，矛盾。实际极限 $a$ 因此属于 $(0,1)$，倒数坐标按连续性收敛到对应的倒数，故整个点列在 $d_*$ 下收敛。取 $x_n=1/(n+2)$，通常距离下趋零、是 Cauchy 列；但 $|1/x_{n+1}-1/x_n|=1$，所以在 $d_*$ 下不是 Cauchy 列。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 在新拓扑下趋向 $0$ 等价于最终恒等于 $0$，因为 $\{0\}$ 是开邻域，反向当然成立。对 $a\ne0$，新开邻域中含有一个以 $a$ 为中心、不含 $0$ 的通常开区间；通常开邻域又都保留。因此新收敛到 $a$ 等价于通常收敛到 $a$。$\mathbf1_{\{0\}}$ 取离散值 $0,1$，两个纤维都在新拓扑中开，所以新拓扑下连续；通常拓扑中其值 $1$ 的原像不是开集，故不连续。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 对一个 $q$，切开拓扑由原开集和 $\{q\}$ 生成：其补集本来开，而在这两块上的相对开集没有别的来源。因此共同细化由通常开集和所有有理单点生成。它使每个有理点孤立，故 $\mathbb Q$ 是开集。若 $a$ 无理，一个含 $a$ 的有限基交不可能使用任何有理单点，只能是通常开集的有限交。故每个 $a$ 的新邻域仍含通常开邻域，其中必有有理数；$\mathbb Q$ 不闭。定理 10.4 允许用共同细化以后再将这个已经开的并切开，实际题设没有做第二次切开；也可一开始就把 $\mathbb Q$ 本身列进需开闭化的清单。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** $\mathbb Q$ 的离散度量完备且可分；无理数是 $\bigcap_{q\in\mathbb Q}(\mathbb R\setminus\{q\})$，由引理 10.1 在通常相对拓扑下 Polish。按引理 10.2 的分块度量做法取两块的和，得到 Polish 拓扑。每个新开集是某个有理数子集与某个无理数相对开集的并；前者可数，后者是原开集与一个 $G_\delta$ 集的交，所以都原来 Borel。原开集在两块上的限制都开，因而 Borel 集确实不变。

$\mathbf1_{\mathbb Q}$ 的两个纤维就是两个开块。对整数 $n$，$\lfloor x\rfloor=n$ 的纤维为 $[n,n+1)$；在有理块上的部分因离散而开，在无理块上的部分等于 $(n,n+1)$ 与无理数的交，也开。所以取离散整数值的取整函数连续。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 通常拓扑中 $\{0\}$ 闭而无内部，因此无处稠密，也稀少。切开后它本身是非空开集，闭包内部含 $0$，所以不是无处稠密。更直接地，凡包含 $0$ 的集合，其闭包内部都含开集 $\{0\}$；这样没有一个无处稠密集能包含 $0$，也不可能用可数个无处稠密集覆盖它。引理 10.2 已保证前后 Borel 集相同，所以仅从 Borel 集族不能读出稀少性。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 一个序列若不在 $D$，或者首项为 $0$ 但某个后续项大于 $1$，或者首项为正但某个后续项非零；两种违反都可用有限前缀证实。因此补集开，$D$ 闭。对 $n\ge1$，首项柱集 $[n]\cap D$ 正好是 $\{(n,0,0,\ldots)\}$，故这些分支都孤立。首项为 $0$ 的任一分支都可改变一个任意靠后的二元位而仍在 $D$，故不孤立。$\mathcal C$ 没有孤立点，所以两者不能同胚；但 $D$ 含由首项 $0$ 开始的一整份 $\mathcal C$，是不可数的标准 Borel 空间，故按定理 11.4 两者 Borel 同构。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 三段分别是 $001$、$1$、$0001$，合起来为 $00110001$。任意有限二元前缀都可接无穷多个 $1$，也可接全零尾，所以 $Q$ 与其补集都稠密。对限制域 $D$，把编码里第 $n$ 段（从 $0$ 编号）解释为第 $n$ 次读到分隔符前的连续零，初始段也这样解释。一个序列不在 $\kappa(D)$，要么在某一段读了 $n+2$ 个零还未见分隔符，要么最后只剩无穷多个零；后一情形同样会在那个未完成的段读到 $n+2$ 个零。两种情形都在有限前缀已可确认。相反，如果没有任何段违反，段长的上界迫使每段完成，给出无穷多个分隔符和合法回读。故补集开，$\kappa(D)$ 闭。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** $g(Y)$ 是以 $1$ 开头的柱集，所以 $A_0=[0]$。复合 $g f$ 在开头添加 $10$，因此 $A_n=[(10)^n0]$，而 $A=\bigcup_{n\ge0}[(10)^n0]$。若 $y=0x$ 且 $x\in A$，则 $y\in f(A)$，逆是删去前导 $0$ 得 $x$；其他 $y$ 则按 (11.2) 反解为 $1y$。输入 $00\ldots$ 属于 $A_0$，$10100\ldots$ 属于 $A_2$，两者都在开头再加一个 $0$。$111\ldots$ 不以任何 $(10)^n0$ 开始，无限交替序列也总在 $(10)^n$ 后接 $1$，故这两者都不在 $A$，都删除第一个 $1$。能写出这两个 Borel 分支，才保证拼接不仅是集合双射，还是 Borel 同构。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 取 Borel 同构 $p:X\to C$、$q:Y\to D$，其中 $C,D$ 是 $\mathcal N$ 的闭子集。复合 $q f p^{-1}$ 是从 Borel 域 $C$ 到 $\mathcal N$ 的 Borel 单射，因为到 $D$ 的映射 Borel、嵌入 $D\hookrightarrow\mathcal N$ 连续。定理 5.3 给出它的像 $B$ 在 $\mathcal N$ 中 Borel，并给出 Borel 逆 $B\to C$。由于 $B\subseteq D$，$f(X)=q^{-1}(B)$ 在 $Y$ 中 Borel；把上述逆与 $q|_{f(X)}$、$p^{-1}$ 复合即得所求相对 Borel 逆。空域时，像与逆的结论也成立。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 若 $A$ 在 $X$ 中 Borel，第十章先使它开闭再限制，所得拓扑为相容 Polish 拓扑。反过来，若 $(A,\{A\cap B:B\in\mathcal B(X)\})$ 是标准 Borel，包含映射 $A\hookrightarrow X$ 是 Borel 单射，因为 $B$ 的原像就是 $A\cap B$。练习 11.4 说明其像 $A$ 在 $X$ 中 Borel。第三章定理 3.7 给出了 Baire 空间中解析但非 Borel 的集合，它在此结论下不能以迹 $\sigma$-代数成为标准 Borel 空间。因此解析性不够。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解 12.1。** 映射 $x\mapsto 1^\frown x$、$x\mapsto0^\frown x$ 都连续，且 $\mathcal N$ 是 Hausdorff 空间，故两张函数图都闭。第二张图再和 clopen 集 $\{x:x(0)>0\}\times\mathcal N$ 相交，所得仍闭；$C$ 为这两份闭图的并。若 $x(0)>0$，首位零可选且最小，于是选择 $0^\frown x$，后续数字已由这唯一候选确定。若 $x(0)=0$，只有 $1^\frown x$。这是在两个开闭参数块上的分段连续函数，所以整个选择连续。在这个特例，命中测试实际上比一般的解析复杂度更低。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解 12.2。** 任意有限个零的前缀都可以先接一个非零数字，再任意延长，得到候选。因此逐步最小选择永远可继续选零，极限是 $0^\infty$，却不在原候选集内。该候选集不是闭的，因为如 $0^n{}^\frown 1^\frown0^\infty$ 的候选收敛到被排除的点。引理 12.1 正是利用闭性从「每个所选前缀都命中」推出极限属于候选，故这里缺了一个必要假设。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解 12.3。** 唯一选择 $f(x)=0^\infty$ 在 $P$ 上为常函数。每个开集原像不是 $P$ 就是空集，而这两者都属于迹 Borel $\sigma$-代数。若图 $G=P\times\{0^\infty\}$ 在 $\mathcal N^2$ 中 Borel，则映射 $x\mapsto(x,0^\infty)$ 连续并且 $P$ 是它对 $G$ 的原像。连续原像保持 Borel 性，会使 $P$ 成为 Borel 集，矛盾。因此相对可测性从来没有给出图在外部空间中也 Borel 的保证。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解 12.4。** 记图为 $G$，取任一开集 $U\subseteq\mathcal N$。一方面
$$
f^{-1}(U)=\pi_1\bigl(G\cap(\mathcal N\times U)\bigr)
$$
是解析集，因为 $U$ 为 Borel，解析类对交与投影封闭。另一方面由于 $f$ 处处定义且每个点恰有一个值，
$$
\mathcal N\setminus f^{-1}(U)=\pi_1\bigl(G\cap(\mathcal N\times(\mathcal N\setminus U))\bigr)
$$
同样解析。由第四章的 Souslin 定理，$f^{-1}(U)$ 是 Borel。任意开集都如此，故 $f$ Borel 可测。全域假设用来保证第二个投影的补不是少了定义域以外的点。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解 12.5。** 令 $D_j=\pi_1(A_j)$，由解析类的投影封闭性，每个 $D_j$ 在 $\mathscr A$ 中。选到编号 $j$ 的参数块为 $E_j=D_j\setminus\bigcup_{i<j}D_i$，它们可测、两两不交并覆盖 $\bigcup_jD_j$。定义 $f(x)=f_j(x)$ 对 $x\in E_j$，显然选出的点属于合并关系。对任意开集 $U$，
$$
f^{-1}(U)=\bigcup_j\bigl(E_j\cap f_j^{-1}(U)\bigr).
$$
这里 $f_j^{-1}(U)$ 在迹 $\mathscr A|D_j$ 中，和 $E_j\subseteq D_j$ 再相交时可以写成 $E_j\cap H_j$，其中 $H_j\in\mathscr A$。于是合并后的原像可测，得到结论。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解 13.1。** 枚举 $[0,1]\cap\mathbb Q$ 为 $(r_j)$，取 $s_j(x)=x+r_j$。各 $s_j$ 连续，图点在 $[x,x+1]$ 内，且随有理数稠密性，其闭包恰为 $[x,x+1]$。对开集 $U$，$[x,x+1]$ 命中 $U$ 当且仅当这里某个稠密选择点在 $U$ 中。因此 $D_U=\bigcup_j s_j^{-1}(U)$，甚至是开集，特别为 Borel 集。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解 13.2。** 当 $x<0$ 时只能选 $0$，当 $x>0$ 时只能选 $1$，在 $x=0$ 可以二选一。所以恰有两条选择。其 $\{0\}$ 原像分别是 $(-\infty,0]$ 与 $(-\infty,0)$，均为 Borel；$\{1\}$ 的原像是其补，所以二者为 Borel 可测。沿 $x_n=1/n$ 的函数值恒为一，沿 $x_n=-1/n$ 则恒为零。两列输入同趋于零，极限值却不一致，任意选择都在零处不连续。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解 13.3。** 不可能。若新目标空间可以写成 $\bigcup_n K_n$，其中每个 $K_n$ 紧，且新关系 $C'$ 仍闭，则每一份 $\pi_X(C'\cap(X\times K_n))$ 都闭。理由是对一个不在投影中的参数，紧性允许用有限多个避开关系的小乘积邻域同时避开整个 $K_n$。于是 $\pi_X(C')$ 是这些闭集的可数并，必为 Borel，不能等于 $P$。关键条件是整个目标能作这样的统一覆盖；仅知各参数的截面闭，没有这个推论。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解 13.4。** 每个映射 $(\omega,y)\mapsto(y,s_j(\omega))$ 到 $Y\times Y$ 是可测的：对基本开矩形的原像可写为 $s_j$ 的一个可测原像与一个目标开集的笛卡尔积，而这些矩形生成 Borel $\sigma$-代数。再与连续度量复合，$d(y,s_j(\omega))$ 为可测函数。由于稠密性，
$$
\operatorname{dist}(y,F(\omega))=\inf_j d(y,s_j(\omega)),
$$
是可数个可测函数的下确界，因而可测。$F(\omega)$ 闭，所以 $y\in F(\omega)$ 等价于这个距离为零。成员关系图正是可测距离函数的零集，故可测。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解 13.5。** 命题 13.3 给定义域 $D=\pi_X(C)$ 为闭集。每个非空截面 $C_x$ 是紧集，所以连续函数 $g$ 取得最小值。对任意实数 $a$，$\{x\in D:m(x)\le a\}$ 是 $C\cap(X\times\{y:g(y)\le a\})$ 的投影。第二因子紧，故像闭，于是 $m$ Borel 可测。

令 $F(x)=\{y\in C_x:g(y)=m(x)\}$，这是非空紧集。取任一开集 $U\subseteq Y$，写成可数个紧子集 $K_j$ 的并。记 $m_j(x)$ 为 $g$ 在 $C_x\cap K_j$ 上的最小值；若交为空，置 $m_j(x)=+\infty$。同一个闭投影的论证说明 $\{m_j\le a\}$ 闭，故每个 $m_j$ 是扩充实值 Borel 函数。由于紧集上的最小值会取得，$F(x)$ 命中 $U$ 当且仅当某个 $m_j(x)=m(x)$。这些等值条件是 Borel 的：$m$ 有限且 $m_j\ge m$，故可写成 $\bigcap_{n\ge1}\{m_j<m+1/n\}$。于是 $F$ 开集命中可测，定理 13.1 给出达到最小值的 Borel 选择。这样从可测最小值到可测最小点，额外用到了对所有紧子集的最小值测试。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解 14.1。** 连续尾映射 $x\mapsto(x(N),x(N+1),\ldots)$ 给出 $E^{(N)}$ 的完整编号；前 $N$ 位都指定为零得到一个闭横截集。任一非空基本开矩形给两边各锁定有限个位置，之后把两序列取成同一个尾部，即得到 $E_0$ 中的一对，故它稠密。反之，对固定 $N$，可在两边都还未指定、且不小于 $N$ 的某个位置让它们互异，因此 $E^{(N)}$ 不含任何非空基本开矩形。它是闭集，便无处稠密。取可数并，$E_0$ 稀少，也是 $F_\sigma$；两种结论是同一个可数闭并结构的不同描述，稠密并不要求有内部。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解 14.2。** 取双射 $\pi:\mathbb N\times\mathbb N\to\mathbb N$，例如 $\pi(i,j)=(i+j)(i+j+1)/2+j$，令 $f(x)(\pi(i,j))=x(i)$。任意有限输出前缀只读有限个输入位，故连续。若 $x=y$，像完全相同；若 $x\ne y$，有一位 $i$ 的值不同，导致像在所有 $\pi(i,j)$（$j\ge0$）上不同。这些位置无限多，所以像不尾等价。由定理 14.1 不存在反向的 Borel 约化到普通等号。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解 14.3。** 每个有限平均 $d_N$ 连续，$h=\inf_k\sup_{N\ge k}d_N$ 因可数上、下确界而 Borel。若只改 $r$ 个坐标，$d_N$ 最多变化 $r/N\to0$，故上极限不变。全零序列与全一序列分别给 $0,1$，所以并不处处恒定。第六章练习 6.4 表明同时满足 $\liminf d_N=0$ 与 $\limsup d_N=1$ 的点构成稠密 $G_\delta$；这个集合包含在 $\{h=1\}$ 内，而其补是稀少集，所以 $h=1$ 的点余稀少。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解 14.4。** 取 $G'=\bigcap_F\tau_F(G)$，$F$ 遍历有限坐标集。这是可数个 Borel 余稀少集的交，仍 Borel 且余稀少；全体翻转会重排交集项，故 $G'$ 尾不变，并因包含空翻转的那一项而属于 $G$。若有 $G$ 上的 Borel 完整编号 $h$，在 $G'$ 内保留它，在外面一律取一个固定的目标值，得到全空间上的 Borel 尾不变函数。定理 14.1 给此函数的一个余稀少常值集。它与 $G'$ 的交仍余稀少，却因 $h$ 的完整性必须包含在单个可数类里，矛盾。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解 14.5。** 自反、对称直接。若 $\sigma^m x=\sigma^n y$ 与 $\sigma^r y=\sigma^s z$，分别再左移 $r$ 位与 $n$ 位，得到 $\sigma^{m+r}x=\sigma^{s+n}z$，故传递。对固定的 $m,n$，两移位像相等是闭条件，取可数并便是 Borel。固定 $x,m,n$，兼容的 $y$ 只可任取前 $n$ 位，后面全由 $\sigma^m x$ 确定，故取可数并后的每个类仍可数。一个 $\sim$ 的 Borel 编号也必须尾不变，因此由定理 14.1 在余稀少集上恒定；由于 $\sim$ 的类同样可数，这不可能是完整编号。注意这里只靠包含关系不够：全空间的单类关系也包含 $E_0$，但它用一个常量就可编号。还须用到当前大关系的类仍稀少这一事实。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解 15.1。** $\lfloor(-1/2)/2\rfloor=-1$，所以 $r_2(-1/2)=-1/2+2=3/2$；而 $\lfloor(7/2)/2\rfloor=1$，故 $r_2(7/2)=7/2-2=3/2$。两者同类，差是 $4$。朝零取整会把 $-1/4$ 截为 $0$，于是给负数 $-1/2$ 的「余数」为 $-1/2$，而 $7/2$ 的余数仍为 $3/2$，同类被错误分开。向下取整使余数必留在同一个半开区间 $[0,2)$，因此避免了这种歧义。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解 15.2。** 因 $\sqrt2$ 无理，$0,\sqrt2,\ldots,N\sqrt2$ 的小数部分各不相同（相等会使一个非零整数倍为整数）。将 $[0,1)$ 划分为 $N$ 段，每段长 $1/N$。有两个小数部分在同段，取差再取绝对值便得到 $H$ 的一个正元素，严格小于 $1/N$。$N$ 可任意大，所以 $H$ 有任意小的正元素，由引理 15.1 稠密。$H$ 是两个整数参数的值域，仍可数，故定理 15.2 说明 $E_H$ 不光滑。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解 15.3。** 若 $B$ 是横截集，则 $\{B+h:h\in H\}$ 两两不交且覆盖整条实线。确实，若 $b+h=b'+h'$，则 $b,b'$ 在同一陪集，故 $b=b'$，再得 $h=h'$；覆盖性则直接来自每个陪集有代表。若 $B$ 稀少，则其可数个平移的并也稀少，矛盾。若 $B$ 有 Baire 性质，非稀少保证它在某个非空开区间 $I$ 中余稀少。稠密性给一个小的非零 $h\in H$，使 $I\cap(I+h)$ 是非空开区间。$B$ 和 $B+h$ 在这个交集里都余稀少，故两者相交，再次矛盾。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解 15.4。** 有限处不同给出有限个分母皆为二的幂的有理项之和，因此差属于 $\mathbb Z[1/2]$。反过来，该群包含于 $\mathbb Q$，由定理 15.3，只要差属于它就必尾等价。若只允许整数差，由 $\sum_{n\ge1}q_n^{-1}\le(1/4)\sum_{j\ge0}4^{-j}=1/3<1$，两个 $\Phi$ 值的差绝对值小于 $1$。整数差只能为零，单射性再给 $x=y$；相等时当然满足。这说明此编码下，模二进有理数仍识别尾等价，模整数只识别真正的相等。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解 15.5。** 有理旋转形成圆周的可数子群 $\mathbb Q/\mathbb Z$，等价关系是其各个旋转映射的图的并。旋转连续，单个图闭，所以关系为 $F_\sigma$，每条轨道可数。设某个轨道不变 Borel 集非稀少，则有 Baire 性质，故在某个非空开弧上余稀少。该弧的有理旋转覆盖圆周：给任一点，能够把弧旋到包含该点的旋角形成一个非空开弧，其中必有有理旋角。覆盖可数，所以原不变集在全圆周余稀少。若有 Borel 完整编号，对目标可数基的原像用这个零一律得到一个余稀少常值集；圆周是没有孤立点的 Baire 空间，每个可数轨道皆稀少，故这个常值集不能只由同一条轨道组成，矛盾。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 若 $x\ne0$，$A_x=\varnothing$，若 $x=0$ 则 $A_x=Y$。非空 Polish 空间是 Baire 空间，所以 $Y$ 自身不稀少，非稀少参数集恰是单点 $\{0\}$。$A$ 闭，而如果一个非空开矩形包含在 $A$ 中，它的第一坐标开集就必须包含在 $\{0\}$ 中，这是不可能的。因此 $A$ 无处稠密。若 $X$ 只含指定的那个孤立点，则 $A=X\times Y$，是非空 Baire 空间的全部，已不稀少；非稀少参数集也是全部 $X$。定理 16.1 没有失效，改变的是「一个点参数总可当例外」这个不正确的推断。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 取 $D_j=j\sqrt2+\mathbb Q$，$j=0,1,2,\ldots$，并枚举有理数为 $r_j$。若 $j\ne k$ 且两平移集有交，则 $(j-k)\sqrt2$ 是有理数，矛盾。因此可令 $f(x)=r_j$ 当 $x\in D_j$，在其余处令 $f(x)=0$。每个 $D_j$ 可数且 Borel，剩余域也 Borel，所以 $f$ 的开集逆像是可数个这样的块的并，且图像是
$$
\bigcup_j(D_j\times\{r_j\})\ \cup\
\left(\left(\mathbb R\setminus\bigcup_jD_j\right)\times\{0\}\right),
$$
因而是 Borel 集。任取非空开矩形 $U\times V$，先选 $r_j\in V$，再用 $D_j$ 稠密选 $x\in D_j\cap U$；$(x,r_j)$ 在图上，所以图像稠密。每条竖截面却只有一个点，稀少性由定理 16.1 得到；也可直接看图像被可数条水平线覆盖。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 对每个 $x$，$A_x=\mathbb R\setminus\{x\}$。若 $x\notin(0,1)$，截面在 $V$ 中等于 $V$；若 $x\in(0,1)$，也只是从 $V$ 去掉一个闭无处稠密的单点。因此 $\operatorname{Cm}_V(A)=\mathbb R$，而由 $V$ 非空且为 Baire 空间，$\operatorname{Nm}_V(A)=\mathbb R$。但满足 $A_x\cap V=V$ 的参数只为 $\mathbb R\setminus(0,1)$。这里每个参数都允许在纵坐标中有一个例外，余稀少不等于处处成立。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 令 $B=A\cap(U\times V)$，视为开子空间 $U\times V$ 中的集合。它仍有 Baire 性质，因为开近似可限制到这个矩形，稀少差异也可限制到其中。第一句话是在 $U$ 中取余稀少多的参数 $x$，每份截面在 $V$ 中余稀少；由定理 16.1 的余稀少版本，这等价于 $B$ 在 $U\times V$ 中余稀少。交换坐标后，这又等价于在 $V$ 中取余稀少多的 $y$，其截面在 $U$ 中余稀少。这里不要求在整件 $X$ 或 $Y$ 中的所有点也满足某条件。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 将 $(X\times Y)\setminus A$ 覆盖于一列闭无处稠密集 $F_j$ 中，并取 $G=(X\times Y)\setminus\bigcup_jF_j$。于是 $G$ 是包含在 $A$ 中的余稀少 $G_\delta$。每个截面 $G_x$ 本身是 $G_\delta$，因为它是连续映射 $y\mapsto(x,y)$ 的逆像。定理 16.1 的正向应用到补集，使余稀少多的 $x$ 的 $G_x$ 余稀少，因 $Y$ 为 Baire 空间，所以在这些 $x$ 上截面还稠密。不能覆盖所有参数：当 $X=\mathbb R$，取 $A=(\mathbb R\setminus\{0\})\times Y$，它余稀少但 $A_0$ 为空，任何被包含的 $G_0$ 也只能为空。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 关系是各直线 $\{(x,y):y-x=r\}$（$r\in\mathbb Q$）的可数并，每条线闭且无处稠密，故推论 17.3 可在任给开区间得到所需 $K$。如果 $x+r=y+s$，其中 $x,y\in K$，则 $x-y=s-r\in\mathbb Q$，由 Cantor 集的性质必须 $x=y$，进而 $r=s$。所以不同平移不交。

$K$ 紧，因此闭。它不能含非空开区间，否则区间内可取两个相差非零有理数的点。故 $K$ 无处稠密，每个有理平移也无处稠密，其可数并稀少。这个并正是所有与 $K$ 相交的等价类的并，不能等于非稀少的实直线。因此 $K$ 不能代表所有有理数等价类。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 写
$$
F_n=\{(x,y):\forall k\ge n,\ x(k)=y(k)\},\qquad E_0=\bigcup_n F_n .
$$
每个坐标的相等条件闭，因此 $F_n$ 闭。任给非空柱矩形，选 $k\ge n$ 且大于已固定的坐标，在两个前缀后分别把第 $k$ 位规定为 $0,1$，就得到避开 $F_n$ 的非空子矩形。故 $F_n$ 无处稠密。应用定理 17.2，给定柱集里有一个 Cantor 集，其中各点不尾等价。

现在反设有 Borel 集 $T$ 对每类恰取一点。枚举所有有限位翻转为连续映射 $h_j$。任意 $x$ 的整个 $E_0$ 类正是 $\{h_j(x):j\ge0\}$。取最小的 $j$ 使 $h_j(x)\in T$；这个指标的每个取值集由有限个 Borel 条件确定。由此分段定义 $f(x)=h_j(x)$ 就得到全域 Borel 函数，且 $f(x)=f(y)$ 当且仅当 $xE_0y$。这将是第十四章已经排除的 Borel 分类函数；局部 Cantor 分离集并不产生这样的全局代表系。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 若 $x+y=u+v$，把出现的不同元素分别记为有限组变量。移项后每个变量的系数就是它在两边各出现的次数之差，可以是 $2$、$1$、$0$ 等整数。如果两无序多重集不同，就至少有一个系数不为零，形成一个非零有理系数线性多项式在一组不同元素上取零，与代数独立性矛盾。因此两无序多重集相同，此论证也允许某边的两个元素相等。若 $x-y=u-v$，改写成 $x+v=u+y$，就有 $\{x,v\}=\{u,y\}$ 作为多重集。可能的配对之一要求 $x=y$ 且 $u=v$，已被不同坐标的前提排除；只剩 $x=u,v=y$，故差值映射确实单射。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 若 $x$ 是孤立点，则 $\{x\}$ 是非空开集，而它的任何子集只有至多一个点，不可能同胚于 Cantor 空间。另一方面，在 $\mathbb R^2$ 中取闭对角线 $F=\{(x,y):x=y\}$，任意非空开矩形可缩小至坐标区间彼此分离的一块，所以 $F$ 无处稠密。如果构造要求包括重复坐标的每个点对，那么任何非空候选集合中的 $x$ 都给 $(x,x)\in F$，不可能避开。这正对应证明中要求不同的节点坐标后才有开投影，而不是把稀少关系投到自己内部的对角线上。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 稠密 $G_\delta$ 的补集稀少，把 $\mathbb R\setminus G$ 作为一元坏关系；把 $\{(x,y):y-x\in\mathbb Q\setminus\{0\}\}$ 作为二元坏关系，它是可数条闭无处稠密直线的并。定理 17.2 同时处理两项，所以稠密的可数 Cantor 集并全部落在 $G$ 内，且不同点的差不是有理数。

若 $B$ 在非空开区间 $U$ 中余稀少，取足够小的非零有理数 $r$，使 $U\cap(U-r)$ 是非空开集。在此交中，$B$ 与 $B-r$ 都余稀少，前者来自对 $U$ 的限制，后者来自把 $U$ 平移再限制。Baire 定理给出一个 $x$ 属于两者，因此 $x$ 和 $x+r$ 都在 $B$，以非零有理数为差。可见在结论中仅保证集合稠密并非偶然放宽；一般不能还要求它在某个开区间余稀少。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 解答。** 长度一能看到第 $0$ 位翻转，却看不到第 $1$ 位翻转。长度二同时区分两个邻居，故最小长度处处为二，颜色正是 $00,01,10,11$ 这四种前缀。先取 $00$ 类；每个 $01$ 或 $10$ 顶点都有一个 $00$ 邻居，因此两类都不加入。$11$ 的邻居只有 $01,10$，没有已选点，故全取 $11$ 类。其他坐标不变，因此贪心得到的集合是 $\{x:x(0)=x(1)\}$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解答。** 三个集合中任意两不同点都至少相距三，所以都独立。$3\mathbb Z$ 的每个未选点距邻近倍数至多一，$5\mathbb Z$ 则至多二，因而都极大。$6\mathbb Z$ 的点 $3$ 与相邻倍数 $0,6$ 都相距三，与更远倍数距离更大；它没有属于所选集的邻居，可以加入，所以 $6\mathbb Z$ 不是极大独立集。这也直接解释了上界 $2d-1=5$ 处为何恰好还可行。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 解答。** 各点的前标记分别为 $-3,-3,0,0,0,3,3$，故向后距离为 $1,2,0,1,2,0,1$。标记颜色为 $2$，其余距离 $1,2$ 的颜色为 $1,0$，所以所得颜色为 $1,0,2,1,0,2,1$。颜色只依赖整数模三的余数。$T^2$ 在三个余数类上循环置换，因此不会固定任何一份颜色类；这与一个假想的两着色不同，后者的每类都必须被 $T^2$ 固定。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 解答。** 取颜色 $n\bmod 2$，它只由离散整数坐标决定，故为 Borel；每条边跨奇偶两类，合法。两类均由 $T^2$ 保持，且 $T$ 互换它们。若给 $Y$ 选一个产生其 Borel 结构的 Polish 模型，在自然的积拓扑中两类为非空开闭集，$T^2$ 不可能将一类中的开集带到另一类。定理 18.5 的阻碍来自自由二元移位独有的 $T^2$ 传递性，并不是任何无周期 Borel 自同构都不能两着色。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 解答。** 若存在该映射，设 $C_j=f^{-1}(\{j\})$。每个 $C_j$ 在 $T^q$ 下不变，且 $T$ 将它送到 $C_{j+1}$（指标模 $q$）。自由移位的 $T^q$ 对此 $q$ 同样拓扑传递，引理 18.4 使每个 $C_j$ 稀少或余稀少。有限个颜色类覆盖非空 Baire 空间，所以某一类非稀且余稀少。自同胚将其余稀少性循环传给所有颜色类；但在非空 Baire 空间中，两个不交集不可能都余稀少，矛盾。任意合法 $q$ 色的相邻仅须不等，不一定产生这里强制的模 $q$ 周期。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** $n=1$ 且保留 $0$ 时，三点的前标记是 $(-3,0,0)$；删掉 $0$ 后，三点都在 $[-3,2]$ 中，前标记为 $(-3,-3,-3)$。$n=2$ 且保留 $0$ 时相应是 $(-9,0,0)$，删掉后是 $(-9,-9,-9)$。原标记中 $0$ 永远在场，而 $-2$ 在它之前，故 $-2$ 永远与 $0$ 或 $1$ 分开。删去持久标记后，跨过原点的段立即把三点接起来。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解答。** 若相邻标记位于 $a$ 与 $b$，设 $L=b-a$。在它们之间取最接近中点的整数，其到两个标记的最小距离是 $\lfloor L/2\rfloor$；任何其他标记均更远，故这个数至多为 $R$，即 $L\le2R+1$。删掉一枚标记至多把其左右的两个相邻空档合成一个，最长的新间距于是至多 $2(2R+1)=4R+2$。左闭右开的整数段从一枚标记到下一枚之前，恰含与间距相等个整数，所以类大小也在此上界内。未删标记的轨道和远离删除处的区段可能都保留原来的更短间距。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** 在第 $n$ 层，仅将最小正周期至多 $n$ 的轨道视为一个类；其余周期点暂作单点。周期至多 $n$ 的集合是 $\bigcup_{j=1}^n\{x:T^j x=x\}$，故关系 Borel。这些类的大小不超过 $n$，随 $n$ 增大只会合并，而且每条有限轨道最终都被取进来。无周期部分第 $n$ 层的旧标记覆盖半径是 $R_n$，删去持久点后按练习 19.2，各段大小至多 $4R_n+2$。把两个不变部分合起来，整个第 $n$ 层的类大小可统一界为 $\max(n,4R_n+2)$。这个上界随层数增长，并不意味着全关系具有有界大小的类。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** 预先固定枚举 $\mathbb Z=\{j_0,j_1,\ldots\}$。对 $x$ 取最小的 $i$ 使 $T^{j_i}x\in I$，令 $s(x)=T^{j_i}x$。每个最小指标的取值集由一个归属与有限多个不归属 $I$ 的 Borel 条件描述，因此 $s$ Borel。若 $x E_T y$，二者必送到同一条轨道上 $I$ 的唯一一点；若 $s(x)=s(y)$，两条轨道原本也相同。所以 $s$ 约化 $E_T$ 到 $I$ 上的相等关系。持久点集本已经证明每条轨道至多一点；若在自由移位中每条轨道都有一点，它就会产生上述约化，违背命题 19.4。因此至少有一条轨道在这组标记中没有持久点。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解答。** 映射 $x\mapsto(p_1(x),p_2(x),\ldots)$ 是 Borel 的，因为各坐标都是 Borel 映射。若 $x E_T y$，定理 19.3 的穷尽性给一个 $N$ 使 $x F_N y$；此后所有层关系均包含 $F_N$，所以 $p_n(x)=p_n(y)$ 对 $n\ge N$ 都成立。反过来，如果最终逐项相同，至少有一层两标记相同，该标记属于两点所在的轨道，故两点同轨道。但是同一条无限轨道在第一层被切成有限段，能选同轨道的两点使第一标签不同；它们的序列最终相同，却并不作为整个序列相等。因此该构造输出的是「尾部相同」的关系，不是至多一个普通标签的相等关系。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 对固定 $p$，映射 $\iota_p:X\to X\times X$，$\iota_p(x)=(p,x)$ 连续，且 $U_p=\iota_p^{-1}(U)$。由命题 20.1，它仍为 $\Pi_\alpha^0$。于是任何 $\Pi_\alpha^0$ 的总表都不能把 $\Sigma_\alpha^0\setminus\Pi_\alpha^0$ 的集合列作截面；定理 20.3 中 $X\setminus D_\alpha$ 恰是一个这样的集合。因此通用 $\Sigma_\alpha^0$ 总表的同层性质不能换成 $\Pi_\alpha^0$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 在柱集枚举中找出前缀 $0$、$11$ 的两个编号，在参数中只将这些位置置为 $1$，其余位置置为 $0$，按定义其截面就是 $[0]\cup[11]$。空集用恒为零的参数；全空间用勾选空前缀柱集的参数（或同时勾选 $[0],[1]$）。任意开集是一族柱集的并，每一位只记录这一个柱集是否加入，无须在单个坐标再编码别的信息。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 定理 20.3 给 $D_\alpha\in\Pi_\alpha^0\setminus\Sigma_\alpha^0$，以及补集 $C_\alpha=X\setminus D_\alpha\in\Sigma_\alpha^0\setminus\Pi_\alpha^0$，故互不包含。由 (20.2) 二者并被包含于 $\Delta_{\alpha+1}^0$。选择两个不交的、都与 $X$ 同胚的开闭柱 $V_0,V_1$，将 $D_\alpha$ 搬进 $V_0$，$C_\alpha$ 搬进 $V_1$，取二者的并 $A$，其余部分为空。这样的搬移可写成「取尾映射的原像，再与固定首位的开闭柱相交」，故保留原来的层。两部分在 $\Delta_{\alpha+1}^0$，因此其有限并也在这层。若 $A$ 是 $\Sigma_\alpha^0$，沿向 $V_0$ 添首位的连续嵌入取原像，便把 $D_\alpha$ 降成 $\Sigma_\alpha^0$；若 $A$ 属 $\Pi_\alpha^0$，用 $V_1$ 同样会把 $C_\alpha$ 降成 $\Pi_\alpha^0$。矛盾说明 $A$ 不在二者并中，包含确实严格。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 取 $[0^n1]$（$n\ge0$），它们两两不交且非空：任何一条序列的第一个 $1$ 只能出现在一个位置。对每份 $S\subseteq\mathbb N$，取 $\bigcup_{n\in S}[0^n1]$。不同的 $S$ 给不同开集，因为可在对称差中的一个柱内选测试序列。于是 Cantor 空间至少有与 $\mathcal P(\mathbb N)$ 一样多的开集，不可数。可数参数只能提供可数个截面，不能列尽，与这些截面的总表是否 Borel 无关。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 由命题 20.1，对每个 $j$ 选一个可数 $\alpha_j\ge1$ 使 $B_j\in\Sigma_{\alpha_j}^0$。置 $\gamma=\sup_j\alpha_j+1$（空族时任选一层），它可数且严格大于各 $\alpha_j$；(20.2) 给 $B_j\in\Delta_\gamma^0$。若一个固定 $\gamma$ 对所有可数族都可用，就特别适用于只含 $D_\gamma$ 的族。但定理 20.3 的 $D_\gamma$ 不在 $\Sigma_\gamma^0$，所以也不在 $\Delta_\gamma^0$，矛盾。限制的是一份已经指定的可数族，而非所有 Borel 集的全体。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 固定阶段 $s$，若前 $s$ 位全为一，则前 $s$ 个条件都已通过，$k_s=s$；否则 $k_s$ 是前 $s$ 位内第一个零位的编号（从零开始）。若前两位为一、第三位为零，则 $k_0=0,k_1=1,k_2=2$，以后永远为 $2$，输出为 $(1,1,0,0,\ldots)$。若全为一，则 $k_s=s$ 一直严格增加，输出全为一。有限检查能通过很久而最终停住，正是 (21.1) 用无穷次增加来表达的区别。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 取定理 20.3 的 $C_2=X\setminus D_2$，它在 $\Sigma_2^0(X)$ 而不在 $\Pi_2^0(X)$。由定理 21.2，有连续 $f$ 使 $C_2=f^{-1}(\mathrm{FIN})$。如果 $\mathrm{FIN}\in\Pi_2^0$，原像保层就强迫 $C_2\in\Pi_2^0$，矛盾。$\mathrm{FIN}\in\Delta_2^0$ 会特别给出这个错误的 $\Pi_2^0$ 表示，因而被同一反例排除。证明无需先确定 $\mathrm{FIN}$ 是不是稀少集合。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 「至少一行最终为零」是可数个 $\Sigma_2^0$ 行条件的并，仍为 $\Sigma_2^0$；「每行都有无穷多个一」是可数个 $\Pi_2^0$ 行条件的交，仍为 $\Pi_2^0$。连续复制映射 $z\mapsto (z,z,\ldots)$ 把任一个序列放进所有行：第一个集合的原像是 $\mathrm{FIN}$，第二个的原像是 $\mathrm{INF}$。由定理 21.2 与连续映射可复合，分别承接该层每个源集合，故前者为 $\Sigma_2^0$ 完全，后者为 $\Pi_2^0$ 完全。这里多一层同向量词并不会把层数抬高。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 由完全性，$D_3\in\Pi_3^0\setminus\Sigma_3^0$ 能规约到 $\mathrm{AllFin}$；故 $\mathrm{AllFin}$ 不可能在 $\Sigma_3^0$。但 $\mathrm{FIN}\in\Sigma_2^0\subseteq\Sigma_3^0$，$\mathrm{INF}\in\Pi_2^0\subseteq\Sigma_3^0$。若再规约到任一个，连续原像会使 $\mathrm{AllFin}$ 在 $\Sigma_3^0$，矛盾。对调行列的映射 $(Ta)_{ij}=a_{ji}$ 是连续、逆为自己的同胚；$a$ 每行最终零当且仅当 $Ta$ 每列最终零，反向同理。因此两种数组测试相互连续规约，而且由同一个连续双射完成。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 若连续映射有两个不同输出，必有一个坐标把它们分开。对这个坐标的两份开闭取值集合求原像，就把 $\mathbb R$ 分成两个不交、非空的开集，与连通性矛盾，故映射只能恒定。常函数对 $B$ 的原像不是空集就是整个定义域，因而不能给出非平凡的 $A$。若只要求 Borel 可测，从 $B$ 内、外各选一点 $b_{\rm in},b_{\rm out}$，按 $x\in A$ 取前者，否则取后者。任意开集的原像只可能是 $A$、其补集、空集或全空间，因 $A$ 为 Borel 而可测；$B$ 的原像确实是 $A$。这也解释了本章的连续完全性为何限定源空间类型。

</div>

## 第二十二章

[返回章末习题](22_analytic_sets_and_universal_measurability.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解答。** 因为 $A\subseteq B\cap B'\subseteq B$，交集仍是包络，故 $\mu(B\setminus B')=\mu(B)-\mu(B\cap B')=0$。交换 $B,B'$ 同样得到 $\mu(B'\setminus B)=0$，其并即对称差。若 Borel 集 $E\subseteq B$ 与 $A$ 不交，$A\subseteq B\setminus E\subseteq B$，引理 22.1 直接给出 $\mu(E)=0$。包络不唯一，但其中任何能明确用 Borel 条件判定的多余部分不占测度。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解答。** 先为每个 $A_n$ 选任意包络 $B_n$，再令 $C_n=\bigcap_{k\ge n}B_k$。由 $A_n$ 递增可知 $A_n\subseteq C_n\subseteq B_n$，故 $C_n$ 仍为包络。因为相交的约束随 $n$ 变少，$C_n$ 递增。其并是 $\bigcup_n A_n$ 的一个 Borel 覆盖，从而
$$
\mu^*(\bigcup_n A_n)\le\mu(\bigcup_n C_n)
=\lim_n\mu(C_n)=\lim_n\mu^*(A_n).
$$
反向是每个 $A_n$ 包含于总并所给的单调性。所用的测度连续性只作用在递增的 Borel 包络列上。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解答。** 空前缀有 $A_\varnothing=(0,1]$、$F_\varnothing=[0,1]$。对非空 $s$，首位固定为 $s(0)$，之后的任何数字都不影响关系，故 $A_s=F_s=[1/(s(0)+1),1]$。$0$ 虽在根包里，却未进入任意一条深度 1 的闭条目，因此无分支见证。$1/3$ 进入这个区间当且仅当 $1/3\ge 1/(s(0)+1)$，即 $s(0)\ge2$。选任一这样的首位，后面补任意无限数字都可，乃至直接取 $(2,0,0,\ldots)$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解答。** 取 Borel 测度
$$
\nu=\sum_{n\ge0}\frac{2^{-n-1}}{1+\mu_n(X)}\,\mu_n.
$$
各项权重为正，非负级数交换求和保持可数可加性，总质量不超过 $\sum_n2^{-n-1}=1$。应用定理 22.3 于 $\nu$，取得 Borel 夹逼 $B^-,B^+$ 与 $\nu$ 零集 $B^+\setminus B^-$。此差集在每一项上质量皆为零，否则加权和会大于零。于是同一夹逼对所有 $\mu_n$ 都成立。这里用可数列得到了一个兼顾各项的有限测度，没有对所有可能的测度作不可数求和。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解答。** 若 $x\in B^+\setminus B^-$，则以 $x$ 为原子的单位点质量 $\delta_x$ 是有限 Borel 测度，并且 $\delta_x(B^+\setminus B^-)=1$，矛盾。于是差集空，夹逼迫使 $A=B^-=B^+$ 为 Borel 集。定理 22.3 是「对每个测度存在一份夹逼」，本题的假设是「存在一份夹逼对每个测度有效」；次序不能交换。

</div>

## 第二十三章

[返回章末习题](23_compact_witnesses_and_lusin_for_analytic_relations.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解答。** 令 $K=A\cap\{0,\ldots,N-1\}$，$N=0$ 时取空集。有限集紧，且
$$
\mu(A\setminus K)\le\sum_{j=N}^\infty2^{-j-1}=2^{-N}.
$$
因为尾中每个点都有严格正的测度，遗漏尾部任一点都会使不等式严格；等号当且仅当 $A$ 包含整个尾集 $\{j:j\ge N\}$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解答。** 对每个 $r_n$ 取半径 $\varepsilon 2^{-n-3}$，从 $[0,1]$ 删去相应的相对开区间，令 $K$ 为余下的闭集，故紧。删除区间的总长度不超过 $\sum_{n\ge0}2\varepsilon 2^{-n-3}=\varepsilon/2<\varepsilon$。任何 $x\in K$ 都不等于任何 $r_n$；在 $K$ 上，对一个固定 $n$，两个取值域是分别位于阈值两侧的相对开集。于是每个二值坐标连续，进而 $u|_K$ 连续。这不要求所有阈值相互分离，甚至允许它们在 $[0,1]$ 内稠密。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解答。** 非空紧 $L$ 的首位集合是离散空间 $\mathbb N$ 中紧集，因而有限，存在最大值 $J$。每个 $(x,u)\in L$ 满足 $x\ge 1/(u(0)+1)\ge1/(J+1)$，于是 $\pi_X L\subseteq[1/(J+1),1]$，其测度不超过该区间长度。取
$$
 L=[1/(J+1),1]\times\{(J,0,0,\ldots)\}
$$
就是紧子集，最大首位为 $J$，且投影为完整区间，达到上界。$J=0$ 时区间退为点，测度等于零。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解答。** 若有这样的全域 Borel 函数，则 $S=\{x:(x,g(x))\in C\}$ 是 Borel，理由是 $x\mapsto(x,g(x))$ Borel 且 $C$ 闭。由 $C$ 的投影定义，$S\subseteq A$；要求在每个 $x\in A$ 成功又给出 $S\supseteq A$。于是 $S=A$ 与 $A$ 非 Borel 矛盾。推论 23.4 只要求固定 $\mu$ 后 $\bar\mu(A\setminus S)=0$，允许这个差集非空；且不同 $\mu$ 可得到不同的 Borel 函数。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解答。** 对 $x>0$ 取 $g(x)=(\lceil 1/x\rceil-1,0,0,\ldots)$，取 $g(0)$ 为零序列。首位为 $j\ge1$ 的正 $x$ 恰在 $[1/(j+1),1/j)$ 中，$j=0$ 的正 $x$ 只有 $1$；加上对 $0$ 的修改，这些原像都是 Borel。其他坐标全为常值，于是 $g$ Borel。对每个 $x>0$ 有 $x\ge 1/\lceil 1/x\rceil$，在关系中成功；对 $x=0$ 则任意有限首位都失败。所以成功集测度为 1。另一方面，练习 23.3 的上界显示任何一张非空紧图都严格达不到 1，空图也不能。达到测度最优不意味着全成功图是紧集。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**习题 24.1 解。** II 看见 I 第一手 $m$ 后，报 $m+1$ 即可，之后再怎样都不会令前两项相等。反推时，长度至少二的位置若前两项相等已经在 $K$，若不等，其所有后继也不可能进入 $W$。因而长度一的每个位置都还留有一个 II 的外部后继，所以在任何后继阶段不会加入；极限阶段也不会使它凭空加入。空前缀处 I 的所有后继都是这些外部位置，从而也不进入。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**习题 24.2 解。** I 第一手随意，第二次出手时照抄 II 刚报出的 $x_1$。对长度二的任意位置，轮到 I 选 $x_2$，其中一个后继直接进 $K=W_0$，但该位置本身并未决定胜负，故秩为一。长度一时轮到 II，其每个后继都恰为秩一，故秩为二。空前缀轮到 I，所有后继秩为二，因而它第一次进入 $W_3$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**习题 24.3 解。** 长度一的位置秩为 $\omega+1$，因此根首次在下一后继阶段加入，即秩 $\omega+2$，不是极限阶段 $\omega$。若限制 II 的首手 $n\le N$，长度二位置的秩仍为 $2n+1$，因为检查坐标后移的次数没变。所有这些秩的最大者是 $2N+1$，长度一位置首次在 $W_{2N+2}$ 加入，空前缀首次在 $W_{2N+3}$ 加入。有限限制把一次全称检查的无界等待变成了一个最大有限值。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**习题 24.4 解。** 若轮到 I 且有后继在 $W_\omega$，则该后继早在某个有限 $W_n$ 中，原位置不晚于 $W_{n+1}$ 加入。若轮到 II 且所有合法后继在 $W_\omega$，因它们有限多个，可对各自加入阶段取一个共同的最大有限上界 $n$，原位置也在 $W_{n+1}$ 中。故 $W_{\omega+1}=W_\omega$ 已稳定。定理中的 I 策略使整数秩步步严格下降；从有限秩 $r$ 出发，至多 $r$ 手便达到秩零，这个步数对所有对手走法统一。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**习题 24.5 解。** 只要发现了一个不在 $T$ 中的有限 II 子序列，已报出的有限历史就足以证实 I 赢，所以胜集是基本柱集的并。若 $T$ 有无限分支 $y$，II 可按顺序报告 $y_0,y_1,\ldots$，使所有有限子序列都在 $T$ 中，不论 I 怎样行动。若 $T$ 没有无限分支，每盘 II 的无限子序列都必须在某一步离开 $T$，所以 I 的任意策略都能赢。这不保证对所有对局存在统一的离开步数。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**习题 25.1 解。** 把 $(0,1)$ 中的有理数枚举为 $(q_j)_{j\ge1}$。I 在第 $j$ 次出手选一个闭包嵌在当前开集、满足直径限制且不含 $q_j$ 的小开基元素。因为单点闭且无内点，这总可做到；最终点不等于任何 $q_j$，故 I 赢。若目标换成有理数，II 用同样的枚举和避开策略，从 $U$ 内的首步开始逐个避开 $q_j$，于是把结果送到目标外。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**习题 25.2 解。** 若 $A$ 相对开且稠密，则 $U\setminus A$ 相对闭且稀薄，故 I 赢；事实上他第一次应答时就可把闭包整个放进 $A$。若开集 $A$ 不稠密，则 $U\setminus\overline A$ 非空相对开，II 可从其中选首步，任何后续结果都避开 $A$。只有稠密而不开时，补集不必稀薄，且稠密集本身可为贫集，例如 $(0,1)\cap\mathbb Q$，此时获胜的是 II。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**习题 25.3 解。** 在每个已选历史下，挑两两不交的极大应答族，每个应答只保留一份接续该历史的记录。应答并在父区域稠密，逐层并集在 $U$ 稠密开。其交中的点每层恰落在一项，而且这些项按历史树相接，故它是一个符合固定策略的结果。这给出余贫结果集，不以策略必胜为前提。

若不筛选，仅知道某点每一级可落进某个可能应答，并不知道这些应答接在同一条历史上。例如在 $U=(-1,1)$，用包含所有有理区间的可数基，可令允许的首步 $(-2^{-N-2},2^{-N-2})$ 对应期限 $N+1$，其他首步期限一。让 I 在期限前、且前一步含零时，应答包含零的小区间；第一次到期限便选择闭包避开零。对每个有限层，II 可取足够晚期限并持续选择含零的合法步，使零在该层出现在某个应答内；但每盘的期限都有限，任何一盘的最终点都不可能是零。因此直接把各层的全部应答并相交，确实可能错误加入一个不存在兼容历史的点。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**习题 25.4 解。** 闭集可用其开补集的可数基编码，故 Cantor 空间至多有连续统多个完美集。每个非空完美集都有连续统多个点：在每个局部非空小柱集中可再找两个不交的更小柱，使之各遇该完美集，二元分裂与闭性给出从 Cantor 空间到该集合的单射；反向基数界显然成立。将非空完美集沿不超过连续统初始序数的次序枚举。处理第 $\alpha$ 项时，前面选过的点少于连续统，因此可在当前完美集选两个此前未使用的点 $a_\alpha,b_\alpha$。令 $A$ 是所有 $a_\alpha$ 的集合；每个完美集含自己的 $a_\alpha$，也含永不被加入 $A$ 的 $b_\alpha$。由例 25.3，在整个 Cantor 空间起步的相应游戏不决定。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**习题 25.5 解。** 贫对称差限制在任一非空开 $V\subseteq U$ 后仍贫，所以 $A$ 在 $V$ 贫当且仅当 $A'$ 在 $V$ 贫；同理 $A$ 在 $U$ 余贫当且仅当 $A'$ 余贫。定理的两个判据因此对两目标给出同样的胜方或同样的不决定。具体策略却可以变：在没有孤立点的区间内先取 $A=U$，固定 I 的任一合法策略，选一盘遵循它的完整对局，记最终点为 $x$。把目标换成 $A'=U\setminus\{x\}$，改动只有一个贫单点，I 仍有必胜策略；原来的那份策略却能被刚才相同的对手走法打败。

</div>
