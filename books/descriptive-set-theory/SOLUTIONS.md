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


## 第二十六章

[返回章末习题](26_baire_one_functions_and_closed_separators.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 取 $u_n(x)=\min(1,n\max(0,\min(x+1,2-x)))$。有限最大、最小保持连续。在 $x=-1,2$ 及区间外，内层正部恒为零，故所有 $u_n$ 都为零；在区间内，$\min(x+1,2-x)>0$，从某项起 $u_n$ 恒等于一。极限在两个端点不连续，不可能是一列连续函数的一致极限。具体也可对任一声称一致逼近到误差小于 $1/3$ 的连续函数看左端：端点函数值小于 $1/3$，而内侧任意近处都要求大于 $2/3$，违反连续性。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 若 $\mathbf1_A$ 属于第一 Baire 类，则越过 $1/2$ 的上、下水平集恰为 $A$ 与 $X\setminus A$，由命题 26.1 均为 $F_\sigma$；取补就是要求的 $G_\delta$ 性。反过来，把 $A$ 与补集分别铺成两列递增闭集 $A_n,B_n$，可选 $u_n=\theta_{A_n,B_n}$。这些闭集不交，分母逐点严格正；若一份为空，用满足另一份要求的常函数，两者都空取零。固定 $x$ 后，若它在 $A$，最终始终在 $A_n$，故 $u_n(x)=1$；若不在则最终始终在 $B_n$，故 $u_n(x)=0$。这给连续的逐点逼近。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 抽取或重编号，使一致逼近列 $g_n$ 满足 $\sup_x|f(x)-g_n(x)|\le2^{-n}$。对任一实数 $t$，
$$
\{f>t\}=\bigcup_{n\ge1}\{g_n>t+2^{-n}\}.
$$
右侧若成立，则 $f\ge g_n-2^{-n}>t$。若左侧成立，选 $n$ 使 $2^{1-n}<f(x)-t$，就有 $g_n(x)\ge f(x)-2^{-n}>t+2^{-n}$。右边是 $F_\sigma$ 集的可数并；对 $-f$ 同理，故由实值判据得 $f$ 属于第一 Baire 类。

若把有理数枚举为 $r_1,r_2,\ldots$，令 $g_n=\mathbf1_{\{r_1,\ldots,r_n\}}$。每个有限集闭，故其指示函数由解 26.2 属第一 Baire 类；逐点极限却是例 26.4 的有理数指示函数，并不属于第一 Baire 类。这一列显然不一致收敛：每一步都有尚未列入的有理点产生误差一。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 对 $t>0$，集合 $\{f\ge t\}$ 只含有限个分母不超过 $1/t$ 的既约分数，因每个分母对应的分子也只有有限种可能。于是 $\{f<t\}$ 开，$\{f>t\}$ 有限，均为 $F_\sigma$。当 $t=0$ 时，前者空，后者是有理点的可数并；当 $t<0$ 时两者分别为空集、全空间。对每个实阈值都检验完毕，定理 26.2 给出所求。

若 $x$ 无理，则 $f(x)=0$。给定允许误差 $\eta>0$，使 $|f-f(x)|\ge\eta$ 的点只在上面一份有限集中，不含 $x$，可选邻域避开。这说明在每个无理点连续。若 $x$ 有理，任何相对邻域都含 $f=0$ 的无理点，而 $f(x)>0$，故不连续；端点也不例外。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 离散值域的四种开集原像为 $\varnothing,\mathbb R,(-\infty,0),[0,\infty)$，都为 $F_\sigma$。但 $\mathbb R$ 连通，连续映到离散两点空间只能是常函数，否则两个单点的原像给非平凡的开闭分割。若一列常函数逐点收敛，任意两点在每项的像都相同，极限仍为常函数，无法给出此处的跳跃。改用实值逼近，可以在两端值之间选连续过渡，如 $\max(0,1-n\max(0,-x))$；过渡值并不在离散两点空间中。因此实值结论不能直接移植。

</div>

## 第二十七章

[返回章末习题](27_oscillation_derivatives_and_countable_depth.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** 二值函数在一点每个邻域的直径都至少为 $\varepsilon$ 当且仅当邻域每次都碰到 $C$ 及补集，即此点在 $\partial C$。于是 $F^\varepsilon_1=\partial C$。$C$ 闭，故 $\partial C\subseteq C$，限制函数在第一轮留下的集合上恒为一；第二轮一定空。若 $C$ 开闭，其边界空，非空 $X$ 在第一轮就删空，故秩为一；否则边界非空，秩为二。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 除 $0,1$ 外，可选邻域完全落在同一段而不发生振荡。靠近 $0$ 可选邻域不碰 $1$，振幅恰为一，且每个更小邻域仍同时取两个端值。靠近 $1$ 同理得到振幅二。因而 $0<\varepsilon\le1$ 时 $F^\varepsilon_1=\{0,1\}$；$1<\varepsilon\le2$ 时 $F^\varepsilon_1=\{1\}$；$\varepsilon>2$ 时 $F^\varepsilon_1=\varnothing$。特别地，$f$ 的全空间值域直径虽为三，也不会在最后一种情况下留住任何点。第一轮剩余都是有限离散空间，第二轮均空。三个区间所对应的轮次依次为二、二、一。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** 初始包含显然。后继轮，限制空间的开邻域是 $C$ 与原空间某开邻域的交；一份小集合若在任意这样的邻域仍有大振荡，包含它的大集合也有。因此由上一轮包含得到下一轮包含，极限轮逐项取交。若 $C$ 也开，则对 $x\in C$ 可总选择原空间邻域包在 $C$ 内，从而当两份上一轮只相差 $C$ 外的点时，两种后继条件等价。仍由超限归纳，处处得到相等。严格的例子是 $C=\{0\}$、$X=\mathbb R$、$f=\mathbf1_{[0,\infty)}$ 和 $\varepsilon=1$：从 $C$ 出发一轮就空，原空间的第一轮却留下 $0$。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 在原模型中，外层的零点值为零，各块的中心值为一，中心附近的孤立点值为零。改动后每个块仍以同样方式保留中心、删掉孤立点；零的任意邻域仍含值为零的孤立点和值为一的中心，所以零依旧在第一轮留下。第一轮与原模型相同。但这次在第一轮剩下的集合上，中心和零都取一，第二轮直接变空。原来第一轮的剩余在零附近仍有两值，第二轮保留零，直到第三轮才空。故修改后 $\beta_1=2$，说明第一轮剩余集合相同而深度仍可不同。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** $K$ 可数，分块各自紧且由两两不交的区间夹住，这些区间只有零这一聚集点，故 $K$ 紧。任一原像都是闭单点的可数并，于是由定理 26.2 得第一 Baire 类。补换 $g_j$ 不改任一局部直径；各块开闭，其第 $k$ 轮剩余就是 $K_j$ 内部迭代的像。取任意有限轮 $k$，所有 $j\ge\max(1,k)$ 的块中心仍留着，值为一并趋于新零点。新零点值零，故由归纳一直留在每个有限轮。反过来，第 $j$ 块的所有点最晚在第 $j+1$ 轮删光。第 $\omega$ 轮取交恰只剩零，下一轮为空，得 $\beta_1=\omega+1$。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1** 每个 $1/j$ 与它前后有限相邻的点有正距离，可以用小区间将它和其余点分开；而任意零的邻域都含有充分靠后的 $1/j$。所以
$$
 K^{(0)}=K,\qquad K^{(1)}=\{0\},\qquad K^{(2)}=\varnothing .
$$
故最后非空层的秩为 $1$，该层点数为 $1$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2** 记第 $n$ 块为 $C_n=\{p_n\}\cup\{p_n+2^{-n-2}/j:j\ge1\}$。它是一个收敛列连同其极限，故紧，且包含于 $[p_n,5p_n/4]$。这些区间两两分离：第 $n+1$ 个的右端为 $5p_n/8<p_n$，并且全部区间逐渐聚向零。总体集合中的任意序列，要么有无穷项落在某个固定块（或等于零），从该处取收敛子列；要么能取块编号趋于无穷的子列，极限为零。因此集合紧。

每个 $C_n$ 在总体中闭开，且其导集只有 $p_n$；零也由 $p_n\to0$ 留在第一层。用 (28.2) 和上一题即得
$$
 K'=\{0\}\cup\{p_n:n\ge1\},\qquad
 K''=\{0\},\qquad K'''=\varnothing .
$$
末层数据为 $(2,1)$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3** $\{0\}$ 在 $K$ 中闭，故 $U=K\setminus\{0\}$ 相对开。因 $1/j\in U$ 趋于 $0\notin U$，$U$ 在 $K$ 中不闭。每个 $1/j$ 仍是孤立点，且 $U$ 在实直线中的唯一累积点为零。也就是说，取环境空间导集时
$$
 U'=\{0\},\qquad K'\cap U=\varnothing .
$$
相对开只保证 $U$ 内部的点可以局部判断，不能阻止累积点跑到 $U$ 的边界；此处的零就是漏掉的点。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4** 将定理 28.4 的 $K_n\subseteq[0,1]$ 平移成 $D_n=2n+K_n$（$n\ge0$），令 $F=\bigcup_{n\ge0}D_n$。每个有界区间只碰到有限多块，所以在任一有界开邻域内，$F$ 与有限个闭集的并相同；这说明 $F$ 闭。它可数且包含无穷的 $2n$，故无界，不紧。块间有正间隔，各 $D_n$ 在 $F$ 中闭开。

每个有限阶段 $k$，取 $n\ge k$ 即得 $D_n^{(k)}\ne\varnothing$，所以 $F^{(k)}$ 非空。反过来，每个 $x\in F$ 属于某一固定的 $D_n$，而第 $n+1$ 层在 $D_n$ 内已空，故 $x$ 不可能留在所有有限层的交里。因此
$$
 F^{(\omega)}=\bigcap_{k<\omega}F^{(k)}=\varnothing ,
$$
这是首次空层。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5** 设 $B=\{2\}\cup\{2+1/j:j\ge1\}$。由于 $C\subseteq[0,1]$ 且 $B\subseteq[2,3]$，两者在其并集 $F$ 里都是闭开块。$B'=\{2\},B''=\varnothing$。对 $C$，任意一点的三进制 $0,2$ 编码都可在充分靠后的位上换一个数字，得到不同而任意近的另一点；故 $C$ 无孤立点，且其本身闭。所以
$$
 F'=C\cup\{2\},\qquad F''=C,\qquad F'''=C.
$$
第一步去掉 $B$ 中的点列，第二步去掉 $2$，均是严格下降；完美核为 $C$，最早稳定层是 $2$。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 任取 $p$ 的开邻域 $U$。$K\setminus U$ 是紧子集，其中每点在 $K$ 中原已孤立，故它离散而紧，必有限。于是任意无重复枚举 $x_0,x_1,\ldots$ 最终都留在 $U$。这里非极限点确有无穷多，因为若 $K$ 有限，则无导点。定义 $n\mapsto x_n$ 和 $\omega\mapsto p$。有限序数处和孤立点处都没有连续性困难；序列的收敛说明该映射在 $\omega$ 连续，所以由紧到 Hausdorff 的连续双射得到同胚。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 在 $p$ 处取一个不含 $q$ 的闭开邻域 $U$，并令 $V=K\setminus U$。由 (28.2)，$U'=\{p\},V'=\{q\}$，且 $U,V$ 皆紧。上一题把 $U$ 识别为 $[0,\omega]$，把 $V$ 识别为另一个 $[0,\omega]$。在目标 $[0,\omega\cdot 2]$ 取闭开两块 $[0,\omega]$ 和 $(\omega,\omega\cdot 2]$；后者依次有 $\omega+1,\omega+2,\ldots$ 以及终点 $\omega\cdot2$，也就是一列孤立点收敛到一个极限点。把 $U,V$ 分别匹配这两块，便得所求同胚。其导集有两个点而上一题只有一个点，故不可能同胚。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** 目标区间中每个非零且非极限的点是后继，零也孤立；在终点以下，非零极限点恰为 $\omega\cdot n$（$n\ge1$）。每个此类点由前一个 $\omega$ 长的块从左逼近，终点 $\omega^2$ 由 $\omega\cdot n$ 从左逼近。所以
$$
 [0,\omega^2]'=\{\omega\cdot n:n\ge1\}\cup\{\omega^2\}.
$$
在第一导集里，相邻两个有限倍数之间没有其他导点，故每个 $\omega\cdot n$ 均孤立；无论终点左边取得多近，仍有许多这样的倍数。因此第二导集为 $\{\omega^2\}$，第三导集为空，末层数据为 $(2,1)$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 把第 $n$ 块记作 $C_n$。在任一有限阶段 $j$，后部编号 $n\ge j$ 的块还各有点；这些点聚向 $p$，故 $p$ 至少留到第 $j+1$ 层。第 $\omega$ 层于是包含 $p$，而固定的 $C_n$ 在第 $n+1$ 层已空，没有其他点能留到第 $\omega$ 层。因此末层是 $\{p\}$，秩为 $\omega$。

按 (29.2)，第零块序型为 $1$，其后块长 $\theta_n=\omega^n+1$（$n\ge1$）。对足够长的有限部分和，逐项小于 $\omega^{N+1}$（若最大编号为 $N$），由引理 29.1 整个部分和仍小于 $\omega^{N+1}<\omega^\omega$。反之含第 $N$ 块的部分和至少为 $\omega^N$。所以上确界等于 $\omega^\omega$；把 $p$ 接到总终点，得到 $[0,\omega^\omega]$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 令 $F$ 为有限离散的新增点集。在 $K\sqcup F$ 中，$K$ 和 $F$ 均闭开，且 $F$ 的第一次导集就为空，所以正序数层的所有导集都与 $K$ 的对应层相同。若 $K$ 无限且紧，则 $K'\ne\varnothing$，它的秩为正，末层数据已在这些正层内，因而由定理 29.2 得同胚。若 $K$ 有限，则两空间都离散且同胚必为双射；$F\ne\varnothing$ 时点数不同，故不同胚。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 两个 $S$ 副本在 $X$ 中都是闭开块，$f$ 在第一块为坐标投影、在第二块为常值，故连续。第一块的像是 $S$，第二块的像是 $\{2\}$，所以满射。在 $Y$ 中 $2$ 孤立，故 $Y'=\{0\}$；每个 $S$ 副本各有一个导点，所以
$$
 X'=\{(0,0),(0,1)\},\qquad f(X')=\{0,2\}.
$$
多出的像点 $2$ 的纤维是整个 $S\times\{1\}$，可数无限。这一塌缩不能用引理 30.1 的有限纤维逆向论证。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 令 $Y=[0,\omega]$，$X=Y\sqcup\{p\}$ 为紧空间的不交并。令 $f|_Y$ 为恒等，令 $f(p)=\omega$。两块闭开，故分块定义的 $f$ 连续；第一块保证满射。只有 $\omega$ 的纤维为两点 $\{\omega,p\}$，其余都是单点。这两点在 $X$ 中的秩分别为 $1$ 和 $0$。零层由满射性相等，第一层 $X'=\{\omega\}$ 恰映至 $Y'=\{\omega\}$，第二层及其后皆空。逐层等号要求每个目标点在对应层有原像，并不要求其整条纤维同时留在那一层。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 两个区间的末层数据分别是 $(2,1)$ 和 $(1,3)$。因 $2>1$，从 $[0,\omega^2]$ 到 $[0,\omega\cdot3]$ 可取
$$
 f(t)=\min\{t,\omega\cdot3\}.
$$
在 $[0,\omega\cdot3]$ 和 $[\omega\cdot3,\omega^2]$ 两闭块分别是恒等与常值，交点处相同，所以连续，并映满目标。反方向若为满射，目标的第二导集 $\{\omega^2\}$ 应有源的第二导集中的原像，然而后者已空。正方向亦不可能有限对一：若所有纤维有限，定理 30.2 要求非空的源第二导集的像等于空的目标第二导集。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 若 $f$ 是有限对一的连续满射，逐层等号令两空间首次空层相同，故 $\alpha=\beta$。在共同最后非空层，有一个从 $m$ 点集到 $n$ 点集的满射，所以 $m\ge n$。若所有纤维至多 $k$ 点，这个末层的满射也有同样的上界，故 $m\le kn$。

反过来，若秩相同且 $m\ge n$，把 $X$ 分成 $m$ 个非空闭开块，$Y$ 分成 $n$ 个。正秩时用第二十九章的末层分块，每块恰有一个最高秩点；零秩时分成单点。每个 $X$ 的块都与每个 $Y$ 的块同胚。把 $m$ 个源块分给 $n$ 个目标块，每个至少一个，并让每组的大小是 $\lfloor m/n\rfloor$ 或 $\lceil m/n\rceil$。将每个源块同胚至所分配的目标块，分块拼成连续满射。对任一目标点，每个分给它所在块的源块恰贡献一个原像。因而 $k=\lceil m/n\rceil$ 能达到，结合 $m\le kn$ 可知这是最小值。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 定义 $f(0)=0$，$f(j)=1/j$（$j\ge1$）。源离散，所以任一开集的原像都开，$f$ 连续且显然双射。零层等号成立；第一层中 $S'=\{0\}$，源的导集为空，故 (30.1) 首先在第一层失败。引理 30.1 需要从不同像点的原像中抽取收敛子列；这里像点 $1/j$ 趋于 $0$，原像 $j$ 却不可能在离散空间中有收敛子列。失败的是紧性条件，而不是映射的连续性或纤维大小。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 当两个坐标都非零时，可各用一个开集隔离，故这些点在 $S^2$ 中孤立。若某个坐标为零，只改变那一坐标便能得到趋于该点的不同点，所以
$$
 (S^2)'=(S\times\{0\})\cup(\{0\}\times S).
$$
在这个并集中，异于 $(0,0)$ 的点有一个非零坐标，可隔离那个非零坐标，使并集在所得矩形中只剩该点。原点却仍有坐标轴上的序列趋近，故 $(S^2)''=\{(0,0)\}$，第三导集为空。因因子中的零点秩为 $1$、其余秩为 $0$，这些层正与两因子点秩之和达到 $1,2,3$ 的点集相同。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** 记 $p=\omega^\omega$。由正规形定理及末层数据的实现，$X$ 只有 $p$ 的秩为 $\omega$，其余点的秩都是有限数。$S$ 只有 $\omega$ 的秩为 $1$，其他为 $0$。因此乘积点秩达到 $\omega$ 当且仅当其第一坐标为 $p$，而在这条纤维上仅 $(p,\omega)$ 达到 $\omega+1$。故
$$
 (X\times S)^{(\omega)}=\{p\}\times S,\qquad
 (X\times S)^{(\omega+1)}=\{(p,\omega)\}.
$$
若在 $(p,\omega)$ 处先写第二坐标秩 $1$，再作普通序数加法加第一坐标秩 $\omega$，只得到 $1+\omega=\omega$，比实际秩少一层。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 四点离散空间的末层数据为 $(0,4)$。先取 $X\times Y$，得 $(\omega+2,12)$。再与 $Z$ 相乘，自然和的 $\omega$ 项系数为 $1+2=3$、常数项为 $2+1=3$，点数乘上 $2$。末层数据是 $(\omega\cdot3+3,24)$，序数正规形为
$$
 [0,\omega^{\,\omega\cdot3+3}\cdot24].
$$
三因子的乘积与两次取积所得空间由坐标重组自然同胚，所以两次使用推论 31.3 不改变题目的空间。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 记 $M$ 的末层数据为 $(\gamma,k)$。若乘积与 $L$ 同胚，需要 $12k=60$，即 $k=5$；需要的秩满足
$$
 (\omega^2+\omega\cdot3+2)\oplus\gamma
   =\omega^2+\omega\cdot7+5.
$$
自然和对齐系数逐项相加，各项系数非负，因此 $\gamma$ 不能有二次项，也不能有右端没有列出的任何指数。一次项系数必须为 $7-3=4$，常数项为 $5-2=3$，所以 $\gamma=\omega\cdot4+3$。这两项差均为非负整数，故代回确实得到所需数据。按第二十八、二十九章，可取
$$
 M=[0,\omega^{\,\omega\cdot4+3}\cdot5],
$$
而任何可行的 $M$ 具有同样的末层数据，因而与它同胚。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 设 $X,Y$ 的末层数据是 $(\alpha,m),(\beta,n)$。若乘积与 $X$ 同胚，就有 $\alpha\oplus\beta=\alpha$ 且 $mn=m$。由自然和对第二个变量严格递增，$\beta$ 只能为零；由 $m>0$ 得 $n=1$。这恰好指 $Y$ 是单点。反之，取第一坐标就是与 $X$ 的同胚。若 $Y=[0,\omega]$，取第一坐标仍为连续满射，因为任意 $x$ 都出现在一条非空纤维上。但此时源的最高秩是 $\alpha\oplus1=\alpha+1$，比目标高一层；由定理 30.2，任何有限对一的连续满射都须保持第一次空层，不可能从这个乘积满射到 $X$。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** $E$ 是对角线和连续映射 $z\mapsto-z$ 的图之并，两者在单位圆的平方中都闭。映射 $f(z)=z^2$ 连续且满射到单位圆，而 $z^2=w^2$ 当且仅当 $z=w$ 或 $z=-w$，所以它是连续完整不变量。它给出从商到单位圆的连续双射，由商紧、靶 Hausdorff 得同胚。对任意开 $U$，饱和是 $U\cup(-U)$，仍开；因而 $q(U)$ 在商中开，$q$ 是开映射。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** $f(t)=\exp(2\pi it)$ 是连续满射，区间中只有 $0,1$ 这两个不同点具有同一像。因此它经端点商分解成到单位圆的连续双射；商紧，单位圆 Hausdorff，得到同胚。取区间的相对开集 $U=[0,1/4)$，其饱和为 $U\cup\{1\}$。它不含 $1$ 的任何相对开邻域，故不在原空间开。于是 $q(U)$ 在商中不开放，$q$ 不是开映射。商空间本身仍然可度量，只是这张商映射少了开性。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 若把 $X,Z$ 的两个商映射写成 $q_E,q_F$，积映射 $(x,z)\mapsto(q_E(x),q_F(z))$ 连续且满射。它恰好在两个坐标分别等价时取相同值，故诱导从新商到 $(X/E)\times(Z/F)$ 的连续双射。其源是紧空间 $X\times Z$ 的连续像，靶由定理 32.2 为两个紧 Hausdorff 空间的积，因此也是 Hausdorff。从紧空间到 Hausdorff 空间的连续双射为同胚。这给出的同胚在类上就是 $[(x,z)]\mapsto([x]_E,[z]_F)$。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 对 $0<t<1$，商点 $q(t)$ 的纤维是单点 $\{t\}$，所以任何右逆 $s$ 都满足 $s(q(t))=t$。取 $t_n=1/(n+2)$、$u_n=1-1/(n+2)$，从两端趋近。由 $q$ 连续，$q(t_n)$ 和 $q(u_n)$ 均趋于同一个端点商点 $y_0=q(0)=q(1)$。若 $s$ 连续，则 $s(q(t_n))=t_n$ 的极限 $0$ 必等于 $s(y_0)$，而 $s(q(u_n))=u_n$ 的极限 $1$ 也必等于 $s(y_0)$，矛盾。因此虽能给这个商连续编号，却不能连续地选回原来的代表。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 投影 $\pi_K:K\times F\to K$ 恰在同类上恒定。它把基本开矩形 $U\times V$（$V\ne\varnothing$）送成 $U$，故开；它于是把自然商同胚识别为 $K$。对任意 $f\in F$，在最大值乘积距离下，$(k,f)$ 离 $\{\ell\}\times F$ 至少为 $d_K(k,\ell)$；取对面的 $(\ell,f)$ 则恰达到该下界。所以每个 $(k,f)$ 的点距都是 $d_K(k,\ell)$，交换两纤维同理。Hausdorff 距离就是 $d_K(k,\ell)$。因此此例的纤维映射甚至保持这张商上的距离。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 轨道为 $\{x,-x\}$，在 $x=0$ 时退化为单点。映射 $x\mapsto|x|$ 连续，而且两个绝对值相同恰好意味着同轨道，故是连续完整不变量。横截集可取 $[0,\infty)$，与每一轨道恰有一个交点，特别地是 Borel 集。开集 $U$ 的饱和是 $U\cup(-U)$，其中 $-U=\{-u:u\in U\}$，因为群中只有恒等与反射两个变换。反射是同胚，所以这个并仍是开集。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** $(x,y)$ 的等价类为 $\{x\}\times Y$，在积空间中闭。若 $U\subseteq X\times Y$ 开，其饱和是 $\pi_X(U)\times Y$；积拓扑的基本开矩形在第一坐标投影为开集，所以 $\pi_X(U)$ 开，从而这个饱和也开。固定任意 $y_0\in Y$，令 $s(x,y)=(x,y_0)$，它连续，属于相同纤维，且不依赖 $y$，故是一个类内恒定的连续选择。相应横截集为 $X\times\{y_0\}$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 任取非空开 $U\subseteq\mathbb R$ 及 $x\in\mathbb R$。轨道 $x+\mathbb Q$ 稠密，所以命中 $U$；因此 $x\in E[U]$，即 $E[U]=\mathbb R$。每个轨道都命中每个非空基开集，编号表全为同一值。然而每条轨道只是一个可数集合，且由于稠密而不是闭集；例如 $0$ 与 $\sqrt2$ 不同轨道。定理 33.1 用「闭集由开基命中表决定」这一步区分不同类，此处命中表只能认出相同的闭包，不能区分这些稠密而不同的轨道。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 对 $a>0$，给 $(a,i)$ 选代表 $(a,0)$；对两个 $a=0$ 的点各选自身。两块 $\{a>0\}$ 和 $\{a=0\}$ 都是 Borel 集，选择分别由连续的坐标公式给出，因而 Borel。若类内恒定的 $s$ 连续，则对每个 $n$ 有 $s(1/n,0)=s(1/n,1)$。此共同值列由第一列的连续性须趋于 $s(0,0)=(0,0)$；由第二列的连续性又须趋于 $s(0,1)=(0,1)$。这两个不同极限在度量空间中不可能同时存在，故没有连续选择。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 取横截集
$$
 T=(\mathcal N\times\{\bot\})\cup(U\setminus C).
$$
第一项每个第一坐标取一个代表，正好命中 $W$ 中的所有等价类；第二项逐一包含在 $W$ 外的所有单点类。两项都 Borel。饱和恰为 $U\cup(P\times\{\bot\})$，其中 $P$ 是第三章的解析非 Borel 集。第二项是 $P$ 在连续投影下的原像与开闭集 $\mathcal N\times\{\bot\}$ 的交，故解析；第一项开，因而也解析。并集解析，却不是 Borel：若是 Borel，则沿连续映射 $x\mapsto(x,\bot)$ 取原像就会得到 Borel 集 $P$，矛盾。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解答 34.1。** 在 $X$ 中，两个颜色集的闭包分别为 $A\cup\{0\}$ 与 $B\cup\{0\}$，因为正的倒数点都是孤立点，而两列都趋于 $0$。故 $F_1=\{0\}$。从该层再取导数时，两色都不出现，所以 $F_2=\varnothing$。两个分隔集可分别取 $A$ 与 $A\cup\{0\}$；$X$ 是可数度量空间，每个子集以及它的补集都是可数个闭单点之并，因此两个候选都是 $\Delta^0_2$。在 (34.3) 的构造中，零点在最后一轮不紧贴任何一种剩余颜色，这也解释了为什么可把它划到任一边。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解答 34.2。** 若两集合相交，则 $\sqrt2$ 为两个有理数之差，矛盾。它们都可数，故各自是闭单点的可数并；也都稠密，因为有理数在实线上稠密，平移保持稠密。于是 $D_{A,B}(\mathbb R)=\mathbb R$，第一层已经稳定，不能删空。定理 34.2 排除了 $\Delta^0_2$ 分隔。每组自身是 $F_\sigma$，并不意味着存在一个同时有 $F_\sigma$ 补集的分隔集。实际上，$A$ 本身就是一个单方面 $F_\sigma$ 的分隔，但它的补集不是 $F_\sigma$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解答 34.3。** 初值满足 $G_0=Y=F_0\cap Y$。若 $G_\xi\subseteq F_\xi\cap Y$，则对颜色 $A$ 有
$$
 \operatorname{cl}_Y(G_\xi\cap A)\subseteq Y\cap\operatorname{cl}_X(F_\xi\cap A),
$$
对 $B$ 同理。两式取交得到后继层的包含，极限步取交也保持包含。若 $Y$ 开，则对任意 $S\subseteq X$ 有 $\operatorname{cl}_Y(S\cap Y)=Y\cap\operatorname{cl}_X S$：在 $Y$ 中的点可用完全缩在 $Y$ 的开邻域来检验。这样从归纳等式出发，后继步的两条闭包比较也是等式，极限步自然保持等号。严格例：$X=\mathbb R$，$A=(0,\infty)$、$B=(-\infty,0)$，取闭子空间 $Y=\{0\}$。此时 $G_1=\varnothing$，而 $F_1\cap Y=\{0\}$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解答 34.4。** 从 $G_0=f^{-1}(F_0)$ 开始。归纳假设给 $G_\xi\cap f^{-1}(A)\subseteq f^{-1}(F_\xi\cap A)$，所以由连续性
$$
 \operatorname{cl}_Y(G_\xi\cap f^{-1}(A))\subseteq
 f^{-1}\bigl(\operatorname{cl}_X(F_\xi\cap A)\bigr).
$$
右边是包含待取闭包集合的闭集；对 $B$ 同理。取交即得后继步；原像与交交换，故也有极限步。仍取 $A=(0,\infty)$、$B=(-\infty,0)$。若非空 $Y$ 上的 $f$ 恒为 $0$，两色的原像都为空，所以 $G_1=\varnothing$；但 $F_1=\{0\}$，右边 $f^{-1}(F_1)=Y$，包含严格。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解答 34.5。** 固定任一闭层 $F$，有限并的闭包满足 $\overline{F\cap(A\cup E)}=\overline{F\cap A}\cup\overline{F\cap E}$。新添项与 $\overline{F\cap B}$ 不交，因为两者分别包含于 $\overline E$ 与 $\overline B$。所以对任意这样的 $F$，新旧导数值相同。从共同的初值归纳，后继与极限的所有层都相同。若去掉闭包不交的条件，可取 $X=\mathbb R$、$A=\varnothing$、$B=\mathbb R\setminus\{0\}$，原导数第一轮即空。加入 $E=\{0\}$ 后，两色闭包相交在 $\{0\}$，第一轮保留它，第二轮才空。两种情形的颜色集始终不交，改变来自其闭包碰到一起。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解答 35.1。** 长度一为奇，选偶编号的层 $0$，所以 $D_1(U)=U_0$。长度二为偶，只选奇编号的层 $1$，所以 $D_2(U)=U_1\setminus U_0$。长度三再选偶编号的层 $0,2$，故
$$
 D_3(U)=U_0\cup\bigl(U_2\setminus(U_0\cup U_1)\bigr)
       =U_0\cup(U_2\setminus U_1).
$$
代入题设，依次得到 $(0,1)$、$[1,2)$、$(0,1)\cup[2,3)$。第一次被覆盖的位置不因后面又被覆盖而改变，例如点 $1$ 初次进入 $U_1$，在长度三的表达式中被排除。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解答 35.2。** 在原来已覆盖的点上，首次出现的位置 $\xi<\alpha$ 不变。由于 $\pi(\alpha+1)=1-\pi(\alpha)$，原来满足选层条件的点现在不满足，反之亦然。原来未覆盖的点在追加后首次位于第 $\alpha$ 层；它们因 $\pi(\alpha)\ne\pi(\alpha+1)$ 而全被选入。新选集因此是原选集的补，而不只是原来已覆盖部分内部的补。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解答 35.3。** 因 $2\cdot\omega=\sup_{n<\omega}2n=\omega$，所以 $2\cdot(\omega+2)=\omega+4$。另一顺序为
$$
 (\omega+2)\cdot2=(\omega+2)+(\omega+2)=\omega\cdot2+2,
$$
这里用 $2+\omega=\omega$。证明中使用第一种顺序，目标 $\omega+4$ 为偶。当 $\xi=\omega$，两位置为 $\omega,\omega+1$，对应先删颜色 $0$ 再删 $1$；当 $\xi=\omega+1$，两位置为 $\omega+2,\omega+3$，仍先删 $0$ 再删 $1$。在极限位置 $\omega$，余集先由前面各层取交；许可颜色仍按末端有限部分为零判定。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解答 35.4。** 每个 $y_{n,m}$ 是孤立点：固定 $n$ 后，可用横坐标的间隔排除别的列，再用纵坐标间隔排除本列其他点。$X$ 紧，因为列号趋于无穷时两个坐标都趋于零，在任一固定列里叶点的唯一极限是 $x_n$。取 $U_0=\{y_{n,m}:n,m\ge1\}$、$U_1=X\setminus\{o\}$，两者递增且开，并有 $D_2(U)=U_1\setminus U_0=A$。第一次对称取导数，所有孤立叶点都被删；每个 $x_n$ 由本列叶点逼近，$o$ 由各列中心逼近，同时 $o$ 自身就不在 $A$。所以 $F_1=A\cup\{o\}$。在这一层各 $x_n$ 都成了孤立的 $A$ 点，只有 $o$ 同时靠近两色，故 $F_2=\{o\}$；$F_3=\varnothing$。因此由长度 $\alpha=2$ 给出的上界 $\alpha+1=3$ 确实取到。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解答 35.5。** 对连续 $f:Y\to X$，每个 $f^{-1}(U_\xi)$ 开且仍递增。原像同时保持并和差，由 (35.1) 得
$$
 f^{-1}(D_\alpha(U))=D_\alpha\bigl((f^{-1}(U_\xi))_{\xi<\alpha}\bigr).
$$
例如在 $\mathbb R$ 取 $A=\{0\}$，第一次对称余层为 $\{0\}$，第二次为空；但 $A$ 不是开集，故不在 $\mathsf D_1(\mathbb R)$。这里有必要按指定目标的奇偶运行 (35.2)，不能只把对称导数的最后一层拿来比较。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 约定排列从右到左作用。$H_1=\{e,(23)\}$，所以 $g_0H_1=\{(123),(12)\}$；这两个排列都把 $1$ 送到 $2$。若仍用 $H_1$ 却换到左边，则 $H_1g_0=\{(123),(13)\}$，其中 $(13)$ 把 $1$ 送到 $3$，所以不对。终点稳定子为 $H_2=\{e,(13)\}$，从而 $H_2g_0=\{(123),(12)\}$，与正确纤维相同。左右写法可以等价，但必须相应地换成终点或起点的稳定子。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 若 $A\subseteq G$ 开，则 $q_x^{-1}(q_x(A))=AH_x=\bigcup_{h\in H_x}Ah$ 开。由商拓扑定义，$q_x(A)$ 开，因此 $q_x$ 是开映射。由 (36.2) 诱导的双射记为 $\theta:G/H_x\to Y_x$。因为 $\theta q_x=p_x$ 连续，且 $q_x$ 是商映射，$\theta$ 连续。若 $p_x$ 开，任一商开集 $B$ 的像 $\theta(B)=p_x(q_x^{-1}(B))$ 就开，所以 $\theta$ 是同胚。反过来，若 $\theta$ 为同胚，则 $p_x=\theta q_x$ 是两开映射的复合，因而开。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 映射 $t\mapsto e^{2\pi i t}$ 在 Borel 域 $[0,1)$ 上是连续双射，由 Lusin–Souslin 其逆 Borel，且这个逆就是所求的一份传送元。若另有连续的 $r:\mathbb T\to\mathbb R$ 满足 $e^{2\pi i r(z)}=z$，则函数 $t\mapsto r(e^{2\pi i t})-t$ 在 $[0,1]$ 上连续且只取整数，故为常值。它在 $t=0$ 给出 $r(1)$，在 $t=1$ 给出 $r(1)-1$，矛盾。故困难不只是 $[0,1)$ 的接缝放错了位置，而是没有全局连续选择。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 关系是 $E=\bigcup_{q\in\mathbb Q}\{(x,y):y-x=q\}$。每一项是连续函数 $(x,y)\mapsto y-x$ 对单点的原像，闭，所以 $E$ 为 $F_\sigma$。取有理数列 $q_j\to\sqrt2$，则 $(0,q_j)\in E$，而极限 $(0,\sqrt2)$ 不属于 $E$，所以 $E$ 不闭。固定任一 $x$，截面 $E_x=x+\mathbb Q$ 仍是可数个闭单点之并；关系不闭并不会影响这些 Borel 截面的存在。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 把一个排列 $g$ 写成一对 $(g,g^{-1})$，放在 $(\mathbb N^{\mathbb N})^2$ 中。满足 $g(h(n))=n$、$h(g(n))=n$ 对全部 $n$ 成立的对 $(g,h)$ 组成闭集：一个反例只需要确定有限个取值。故所得空间 Polish。取逆交换两坐标；求两个给定排列的复合及其逆在任意有限组输入处的值，也只需要读取因子及其逆的有限组值，所以群操作连续。

图空间是可数个二点离散空间的乘积，Polish。对每个固定边指标 $\{i,j\}$，重编号后是否有边，由输入图在 $\{g^{-1}(i),g^{-1}(j)\}$ 的值决定。给定一个排列，先限定它的逆在 $i,j$ 处的两个值，再限定输入图的那一位，便保证输出该位不变。有限多个这样的检查足够决定输出中的任一基本开邻域，所以作用连续。固定一张图 $A$，与它同构的编号图正是 $S_\infty A$；定理 36.1 给出它在图空间中 Borel，而不是在这道题里给出一个适用于所有图的共同同构分类器。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** 在根下面为每个 $m\ge1$ 放一个编号 $m$ 的孩子，第 $m$ 个孩子再沿一条长度有限的通道延伸，使该通道最深恰到第 $m$ 层。这棵树每层都有结点，但选下根的任何一个孩子之后，深度就有界，所以没有无限支。引理 37.3 不允许这个问题：固定待检验的点 $z$ 与固定父结点，若 $z$ 落在该结点某个子开集，就属于候选并集 $B$，可以在 $B$ 中找到 $z$ 属于某个 $\operatorname{int}_B F_N$ 的邻域，排除后面所有批次；每一早期批次有限。若 $z\notin B$ 则没有任何孩子留下。故点检验后的树是有限分支，选择仍有任意深后代的孩子才有保证。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 让 $G$ 连续作用在 $K$ 上，定义 $g\cdot k=\phi(g)k$。同态性质给出作用律，群乘法和 $\phi$ 的连续性给出作用连续。满射性使单位元 $e_K$ 的轨道恰为整个 Polish 空间 $K$，轨道映射 $g\mapsto g\cdot e_K$ 正是 $\phi$。定理 37.2 于是说明 $\phi$ 开。若再单射，它是连续开双射，逆连续，故为拓扑群同构。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** 给开集 $A\subseteq G$，先取 $AH_x$，它是开集且与 $A$ 有同一个轨道像。其补 $F=G\setminus AH_x$ 闭而紧。由于 $AH_x$ 是全部相关陪集的并，$p_x(F)=Y_x\setminus p_x(A)$，不会有一个陪集一部分落在 $F$、另一部分落在 $A$。$p_x(F)$ 紧，故在 Hausdorff 空间 $Y_x$ 中闭，得 $p_x(A)$ 开。整个 $Y_x$ 是紧群经连续映射的像，在 Hausdorff 的 $X$ 中同样紧且闭。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** 稳定子是 $\{0\}$，因此商 $G/H_x$ 就是离散的 $\mathbb Q$；但 $Y_x=x+\mathbb Q$ 的相对拓扑没有孤立点，因为每个有理数可以在通常实数距离下由其他有理数逼近。逆 $y\mapsto y-x$ 到离散的 $\mathbb Q$ 是 Borel 的：任一开集合的原像是可数个单点之并。若这个逆在某个 $y$ 连续，值域开集 $\{y-x\}$ 就应在 $y$ 的某个轨道邻域包含该逆的所有值。逆为单射，所以这个邻域只能是 $\{y\}$，违反没有孤立点。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** $x>0$ 的轨道为 $(0,\infty)$，$x<0$ 的为 $(-\infty,0)$，两者都是开而不闭的 $G_\delta$ 集；$g\mapsto gx$ 在这些情形给出从 $\mathbb R_{>0}$ 到相应半轴的同胚，所以开。$x=0$ 的轨道是单点 $\{0\}$，闭且是 $G_\delta$（例如用 $(-1/n,1/n)$ 取交），但它不是 $\mathbb R$ 的开集。到单点的满射当然开到这个单点的相对拓扑：非空开集的像就是整个单点。这恰好把“轨道映射开”和“轨道是环境开集”区分开来。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** 离散空间的任何非空子集都含非空开集（它自己已经开），所以没有非空的无处稠密集，唯一稀少集为空。在非空离散 $U$ 里，“不稀少”恰是非空，“余稀少”恰是整个 $U$。对固定 $x$ 的命中截面应用这一点，就分别得到存在一个群元和所有群元两个条件。特别地，离散可数群的普通饱和是可数个 Borel 平移的并，当然 Borel；§38.3 的群是积拓扑下的 $\mathbb Z^{\mathbb N}$，不是可数离散群。非空截面在那个群中可以稀少。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 单独固定 $x$，它的命中截面是 $(-1,1)\cap[-x,\infty)$。若 $x>-1$，这个集合含一个非空开区间，故不稀少；若 $x\le-1$，截面为空。特别地 $x=-1$ 需要 $g\ge1$，$U$ 中不存在这种群元。因此 $A^{\Delta U}=(-1,\infty)$。若 $x\ge1$，$U$ 的每个元素都满足 $x+g\ge0$，故截面为整个 $U$；若 $x<1$，补集含一个非空开区间，不能稀少。所以 $A^{*U}=[1,\infty)$，右边这个阈值处确实成立。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 在 $x=0$，$A$ 与 $B$ 的命中截面分别为 $(0,1)$ 与 $(-1,0)$，两者都不稀少；但交的命中截面空，所以 $(A\cap B)^{\Delta U}$ 不含 $0$，而 $A^{\Delta U}\cap B^{\Delta U}$ 含 $0$。两份截面的补各含一个非空区间，故都不余稀少，但 $A\cup B$ 的命中截面是 $U\setminus\{0\}$，其补为无处稠密单点；因此 $0$ 属于 $(A\cup B)^{*U}$，却不属于 $A^{*U}\cup B^{*U}$。对应的正向律用的是稀少集对于可数并的封闭：一列截面的并不稀少就至少有一项不稀少；取补可得一列截面之交余稀少当且仅当各项余稀少。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 对每个固定的 $i$，令 $D_i=\bigcup_{j\ne i}A_j$。它是可数个不变解析集的并，所以仍不变且解析；按假设与 $A_i$ 不交。定理 38.2 给不变 Borel 集 $C_i$，包含 $A_i$ 且不交 $D_i$。这些 $C_i$ 在所有 $A_j$ 之外仍可能重叠。令 $B_i=C_i\setminus\bigcup_{j<i}C_j$，得一列两两不交的不变 Borel 集。对固定 $i$，此前每个 $C_j$ 都避开 $A_i$，所以切掉它们并不会删掉 $A_i$，因而 $A_i\subseteq B_i$。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 群离散，故 $A^{\Delta\{u\}}=\{u^{-1}\}$。于是 $A^{\Delta U}=\{(12)\}$，而将它在 $h$ 下取原像得到 $\{(23)(12)\}=\{(132)\}$。另一方面，$Uh=\{(12)(23)\}=\{(123)\}$，其变换返回逆元 $(132)$，与前式一致。若误取 $hU=\{(23)(12)\}=\{(132)\}$，变换返回的却是 $(123)$。可见 $g(hx)$ 中原本变化的群元 $g$ 必须右乘固定的 $h$，不能因为讨论的是左作用就把 $U$ 左移。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 先用 $g^{-1}=(12)$，得到 $g^{-1}B=\{2\}$；再用 $h^{-1}=(23)$，得到 $h^{-1}(g^{-1}B)=\{3\}$。这等于 $(gh)^{-1}B$，因为 $(gh)^{-1}=h^{-1}g^{-1}$。若误作 $(hg)^{-1}B$，就是先用 $h^{-1}$ 仍将 $1$ 固定，再用 $g^{-1}$ 得到 $\{2\}$。对拓扑的拉回作用用相同的次序：先看 $g$ 的原像拓扑，再在 $h$ 下拉回，组合是 $gh$，不是 $hg$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** 记被单独切开的非空有限整数集为 $F$，取其中最大元 $m$。单点 $\{m\}$ 是新开集；平移 $x\mapsto x-1$ 下它的原像 $\{m+1\}$ 却不开放，因为 $m+1\notin F$，在余下部分的通常相对拓扑中不是孤立点。因此至少这一个整数平移不连续。如果把全部 $\mathbb Z$ 切开，则拓扑是离散 $\mathbb Z$ 与 通常相对拓扑的 $\mathbb R\setminus\mathbb Z$ 的不交和。每个整数平移保持这两部分，在第一部分是离散空间的双射，在第二部分仍是通常平移的限制，所以成为同胚。只孤立有限个点并不能让这份开集条件对整数平移封闭。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 记对合为 $T$。它与恒等只在有限集 $\{0,1\}$ 上不同，因此任意 Borel 集的 $T$ 原像也只改变有限多个点，仍是 Borel；$T=T^{-1}$，故是 Borel 双射。取 $x_n=1/(n+2)$，则 $x_n\to0$ 且 $T(x_n)=x_n\to0$，但 $T(0)=1$，不连续。新拓扑把 $\{0\}$、$\{1\}$、$\mathbb R\setminus\{0,1\}$ 三块取不交和，余集保留通常相对拓扑。余集是实线的开 Polish 子空间，两单点也 Polish，有限不交和 Polish。$T$ 交换两块单点并在第三块恒等，所以是同胚。任何新开集是原 Borel 的三块相对开集之并；原开集还开，故 Borel 集保持。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 取实数轴的一组可数基，例如所有有理端点开区间。把这些基开集的 $f$-原像与另一个指定的 Borel 集放在同一份可数清单，应用定理 39.1。每条指定集合开闭，且基上的原像都开，故 $f$ 连续。群作用的点值映射没有改变，因而编号相同当且仅当同轨的条件仍成立。反过来，若细化后存在连续完整不变量，它对新拓扑 Borel；而定义域的两种拓扑有完全相同的 Borel 集，所以它已经是原先模型的 Borel 完整不变量，矛盾。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 令原群拓扑为 $\tau$，作用空间的较细拓扑为 $\rho$。若作用连续，固定作用点为单位元 $e$，轨道映射 $g\mapsto ge=g$ 是从 $(G,\tau)$ 到 $(G,\rho)$ 的连续恒等映射。所以 $\rho$ 中每个开集原本就在 $\tau$，即 $\rho\subseteq\tau$。由于还假设 $\rho$ 较细，必有等号。可数离散群的自身左平移例中，$\tau$ 已是离散拓扑，所有子集本来就是开闭的，不需要也不可能再细化；这与定理 39.1 没有冲突。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** $\mathbb Q$ 可数，而且每个实单点闭且没有内部，故它在 $\mathbb R$ 中稀少。所有开集均合格，$U_S=\mathbb R$，而 $H_S=S=\mathbb Q$，不同于闭包 $\mathbb R$。对 $S=\mathbb R\setminus\mathbb Q$，任一非空开集 $V$ 上的 $S\cap V$ 都余稀少而不稀少，否则把同时稀少的 $\mathbb Q\cap V$ 加回会使 $V$ 稀少。故 $U_S=\varnothing$、$H_S=\mathbb R$。本例碰巧等于闭包，原因是 $S$ 余稀少，而不是因为包络定义取闭包。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** $H\cap E$ 包含 $S$，由于 Baire 性质对有限交封闭，它仍有 Baire 性质。若 $D\subseteq(H\cap E)\setminus S$ 有 Baire 性质，则也属于 $H\setminus S$，原包络的性质使 $D$ 稀少。取 $S=\varnothing$、$H=\varnothing$、$E=\mathbb R$。两者都有 Baire 性质，也都包含 $S$；但 $H\cup E=\mathbb R$ 自身就是一个与 $S$ 不交的非稀少 Baire 子集，故并后不再是包络。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 固定分支 $b$。若 $x$ 属于所有 $A_{b{\upharpoonright}n}$，则对每个 $n$、每个 $t\preceq b{\upharpoonright}n$，都有 $t=b{\upharpoonright}|t|$，所以 $x\in A_t$，从而 $x\in A'_{b{\upharpoonright}n}$。若 $x$ 属于全部新集合，由 $A'_{b{\upharpoonright}n}\subseteq A_{b{\upharpoonright}n}$ 立刻得到反向。两边在每条既定分支上是同一个集合，因此对所有分支取并仍相同；无需找一批同时有效的分支或同时作见证选择。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** 若投影点列 $x_n\to x$，为每个 $n$ 取对应 $b_n\in2^{\mathbb N}$。紧性给收敛子列 $b_{n_j}\to b$；由 $C$ 闭，$(x,b)\in C$，故 $x$ 在投影中。非紧情形取
$$
 C=\{(1/(n+1),b):n\in\mathbb N,\ b\in\mathbb N^\mathbb N,\ b(0)=n\}.
$$
给定任何 $(x,b)\notin C$，固定首位 $n=b(0)$ 的柱集，并在第一坐标避开 $1/(n+1)$，即得避开 $C$ 的开邻域。因此 $C$ 闭，其第一投影却只有 $1,1/2,\ldots$，不含极限 $0$。这里锁定首位正好暴露了见证随 $n$ 走远的原因。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** 若 $x$ 不在任何 $D_s$，从 $x\in H_\varnothing$ 出发，反复选择最小的含 $x$ 的子包络，所得分支每层都让 $x$ 落在对应 $A_s$，于是 $x\in\mathcal A(A_s)$，矛盾。反例取 $X=\mathbb R$；令根和前缀 $(0)$ 的 $A_s$ 都等于 $\mathbb R$，对长度至少二的全零串取 $A_s=\mathbb R\setminus\{0\}$，其余取空集。所有非空的 $S_s$ 都是 $\mathbb R\setminus\{0\}$，可用 $\mathbb R$ 作包络，再按证明和各 $A_s$、父包络取交。根与 $(0)$ 的包络皆为 $\mathbb R$，故 $D_\varnothing=\varnothing$；深一层的 $D_{(0)}=\{0\}$，结果恰在这里排除 $0$。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** 加法性给 $f(0)=0$、$f(-x)=-f(x)$；递次相加得 $f(n)=nf(1)$ 对所有整数 $n$ 成立。对正整数 $m$，$mf(n/m)=f(n)=nf(1)$，所以 $f(n/m)=(n/m)f(1)$。由定理 41.2，$f$ 连续。取有理数列 $q_k\to x$，则 $f(x)=\lim_k f(q_k)=\lim_k q_kf(1)=xf(1)$。没有 Baire 可测性时，单从在有理数上的公式不能把结论传到实数。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 假设子群 $A$ 有 Baire 性质且不稀少，引理 41.1 给 $A^{-1}A=A$ 含单位元开邻域 $W$。对每个 $a\in A$，$aW$ 是在 $A$ 内的开邻域，故 $A$ 开；它的每个左陪集也开，所以补集开，$A$ 闭。若它稠密，则闭性迫使 $A=G$，与是真子群矛盾。因此具有 Baire 性质的稠密真子群必稀少；对一个已知不稀少的稠密真子群，正是 Baire 性质的假设必失效。证明没有以稠密为余稀少。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 离散域使每个映射连续，指数加法公式给同态；若两个像相同，差值 $(n-m)\alpha$ 为整数。无理性迫使 $n=m$，故单射。把单位圆边界按角度参数分成 $N$ 个等角半开段，比较 $0,1,\ldots,N$ 的像，有两个不同像在同一段。它们的商是某个非零整数的像，不是单位元，但到单位元的角距不超过 $2\pi/N$。所以像在其子空间拓扑下，单位元不是孤立点；离散源的 $\{0\}$ 开，像中的这个单点却不开，逆映射不连续。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 核为 $\{0\}\times\mathbb R$；两点落在同一陪集恰当其第一坐标相同，故陪集是竖线 $\{x\}\times\mathbb R$。商同构把竖线送到 $x$，其与商映射复合就是连续投影，故它连续。若商空间集合开，其在 $\mathbb R^2$ 中的原像 $O$ 开。任取 $x\in f(O)$，选 $(x,y)\in O$，在 $O$ 内取一个包含它的开矩形；该矩形投影包含 $x$ 的开区间。因此 $f(O)$ 开，商同构也开，于是是同胚。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 源离散，原像对每个开集都开；恒等底集映射显然满射。但源的单位元单点 $\{0\}$ 开，它在通常有理数拓扑下不再开，因为 $0$ 的任何相对邻域都有别的有理数。若在开映射证明中取 $U=\{0\}$，其像也是单点，且为无处稠密；它的可数个平移仍能覆盖整个目标 $\mathbb Q_{\mathrm{usual}}$，它在自身中就是稀少的。因此“可数平移覆盖推出像不稀少”的步骤正好失效。离散的可数源是 Polish，而目标不满足定理所需的 Baire 性质。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1** 取 $x=(a,b,b,b,\ldots)$，而 $y=(a,b,a,b,\ldots)$。它们的值域都为 $\{a,b\}$，但 $a$ 在 $x$ 中只出现一次，在 $y$ 中出现无穷多次，置换不能改变这个数目。作 $L$ 后，原名单中每次出现都会在配对坐标上复制无穷多次，因此在两份新名单中每个值都变成可数无穷次；按自然次序把 $a$ 的各出现位置匹配，再独立匹配 $b$，即可合成置换。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2** 令 $a=0^\infty$，$b=10^\infty$；二者只在首位不同，故 $a\,E_0\,b$。从 $a$ 只用恒等及任意一次单个位翻转，得到全零串和恰有一个一的所有串；每个结果至多一个一。从 $b$ 再翻转第二位得到 $110^\infty$，有两个一，不在前一份值域中。所以这些一跳可达的名单并不随尾等价类恒定；证明确实需要枚举所有有限翻转的复合。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3** 每份序列可由一个有限前缀加“其后恒为指定数字”确定，有限二元串集合可数，故两族均可数。任意柱 $[s]$ 中既有 $s^\frown0^\infty$ 也有 $s^\frown1^\infty$，所以两族都稠密，命中码每一位都是一，闭包全是 $X$。但没有无限序列能最终既恒为零又恒为一，所以两族不交，更不可能相同；枚举它们所得名单不 $E_{\mathrm{ran}}$ 等价。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** 固定 $n\ge1$，另一值首次在 $n$ 出现等价于
$$
 x_n\ne x_0\quad\land\quad \forall\,0<k<n\ (x_k=x_0).
$$
这是有限布尔组合的闭条件，故 Borel。取可数多个 $n$ 的分片，在第 $n$ 片上读取 $(x_0,x_n)$ 再按字典序排序；每片上“首值较小”是 Borel 条件，输出取指定的两个坐标，所以整体读数 Borel。若互换两种值第一次出现的次序，未排序对互换，但排好后的递增对不改。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 如值域相同，对每个 $i$，唯一的 $j$ 使 $x_i=y_j$；令 $\pi(i)=j$。无重复使这给单射，各 $y_j$ 都被 $x$ 列到使它满射，因而是把 $x$ 送到 $y$ 的置换。每一项的对应位置都唯一，故置换唯一。若同一值出现两次且置换已存在，可以把其两个目标位置再对调，名单仍相同但置换变了；若两份名单的重复次数还不同，甚至可能根本没有置换。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1** 固定 $y$ 枚举所有只有有限个一的二元序列（它们由有限支持决定，故可数）。定义 $f(A)$ 的偶数位置为 $y$，奇数位置依次放输入各行 $a_i$。它连续，且 $R(f(A))=\mathrm{FIN}\cup\{a_i:i\in\mathbb N\}$。等于 $\mathrm{FIN}$ 当且仅当每一行本就属于 $\mathrm{FIN}$，即 $A\in\mathrm{AllFin}$。由第二十一章完全性与 (42.1) 的上界，固定这个参照得到 $\Pi^0_3$ 完全截面；但 $\mathrm{FIN}$ 不是闭集，所以它没有定理 43.1 的额外条件。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2** 最早的一出现在相对位 $3$，故 $p_{i,k}(A)=0^i1\,0^3 1 0^\infty=q_{i,3}$。若把这一位改成零且更远处未知，标签 $0^i1$ 仍固定，标签后的第 $0,1,2,3$ 位也都确定为零；之后可能全零，也可能在某个较晚相对位出现恰一个一。这个输出规则为每个固定的尾巴坐标使用一个有限前缀，故连续，却不能凭这四个零判断整个输出已等于 $q_i$。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3** 种子值 $o$ 和各 $q_{i,m}$ 均在闭集 $K$ 中，所以闭包不出 $K$。对每个 $i$，$q_{i,m}$ 向 $q_i$ 收敛，而 $K$ 里的点只有 $o$、这些单一位串和双一位串；于是闭包等于 $K$。令输入的第 $0$ 行全一，其它行全零。则标签 $0$ 的 $p_{0,k}$ 总是 $q_{0,0}$，绝不会给 $q_0$；所有其它标签也不能给 $q_0$，故 $f(A)$ 少了这个值。种子仍保证其闭包为 $K$，和 $y$ 一样，故闭包等价不能推出值域等价。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4** 先要求每项在 $D$，给闭子空间 $D^{\mathbb N}\subseteq Z$。对固定 $a\in D$，在 $D$ 中单点 $\{a\}$ 开，因此在 $D^{\mathbb N}$ 中“某项为 $a$”是柱开集的可数并，仍开。有限多个 $a$ 全出现是其有限交，仍相对开。于是所求集合是一个闭集与某个环境开集的交。度量空间里闭集既闭又 $G_\delta$，开集既开又 $F_\sigma$；有限交后因此同时为 $F_\sigma$ 与 $G_\delta$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5** 计数从 $0$ 开始，每遇一个一加 $1$，最后停在 $k$；中途每个 $0,\ldots,k$ 至少在一个位置取到，且不会超过 $k$。因此输出的值域恰是这些下标对应的值，与若干 $d_i$ 是否相同无关。若每次加二，则只访问偶数下标，即使输入有无穷多个一也可能错过密性。例如把所有偶数下标的 $d_i$ 都取同一点，奇数下标枚举一份稠密名单。原名单整体稠密，但新的计数只读同一个点，闭包不再是整个空间。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1** 若部分双射为 $u:D\to R$，令有限集 $K=D\cup R$。因为 $|D|=|R|$，$K\setminus D$ 与 $K\setminus R$ 等大，可补任一双射，把 $u$ 加上此补充后得到 $K$ 上的排列，$K$ 外取恒等。互异 $\bar a$ 使条件 $g(a_i)=i$ 确为部分双射，所以可用此法得到 $V_{\bar a}$ 的一点。每项有限坐标条件是开闭的（也可用逆坐标表达同一个条件），有限交仍开闭，故该集合非空且开闭。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2** $g^{-1}(0)=2$、$g^{-1}(2)=1$，所以读原结构的 $R(2,1)$，而不是 $R(g(0),g(2))=R(1,0)$。又 $V_{(2)}$ 要求“旧对象 $2$ 占据新号零”，即 $g(2)=0$，而这个置换满足它，故确在其中。有限图上也必须区分旧对象和新号码，若一边对标签用正置换、一边在关系查找也用正置换，在这个三循环上两种读数就会不同。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3** 新号 $0$ 的旧对象已经固定为 $x_0$；给新号 $1$、$2$ 分别选原像 $x_1,x_2$，且三者必须互异。所需公式为
$$
\exists x_1\exists x_2\bigl(\mathrm{Dist}_3(x_0,x_1,x_2)\wedge R(x_0,x_2)\wedge\neg R(x_1,x_0)\bigr).
$$
若此式真，三个旧对象可按指定部分双射补成置换，其重编号落在柱集；反之任一命中置换都给这三项原像。柱集是开集，所以在 $V_{(a)}$ 中非空的相对开命中截面不稀少。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4** $\Delta$ 表达 $\exists b\,(b\ne a\wedge R(a,b))$；若有这种 $b$，块 $V_{(a,b)}$ 非空且整块命中。$\mathrm{Star}$ 表达 $\forall b\,(b\ne a\to R(a,b))$：若有某个不同的 $b$ 不满足，$V_{(a,b)}$ 全部避开命中，补不稀少；若所有 $b$ 满足，则所有置换都命中。有邻居又有不同的非邻居时，第一句真、第二句假。这里不能因为截面开闭就把“非空”和“余稀少”当成同一条件。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5** 令 $\mathrm{Iso}(x)$ 为 $\forall y\,\neg R(x,y)$，其在简单图中表示孤立。句子可取 $\bigwedge_{k\ge1}\exists x_0\cdots\exists x_{k-1}\bigl(\mathrm{Dist}_k(\bar x)\wedge\bigwedge_{i<k}\mathrm{Iso}(x_i)\bigr)$。固定有限元组后，孤立的条件是可数个开闭坐标条件的交，所以闭；对互异元组取可数并，是 $F_\sigma$。再对所有 $k$ 取可数交，得到 $\Pi^0_3$ 上界。每个量词块虽可任意长，仍是有限的，最外层也没有自由变量。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1** 固定 $n$ 后，第 $m$ 个合取分项只引入 $x_n,\ldots,x_{m-1}$，并把这些名字全用一个有限量词块绑定。因此所有分项的自由变量并至多是开头 $n$ 项。为展示重复赋值的问题，取 $A=X_L$，用 $\mathrm{Dist}_m$ 作 $\phi^\Delta_{A,m}$：这在互异参数上恒真，完全是正确代表；在重复参数上不作承诺。令 $n=1$，若从 $m=2$ 分项删去保护，就错误地要求 $\forall x_1\, x_1\ne x_0$，在 $x_1=x_0$ 立刻失败，虽全群变换的真实命中截面恒为整块。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2** 公式是 $\exists x_1\,(x_1\ne a\wedge\neg R(a,x_1))$，因为新号 $1$ 的原像在 $a$ 外任取，且余集仍是开闭柱。可取一个三点局部模式，使 $R(a,b)$ 为真、$R(a,c)$ 为假，$a,b,c$ 互异，余下关系随意延伸到自然数。块 $V_{(a,b)}$ 完全命中 $A$，块 $V_{(a,c)}$ 完全命中其补，都非空开而不稀少。这说明 $\Delta$ 对补不是普通取否；不稀少的补所否定的是原截面的余稀少性。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3** 取一个无穷星形图，中心编号 $0$，其它点两两不相邻，只连中心。每个固定 $0$ 的置换仍让中心是 $0$，性质保持；交换 $0$ 与某个叶点，重新编号后 $0$ 只连到原中心的新名字，不再连其余顶点，所以不对全群不变。所需公式是 $\forall y\,(y\ne x_0\to R(x_0,y))$，以 $x_0=0$ 求值表达原类。它有一个自由参数，正好记录此断言依赖哪一个被固定的点。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4** 对每个 $S\subseteq\{3,4,\ldots\}$，做一个图：对每个 $k\in S$ 放一个长度 $k$ 的环作为连通分量，另放可数无穷多个孤立点。每张图可编号到 $\mathbb N$，也可预先为各大小留号，由自然数编码所选部件后按序排号。任两个图同构必保持连通分量及各分量的顶点数，所以 $S$ 不同必不同构。全部简单图组成一个不变 Borel 类，却已含这不可数多个同构类。逐个 Scott 句的可数析取只能覆盖可数多个同构类；本定理的翻译依靠的是集合的 Borel 构造，不是这样的轨道清单。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5** 有某个全空间 Borel 集 $C$ 使 $B=Y\cap C$，而 $Y$ 自身 Borel，故 $B$ 作为全空间子集仍 Borel。因为 $Y$ 不变，$B$ 在 $Y$ 内的不变性已使 $B$ 在全空间不变：属于 $B$ 的结构的所有重新编号仍在 $Y$，仍在 $B$。用定理得一句全空间内刻画 $B$ 的公式，限制到 $Y$ 即答。在简单图的语言中，“有一个孤立点”可具体写作 $\exists x\,\forall y\,\neg R(x,y)$；无须引入某个现成编号作为孤立点的名字。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1** 偶数集合的费用是 $\sum_{n=0}^{\infty}(2n+1)^{-1}$。对每个 $n\ge0$，$(2n+1)^{-1}\ge[2(n+1)]^{-1}$，所以它仍不小于发散的半个调和级数。另一方面，对固定幂点 $2^j$，其权重是 $(2^j+1)^{-1}\le2^{-j}$，对 $j\ge0$ 相加至多是 $2$。两者虽都无限，但前者在每一个尺度上都保留了一定比例的项，后者各尺度只有一个指数稀疏的点；区分它们的是费用而不是基数。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2** 若 $|A|>r$，从 $A$ 选 $r+1$ 个不同坐标，并把这些坐标都固定为 $1$。相应的开柱集包含 $A$，且其中没有任何集合的基数至多 $r$。补集因此开。对任一有限的 $A$，一旦 $m$ 大于其所有元素，$A\cap[0,m)=A$（空集始终如此）；对任一无限的 $A$，每个整数 $M$ 都能由 $M$ 个不同成员见证，取长过这些坐标的前缀即可使费用至少 $M$。于是前缀费用递增到有限基数或 $\infty$。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3** $\downarrow(C\cap D)\subseteq\downarrow C\cap\downarrow D$，因为共同拥有的上界本身同时在两边。取 $C=\{\{0,1\}\}$ 与 $D=\{\{0,2\}\}$，则 $C\cap D=\varnothing$，左侧没有任何集合，右侧至少含 $\{0\}$（也含 $\varnothing$）。右侧允许为同一个候选下集分别选一个在 $C$ 中的上界和另一个在 $D$ 中的上界，两个上界不必一致；左侧则要求同一个上界出现在两家。投影存在量词的见证不能无故合并。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4** 令层号函数为 $g$，则 $g(\{0\})=g(\{1\})=1$。集合 $\{0,1\}$ 连前两个层都没有进入，到 $K_3$ 才第一次出现，所以 $g(\{0,1\})=3>1+1$。预算构造可花两张价格均为一的票，选取 $K_1$ 中的 $\{0\}$ 和 $\{1\}$ 来拼成 $\{0,1\}$，故费用至多二。预算零只能给空集，预算一只能取一张 $K_1$ 的票，不能给两点；所以费用恰为二，并且同一个闭层可以重复使用。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5** 单点只占其所在块的一个位置，映射零点为零且单调。固定 $j$ 后，$|(A\cup B)\cap I_j|\le|A\cap I_j|+|B\cap I_j|$，两项分别不超过各自的全局上界；再对 $j$ 取上确界就得次可加。若有某块使费用超过实数 $r$，这由该块有限坐标就可核查，故超阈集开。每个块选一个点得到无限集，且全部块占用恰一，所以费用为一。整个 $\mathbb N$ 在第 $j$ 块占 $j+1$ 个位置，其费用为 $\infty$。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1** 对固定 $m$，记 $S_m=[0,m)\cap\bigcup_j A_j$。每个 $s\in S_m$ 选一个包含它的 $A_j$；由于 $S_m$ 有限，所有这些选择只涉及有限指标集 $J_m$。由单调和有限次可加，$\phi(S_m)\le\phi(\bigcup_{j\in J_m}A_j)\le\sum_{j\in J_m}\phi(A_j)\le\sum_j\phi(A_j)$。这一步允许有交叠：次可加本来就是对任意两个集合的约束。最后用下半连续性，对变化的 $m$ 取上确界，得到所求（右侧无穷时也成立）。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2** 两者的有限费用类都是整个 $\mathcal P(\mathbb N)$，因两者都不超过一。$\phi$ 给任何非空集合固定费用一，一个无限集合删去任何有限前缀仍非空，尾费用恒为一；有限集则终于留下空集。因此 $\operatorname{Exh}(\phi)$ 恰是有限集理想。对 $\psi$，任何 $A$ 的 $[0,m)$ 后尾费用都不超过整个数轴对应的几何级数尾 $\sum_{n\ge m}2^{-n-1}=2^{-m}$，故趋零，$\operatorname{Exh}(\psi)$ 是整个幂集。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3** 对非负权重，级数有限恰与尾和趋零等价：有限和能按部分和给出任意小的残差，任一有限尾和也可加上有限前缀得到有限的总和。因此求和理想是 $\operatorname{Exh}(\phi)$，由命题 47.1 有 $P$-性质。总和发散使 $\mathbb N$ 不属于它。给一个无限集合 $A$，递增选取 $n_j\in A$（$j\ge1$），各自超过前次选点并满足 $w_{n_j}\le2^{-j}$。这因 $w_n\to0$ 和 $A$ 无界而可逐步做到。所选点集无限，总费用至多 $\sum_{j\ge1}2^{-j}=1$。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4** $A$ 的第 $k$ 块占比至多 $2^{k/2}/2^k=2^{-k/2}$，故 $\|A\|_\phi=0$。$B$ 在每个偶数块占比是一；任意远的尾部都还有偶数块，所以占比的上极限是 $1$，因而 $\|B\|_\phi=1$。每个集合的总费用都不超过 $1$，所以都在 $\operatorname{Fin}(\phi)$ 中；只有 $A$ 属于 $\operatorname{Exh}(\phi)$。奇数块全空并不能抵消偶数块的高占比，因为尾费用取的是上确界的极限，而不是两种占比的平均。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5** 每个固定坐标最终都不在 $I_k$，所以有限集序列 $I_k$ 在 Cantor 拓扑趋于 $\varnothing$；然而 $\rho(I_k,\varnothing)=1$，所以在更细拓扑下不收敛到空集。对固定 $A\in\mathcal Z$，取有限截断 $A_K=A\cap[0,2^K-1)$，则 $\rho(A_K,A)=\sup_{k\ge K}d_k(A)\to0$。有限集因此仍稠密。前一条说明不是每种原拓扑收敛都保留；后一条只为每个点构造了一个会在更细拓扑收敛的特定序列，并没有要求所有原有收敛序列都保留。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1** 若 $x\ne0$，则 $x$ 与 $-x$ 不同，故 $D_2=\mathbb R\setminus\{0\}$，其两个枚举槽可取 $s_{2,1}(x)=-|x|$ 与 $s_{2,2}(x)=|x|$。若 $x=0$，两个式子给同一个截面元素，所以 $D_1=\{0\}$，只定义 $s_{1,1}(0)=0$；$D_0=\varnothing$。并不是把关系的两个文字分支各计一次，名单要列的是截面的不同点。在零点写两个零会破坏严格排序，也会把实际为一的截面大小误报成二。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2** 对固定 $0\le j\le N$，大小函数取值为 $j$ 的原像就是已证明 Borel 的 $D_j$；离散有限值域的每个子集原像是这些 $D_j$ 的有限并。对固定 $1\le k\le N$，区域 $D_{\ge k}=\bigcup_{j=k}^{N}D_j$ 正是第 $k$ 槽定义域。若取 $y_0\in Y$，在 $D_{\ge k}$ 使用原来第 $k$ 槽，在补上赋常值 $y_0$，得到全域的 Borel 函数。补域的常值只是填表，不是声明那些参数原来有第 $k$ 个截面成员。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3** 对逆关系从 $x$ 读取 $f^{-1}(\{x\})$，分别取得第一槽 $s_1$ 与第二槽 $s_2$。令 $Y_i=\{y:s_i(f(y))\text{ 有定义且等于 }y\}$。该条件先检验 Borel 定义域，再比较两个 Borel 值，故是 Borel；对固定像 $x$，每个槽只对应一个 $y$，所以 $f$ 各限制单射。两块互不交且覆盖 $Y$，因为两个槽按不同元素排序。第一块的像恰为 $f[Y]$，第二块的像恰为 $\{x:|f^{-1}(\{x\})|=2\}$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4** 轨道关系为所有群元作用图的有限并，故 Borel；每个截面至多有 $|G|$ 点。取其第一枚举槽作为 $s(x)$，因为固定两点在同一轨道时整份截面相同，$s$ 在该轨道取同值；且该值属于该轨道。因而 $\{x:s(x)=x\}$ 是一份 Borel 横截集。若不同群元都把 $x$ 送到同一点，该点在关系截面仍只出现一次，严格排序只列不同点，并不把群元数误当成轨道实际大小。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5** 对每个固定 $n\ge1$，$X\times\{1/n\}$ 是 Borel，故 $R$ 为它们的可数并。每条截面相同，并且任取其中的 $1/n$ 就还有更小的 $1/(n+1)$。截面下确界是零却不属于截面，所以通常顺序下没有最小值。尽管如此，常值选择 $s(x)=1$ 在每条截面都合格，且当然 Borel。失败的是按这个顺序取首项的方法，不是这个关系没有 Borel 选择函数。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1** 对 $R=\{(y,x):f(x)=y\}$ 统一化，得到部分 Borel 函数 $g_n$。置 $B_n=\{x:f(x)\in\operatorname{dom}(g_n),\ g_n(f(x))=x\}$。它们 Borel 且覆盖 $X$。给定固定的 $n$，若 $x,x'\in B_n$ 具有相同像 $y$，那么都必须是同一个 $g_n(y)$，故限制单射。要真正分割，改为 $B'_n=B_n\setminus\bigcup_{j<n}B_j$，每个点只归入最先出现的那块。限制到更小的集合不会让单射性失效，且用的是原来已经 Borel 的域。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2** 将正向平移限制到偶数，其像为奇数，可扩成 $s_0(n)=n+1$（偶数）与 $s_0(n)=n-1$（奇数）。限制到奇数的部分图扩成 $s_1(n)=n+1$（奇数）与 $s_1(n)=n-1$（偶数）。每一步翻转奇偶，于是同一映射第二步用相反的加减，得 $s_0^2=s_1^2=\mathrm{id}$。两份对合的图都包含自身负责的那一半平移边，也加进其逆边；并不是说平移整体为对合，原来的 $f^2(n)=n+2$ 显然不等于恒等。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3** 用某个固定的 Borel 全序 $\preceq$，取 $A=\{x:x\preceq s(x)\}$。对角条件和顺序关系都是 Borel，故 $A$ 是 Borel。固定点满足 $x=s(x)$，自动被选中且其轨道只有它本身。若 $x\ne s(x)$，轨道正是 $\{x,s(x)\}$，因为再用一次 $s$ 就返回初始点。全序恰使其中较小的一个满足条件，两点不会同时进入横截集。这个论证只按两点轨道排序，不假设全序能给任一无限集合挑最小元。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4** 一个生成元只改变一个坐标，故有限字形成的任意作用至多改变有限个坐标，轨道边都属于 $E_0$。反过来，若 $x,y$ 仅在有限集合 $F$ 的坐标上不同，只需逐个翻转这些坐标就把 $x$ 送到 $y$；故每条 $E_0$ 边都可用有限字到达。两两比较可经群元动作实现，并不等于能用 Borel 方式挑出一份代表。第十四章说明 $E_0$ 不平滑，而本章 49.4 证明 Borel 横截集会给出平滑枚举，故这里不可能有这种横截集。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5** 假设 $g_n$ 的定义域记为 $D_n\subseteq Y$。在 $Y$ 上恰使用编号 $n$ 的区域是 $C_n=D_n\setminus\bigcup_{j<n}D_j$，故 Borel；在 $X$ 上对应的参数是 $r^{-1}(C_n)$。在这个区域取 $s(x)=g_n(r(x))$，所选值满足 $r(s(x))=r(x)$，因而是一位同类成员。若 $xEx'$，则 $r(x)=r(x')$，两者落在同一个选择区域，并将同一个参数交给同一张部分函数，所以输出相同。

</div>

<div data-mb-solution="ch49-ex06-answer" data-mb-for="ch49-ex06">

**49.6** 写 $L=\{0^n:n\ge0\}$。每个以一结尾的节点是叶子，每个 $0^n$ 有直接后继 $0^{n+1}$，所以普通剪叶给 $D(T)=L$。$L$ 中每个节点仍有直接后继，故 $D^2(T)=L$。

对分裂导数，$0^n$ 在 $T$ 中有不相容的扩张 $0^{n+1}$ 和 $(0^n)^\frown(1)$，而后一个扩张自己没有后继。因此 $\partial T=L$。$L$ 中任意两个节点可比较，所以 $\partial^2 T=\varnothing$。唯一无限分支 $0^\infty$ 在第一轮的分裂树中仍在，第二轮首次消失。原树上的分裂只问节点是否有两个不相容的有限扩张，$1$ 方向即使会立即终止，也能充当一轮的分裂见证。

</div>

<div data-mb-solution="ch49-ex07-answer" data-mb-for="ch49-ex07">

**49.7** 对每个 $n$，柱集 $\{x:x(n)=1\}$ 开闭，在离散的第二坐标上与 $\{n\}$ 作积得到开集。这些集合的并是 $R$，用取值 $0$ 的柱集同样得到补集为开，故 $R$ 开闭。取 $D_n=\{x:x(n)=1\}$，在 $D_n$ 上令 $f_n(x)=n$，部分图之间的第二坐标不同，因而整份名单无重复。截面无限恰为
$$
\bigcap_{m\ge0}\ \bigcup_{n\ge m}\{x:x(n)=1\}.
$$
加权和是 $\sum_{n\ge0}x(n)2^{-n-1}$。每个有限部分和连续，因为只读有限坐标。截取到 $n=N$ 的尾误差至多为 $\sum_{n>N}2^{-n-1}=2^{-N-1}$，与 $x$ 无关。所以部分和一致收敛，加权和连续。

</div>

<div data-mb-solution="ch49-ex08-answer" data-mb-for="ch49-ex08">

**49.8** 第零个槽总先列出 $0$，故 $D_0^*=X$。第一槽只在 $x(0)=1$ 时给出新点，所以 $D_1^*=\{x:x(0)=1\}$。第二槽列 $1$，只有第一槽未列 $1$ 时才应保留，故 $D_2^*=\{x:x(0)=0\}$。去重后，每个参数的两个值 $0,1$ 恰各出现一次，加权和恒为 $1+2=3$。若直接使用原三个槽，则在 $x(0)=0$ 时把 $0$ 的权重多算一次，得到 $4$；在 $x(0)=1$ 时把 $1$ 的权重多算一次，得到 $5$。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1** 取 $C=(A\cap B)/t$，用新块 $[t,C]$。由于 $X$ 具有茎 $t$，其后面的无限尾既在 $B$ 中，也在 $A$ 中（因为 $t$ 已延伸 $s$），所以 $X\setminus t\subseteq C$，$C$ 无限，且 $X$ 在新块中。任意新块的点有茎 $t$ 和允许尾 $C\subseteq B$，故在 $[t,B]$。同时 $t\setminus s\subseteq A$ 来自原来 $X\in[s,A]$；加上 $C\subseteq A$，故它也在 $[s,A]$。较长茎中加进来的点必须属于较短茎的许可尾，不能只凭两个尾集有交就直接拼接。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2** 取 $E=[\varnothing,2\omega]$，即所有只选偶数的无限子集。这本身就是 Ellentuck 基本开块。给其中任一点 $X$ 和任何只考察有限多坐标的普通邻域，取一个大于所有被考察坐标的奇数 $j$。将 $j$ 添入 $X$ 得到 $X\cup\{j\}$，仍与原点在所有指定的二进制位上相同，仍是无限集，却不在 $E$。所以没有一点存在完全落在 $E$ 内的普通开邻域，因而它不是普通开集。不同之处在于 Ellentuck 尾集允许一次禁止无穷多个奇数。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3** 若 $B$ 只含偶数，它的任一无限子集首点都偶，故接受；若含一个奇数 $b$，可让 $b$ 作首点，并从其后的无限尾接出一枝，所以不接受。若 $B$ 只有有限多个偶数，每个无限子尾都还含奇数，不能接受，故拒绝。若有无限多个偶数，则只取这些偶数给一份接受尾，故不拒绝。于是“未决定”恰为 $B$ 含无限多个偶数且至少一个奇数，奇数不必也有无限多个。出现了失败延伸与没有任何可接受的子尾是两件不同的事。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4** 令 $C=\{b\in B/u:B/b\text{ 接受 }s\cup u\cup\{b\}\}$，按假设无限。任取 $X\in[s\cup u,C]$，确定新尾的首点 $b$；它在 $C$，所以剩余尾包含在 $B/b$ 时，整个 $X$ 就落在接受块 $[s\cup u\cup\{b\},B/b]$。剩余尾确实在那里，因为所选新尾全在 $C\subseteq B$ 且首点之后都大于 $b$。各 $b$ 的接受茎虽各不相同，但对固定的 $X$ 只需要与它的首点匹配的那一份。这证明 $[s\cup u,C]\subseteq O$。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5** 对每个颜色 $j$，令 $O_j$ 为头二点组成的二元组有该色的无限集族；如果某个 $X$ 命中，只需固定其头二点及其下方未选位置即可留在 $O_j$，故它是开集。以空茎开始，按颜色依次用定理 50.1 纯缩。如果全含于某个 $O_j$，当即得到所需尾；若某步只避开这个颜色，后续纯缩也保留避让。有限步后若前面的颜色全排除，最后的颜色必覆盖所得块。任取其中的两个点，由于无限尾仍可在二者之后取无限多个点，它们可作某枝的头二点，故各二元子集确实同色。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1** 任给 $[s,A]$。若 $X$ 本来不在这个块，直接保留 $A$ 即可；若 $X\in[s,A]$，则从无限剩余尾 $X\setminus s$ 取一个点 $a$，令 $B=A\setminus\{a\}$。删去一个点后 $B$ 仍无限，且茎不动。因为 $a$ 不在茎内，任何 $[s,B]$ 的点都无法包含它，故与 $X$ 不同。这给每个基本块一份纯避让。任意可数子集是这类单点集的可数并，再由命题 51.2 得它也 Ramsey 零。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2** 在普通乘积空间里，不属于 $[\varnothing,2\omega]$ 就是指标函数在某个奇数坐标为一，每个这样的条件开，取并后补集开，故原集闭。给该集内一个点和任一个有限位邻域，总能添一个未受约束的更大奇数，所得点仍在邻域而出原集。因此其普通内部为空，闭而稀疏。在 Ellentuck 拓扑下，从基本块 $[\varnothing,2\omega]$ 作任意纯缩，都只把许可的偶数尾变小，得到的非空块仍含于原集。故找不到避开的纯缩，不是 Ramsey 零。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3** 对每个固定的 $m$，“首点等于 $m$”只检查 $m$ 以内的有限位，所以其颜色类在普通乘积拓扑中开，也就完全 Ramsey。但任意无限 $C$ 至少有最小点 $c_0$ 及其次小点 $c_1$，$C$ 和 $C\setminus\{c_0\}$ 是它的两个无限子集，分别取色 $c_0$ 与 $c_1$，不同色。每个颜色单独都可以被纯避开，却不能把无限多次排除视为一次有限选择。有限颜色论证的最后剩色步骤，在这个无限颜色例子里不存在。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4** 若 $E$ 完全 Ramsey，先对任一 $[s,A]$ 用 $N$ 的 Ramsey 零性质纯缩到 $[s,B]$，使此块避开 $N$。在这个块，$E$ 与 $E\triangle N$ 的成员资格逐点相同。再对 $E$ 作一次纯缩到 $[s,C]$，得到全含或不交的同色块，也同样适用于 $E\triangle N$。反向用同一次推理先以 $E\triangle N$ 作为已知的完全 Ramsey 集，再与 $N$ 作对称差，利用 $(E\triangle N)\triangle N=E$。两步都固定茎，不需要改成任意开块。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5** 每个补集 $D_i=[\omega]^\omega\setminus O_i$ 在 $\tau_E$ 中闭且无内部，因为 $O_i$ 稠密开。命题 51.1 说明每个 $D_i$ 是 Ramsey 零，命题 51.2 说明 $\bigcup_i D_i$ 也 Ramsey 零。对给定块 $[s,A]$ 因而可只缩尾取得 $[s,B]$，整个落在 $\bigcap_i O_i$ 内。结果不仅说这个交与每个开块有一点相交，甚至不仅说存在某个更小的开块，而是保证那个更小的块可以保留同一个指定的茎 $s$，让其中全部无限延伸同时满足所有开条件。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1** 有限离散空间中，闭集是任意子集；合法非空闭集的距离读数自然是 $0$ 或 $1$（读数为零恰表示该坐标属于集合），且至少一个为零。直接用两条件也可推出此结论：稠密列必须经过每点，重复坐标由 (52.1) 有同读数；(52.2) 对任意小的 $\varepsilon$ 都要求某个读数小于 $\varepsilon$，但不同点只有有限个，因此最小读数为零。对一个读数大于零的点，令 $\varepsilon$ 小到不足该有限表中最小的正读数，选到的见证便只能是另一零读数点。故两点距离为一，(52.2) 迫使原读数至少为一；再用 (52.1) 与零读数点比较，得到至多为一。反向这类表当然由所有零读数点的非空集合实现。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2** 固定查询点 $q$，在 $n=q$ 时只有一次读数为零，其他时刻距离为一。因此每个固定槽位都趋于一，有限槽控制和乘积尾和控制说明整列在环境乘积度量下趋于恒为一的表。此表满足 (52.1)，但取 $\varepsilon=1/2$ 时 (52.2) 根本没有低读数见证。也可直接看出，任何非空闭集至少有一个自身成员处距离为零，而此表没有。所以原来距离表序列在环境度量下 Cauchy，极限却不在像内；定理 52.2 为得到完备度量增加的边界控制不是多余的。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3** 在任意固定 $q\in(0,1)$，真读数是 $|q-1/(n+1)|$，极限为 $q$。函数 $a(q)=q$ 显然满足 $1$-Lipschitz 条件。给固定 $q$ 和 $\varepsilon>0$，在 $0$ 与 $\min\{q,\varepsilon\}$ 之间取稠密点 $q_m$，则 $a(q_m)<\varepsilon$，且 $d(q,q_m)=q-q_m<q+\varepsilon$，故第二条件也成立。但延拓函数 $a(x)=x$ 在 $(0,1)$ 内没有零点，不能来自任何非空闭集。恢复证明所选的逐渐接近零的 Cauchy 列可以趋向实轴上的 $0$，它却不在原空间；恰是原空间完备性的使用失效。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4** 固定极限点 $x$，按 Wijsman 收敛有 $d(x,F_n)\to d(x,F)$，因为即使 $x$ 不在预先列出的可数稠密点中，正文也已经证明它的距离坐标连续。又因 $x_n\in F_n$，有 $0\le d(x,F_n)\le d(x,x_n)$，右侧趋零。所以 $d(x,F)=0$。利用 $F$ 的闭性便得 $x\in F$。这比只用固定 $x_n$ 情形多了一层统一的点位置误差控制；便利之处在于 Lipschitz 上界不随所查询的闭集变化。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5** 两度量相容，底空间的开集族完全相同，故闭集族及其中的非空闭集族完全相同。Effros 的生成元由条件 $F\cap O\ne\varnothing$ 给出，只依赖这个共同的开集族，而未读取任何具体距离值。对每个度量分别应用定理 52.2，距离坐标产生的 Wijsman Borel 结构都恰为同一个 Effros 结构。因此恒等映射及其逆均可测，给 Borel 同构。不需要先比较两度量的距离函数，也没有从这里推出这两个 Wijsman 拓扑必然相同。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1** 因 $L\subset K$，从 $L$ 到 $K$ 的最大超出是零。对 $x\in[0,1]$，$d(x,L)=\min(x,1-x)$，最大值在 $x=1/2$ 处等于 $1/2$。故 $d_H(K,L)=1/2$。取 $z=1/2$ 时，$d(z,K)=0$ 而 $d(z,L)=1/2$，恰好取得命题 53.1 中的统一误差。这里虽然两个端点本身没有任何误差，中间点却揭示集合形状已经不同。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2** 固定 $z\in\mathbb R$，只要 $n>2|z|$，两点 $n$ 与 $-n$ 到 $z$ 的距离均大于 $|z|$，最近距离来自 $0$。故 $d(z,K_n)=|z|=d(z,\{0\})$ 从某刻起精确成立，给 Wijsman 收敛。另一方面，两个外点到 $\{0\}$ 的距离都是 $n$，后者到前者的距离为零，所以 Hausdorff 距离是 $n$，不会收敛到零。开区间 $(-1,1)$ 生成的上邻域 $(-1,1)^+$ 包含 $\{0\}$，却不包含任一 $n\ge1$ 的 $K_n$；由此也直接否定 Vietoris 收敛。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3** 网格步长是 $1/N=1/100$，取覆盖半径 $\delta=1/100$ 已足够。对任一点 $x$，它与某个格点的距离不超过 $\delta$，两集合的距离函数都是 $1$-Lipschitz，因此整段差值不超过网格差值 $1/100$ 加两次移动误差 $2/100$，故 Hausdorff 距离至多 $3/100$。实际上选最近的格点可保证距 $x$ 不超过半步长 $1/200$，此时界改善为 $1/100+2/200=1/50$。这是事先可核对的有限读数上界，不需要先找真实最大误差发生的位置。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4** 离散度量下半径小于一的球只含一个点，所以非空有限集是紧集，非空无限集在这种球覆盖下没有有限子覆盖，故不紧。令 $C_m=\{F:F\subseteq\{1,\ldots,m\}\}$（自然数从一开始）。其条件等价于对每个 $n>m$，$d(n,F)=1$；每项是 Wijsman 闭条件，故 $C_m$ 为闭集。非空有限集族即 $\bigcup_m C_m$，是 $F_\sigma$。在 (53.1) 中任取 $k\ge1$，半径 $2^{-k}<1$，有限个候选中心所能覆盖的点也仅是这些有限中心本身，因此任何无限集都无法通过这种精度的测试。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5** 写两极限均为 $K=\{0,2\}$。第一输入 $F_n=K$，距离为零；第二输入 $G_n=\{1/n,2\}$，从 $0$ 到 $G_n$ 距离为 $1/n$，从 $1/n$ 到 $K$ 也是 $1/n$（$n\ge1$），其他点匹配，故 $d_H(G_n,K)=1/n$。然而交始终为 $\{2\}$，其与极限对的交 $K$ 的 Hausdorff 距离为 $2$。并为 $\{0,1/n,2\}$，距极限并 $K$ 恰为 $1/n$。并没有放大输入的最大误差；交却能因为近点不完全相等而漏掉极限中本来共同拥有的点。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1** 实数乘积空间中，每个 $\{x:|x_n-x_m|\le2^{-k}\}$ 为闭集（两个坐标投影及差的绝对值连续）。对所有 $n,m\ge N$ 取交仍闭，对 $N$ 取并属于 $\Sigma_2^0$，再对 $k$ 取交便属于 $\Pi_3^0$。取有理列 $q_n=\lfloor 10^n\sqrt2\rfloor/10^n$，在实数中收敛于 $\sqrt2$，故在相同距离的有理数空间中是 Cauchy 列。但若它在有理数空间中也收敛，极限在实数中必须为同一个 $\sqrt2$，不属于有理数集，矛盾。只有把 Cauchy 检验直接等同为在值域内实际收敛时需要完备性。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2** 第一行编号为一，故每个该行出现的一个输入比特都对应一个取值 $p_1=1/2$ 的偶数位置。由于配对是双射，无穷多列给出无穷多位置且编号无界。另一方面全部奇数位置为零，所以任意晚都能找到距离 $1/2$ 的两项。若取 Cauchy 精度 $1/4$，任何统一尾截点均失败；因收敛必推出 Cauchy，序列不收敛。第零行的单个峰（值一）只影响有限位置，其他各行不论如何都无法消除由第一行和固定奇数位构成的两条不相容尾部子列。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3** 对输入 $z\in2^\omega$ 定义输出 $x_{2n}=z_n$、$x_{2n+1}=0$ 作为自然数序列。每位只依赖至多一个输入位，故映射连续。自然数离散空间中收敛等价于最终恒定；若 $z$ 有有限个一，则 $x$ 最终全零；若有无限个一，则输出零和一都无穷次出现，不最终恒定。因此是 $\mathrm{FIN}$ 到自然数收敛列集合的规约。结合正文的 $\Sigma_2^0$ 上界，得到该层完全性。若它也为 $\Pi_3^0$ 完全，第三层完全测试 $\mathrm{AllFin}$ 就可连续规约到它，从而被迫属于 $\Sigma_2^0$，违反 Borel 层次严格性。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4** 可取 $p_i=\sqrt2+2^{-(i+1)}$；它与目标 $p=\sqrt2$ 不同，且距离为 $2^{-(i+1)}\le2^{-i}$。每个输入一在其配对偶数位放 $p_i$，输入零及所有奇数位放 $\sqrt2$。若每行有限，由各行峰值偏差趋零及有限个大峰证明整体趋于 $\sqrt2$；若某行无限，则该行给无穷多个同一个非目标点 $p_i$，奇数位又给无穷多个 $\sqrt2$。后一安排使任何可能的极限都必须是 $\sqrt2$，而前一子列使这一极限不可能，故不能收敛到某个别的点从而误判。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5** 固定任意有限个坐标集合 $F\subseteq\omega$。只要 $k>\max F$（空集合不需约束），$x^{(k)}$ 在这些坐标上就全等于零。这保证它最终落在全零序列的每个有限坐标基本邻域，从而乘积拓扑收敛。每个 $x^{(k)}$ 的普通数列极限是一，而目标全零序列的极限是零，故极限映射不连续。若换成一致距离，则对任意 $k$ 仍有尾部某项等于一，所以 $\|x^{(k)}-0\|_\infty=1$，序列列并未趋于全零对象。因此原反例依赖于乘积拓扑允许忽略足够靠后的坐标。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1** 因 $p>0$，每个有限部分和 $\sum_{n\le N}|x_n|^p$ 是有限坐标连续函数。全和不超过 $K$ 恰等价于所有这些非负部分和都不超过 $K$，故和界集合是可数个闭集的交，闭。任意非空乘积基本开集只限制有限多个坐标，任选满足限制的值后，可以从未限制的坐标中选择超过 $K^{1/p}$ 的绝对值，单项就使全和超界。因此该闭集没有内部。另一方面也可以把所有未限制坐标设为零，得到一个有限支撑的序列，必在 $S_p$ 中。所以每个非空基本开集都与 $S_p$ 相交，这证明稠密性。稠密和第一纲性质可以同时成立。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2** 累积计数从编号零开始，明确为 $(1,1,2,3,3,3,\ldots)$，最后一直等于三。因此其范围有界，对应输入属于 $\mathrm{FIN}$。若输入有无穷多个一，则给任意正整数 $K$，可以找到包含前 $K+1$ 个出现位置的有限前缀，那个前缀的累积计数至少为 $K+1$。故不会存在统一的有限上界。每个输出坐标只是有限前缀之和，所以改变极远的输入位不改变该坐标，这正提供该规约在乘积拓扑下的连续性。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3** 当 $p=2$ 时，第 $j$ 块长 $m_j=2^{2(j+1)}=4^{j+1}$。前三个块长度为 $4,16,64$，输入位为一时振幅分别为 $1/2,1/4,1/8$。对应平方和分别为 $4(1/2)^2=1$、$16(1/4)^2=1$、$64(1/8)^2=1$。一般每个为一的输入位恰给一个单位平方和，不依赖它在输入列中的编号；输入零的块贡献为零。故即使非零位之间的间隔任意增大，只要有无穷多个，平方和也必发散。输出振幅仍统一趋零，因此可和复杂性保留在 $c_0$ 内。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4** 块编号从零开始，所以三块的半长度 $L_j$ 为 $1,2,3$。第一块为 $(1,-1)$；第二块为 $(0,0,0,0)$；第三块为 $(1/6,1/6,1/6,-1/6,-1/6,-1/6)$。各块内净和均为零，因此从最初零部分和起，每个块末的部分和都回到零。第三块前半段累积 $3\cdot1/6=1/2$，恰达到指定峰值，然后三个负步回落至零。虽然步长越来越小，这些块中间的峰仍被保留，故对于一直出现固定高峰的输入，部分和不会收敛。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5** 在任意输入的交错项列中，绝对部分和至少含所有已出现的偶数项 $|u_{2n}|=1/(n+1)$。调和级数发散，故不可能绝对收敛；所有峰为零时也一样。令 $S_N=\sum_{j=0}^Nu_j$，若成对后的部分和 $S_{2n+1}$ 收敛到 $L$，则未成对的 $S_{2n}=S_{2n+1}-u_{2n+1}$，故 $|S_{2n}-L|\le|S_{2n+1}-L|+|u_{2n+1}|$。两项都趋零，因为输出项列属于 $c_0$；于是偶数部分和也趋同一极限，整列部分和收敛。反向由取子序列立即成立。这使完整级数的判定与配对后的判定完全等效。

</div>
