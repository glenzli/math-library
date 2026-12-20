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
