# 第二十章　每个集合都能等到极限，为什么小集合还得到同一份误差预算

有一列密度，每一项都不会给零测集分配质量，但它们可能把越来越多的质量挤到越来越短的区间。只看一个固定测试函数，经常分不出这种集中。Vitali–Hahn–Saks 定理换了一个更强的前提：每一个可测集合上的积分都要分别收敛。它的意外之处是，这么多逐集合的极限，竟共同约束了所有足够小的集合。证明要先把所有可测集合变成一张完备的距离空间。

## 20.1　两个集合的距离，量它们不一致的部分

设 $(X,\mathcal F,\mu)$ 为有限测度空间。若 $\mu(A\triangle B)=0$，把 $A,B$ 当成同一个对象 $[A]=[B]$。这就是按零集等同后的测度代数；其距离为
$$
d_\mu([A],[B])=\mu(A\triangle B).
\tag{20.1}
$$
对称差包含关系 $A\triangle C\subseteq (A\triangle B)\cup(B\triangle C)$ 保证三角不等式，也保证换成等价代表不会改距离。

**引理 20.1（测度代数的完备性）。** 每个关于 $d_\mu$ 的 Cauchy 序列都收敛到一个可测集合的等价类。

**证明。** 取一条子列 $A_{n_j}$，使 $\sum_j\mu(A_{n_j}\triangle A_{n_{j+1}})<\infty$。给定点如果不属于这些对称差的上极限，成员关系只会改变有限次。因此除一个零集外，$\mathbf1_{A_{n_j}}$ 最终恒定；零集结论直接由任意尾并的测度不超过相应尾和、这些尾和趋零得到。令 $A$ 为最终属于这些集合的点构成的集合（写成 $\bigcup_m\bigcap_{j\ge m}A_{n_j}$ 可见它可测）。更精确地，
$$
d_\mu(A_{n_j},A)\le\sum_{k\ge j}\mu(A_{n_k}\triangle A_{n_{k+1}})\longrightarrow0,
$$
因为不在右侧尾并中的点从 $j$ 起不再改变。原序列 Cauchy，故三角不等式把子列收敛提升为原序列收敛。

## 20.2　用一颗测度球把逐集合收敛变成一致绝对连续

**定理 20.2（Vitali–Hahn–Saks 的共同绝对连续版本）。** 设 $(\nu_n)$ 是有限实符号测度列，每个 $\nu_n\ll\mu$，且对每个 $A\in\mathcal F$，$\nu_n(A)$ 收敛到有限实数 $\nu(A)$。则 $\nu$ 是绝对连续的有限符号测度，并且
$$
\forall\varepsilon>0\ \exists\delta>0:\quad
\mu(E)<\delta\ \Longrightarrow\
\sup_n|\nu_n|(E)<\varepsilon .
\tag{20.2}
$$
其中 $|\nu_n|$ 是总变差测度。这里的收敛前提涉及所有可测集合，而非只涉及一个产生 $\sigma$ 代数的小集合族。

**证明。** 每个 $[A]\mapsto\nu_n(A)$ 定义良好且连续：差的绝对值由 $|\nu_n|(A\triangle B)$ 控制，此量随 $\mu(A\triangle B)\to0$ 而趋零，因为 $|\nu_n|\ll\mu$ 且是有限测度。后者也可由 Radon–Nikodym 密度的积分绝对连续性得到。固定 $\eta>0$，令
$$
F_m=\bigcap_{n\ge m}\{[A]:|\nu_n(A)-\nu_m(A)|\le\eta\}.
$$
每个 $F_m$ 都闭，逐集合的 Cauchy 性说明它们之并覆盖整个测度代数。由引理 20.1 与 Baire 定理（见《泛函分析》第七章），某个 $F_m$ 含有一个非空开球 $B([A_0],r)$。若 $\mu(E)<r$，$A_0$、$A_0\setminus E$ 与 $A_0\cup E$ 都在同一球中。令 $\omega_n=\nu_n-\nu_m$（$n\ge m$），便有
$$
|\omega_n(A_0\cap E)|\le2\eta,\qquad
|\omega_n(E\setminus A_0)|\le2\eta,
$$
分别来自把 $A_0\setminus E$ 从 $A_0$ 中减掉、把 $A_0$ 从 $A_0\cup E$ 中减掉。两块并起来得 $|\omega_n(E)|\le4\eta$。现在把 $r$ 进一步缩小为 $\delta>0$，使有限组 $\nu_1,\ldots,\nu_m$ 对 $\mu(E)<\delta$ 都有 $|\nu_j|(E)<\eta$。则
$$
\mu(E)<\delta\quad\Longrightarrow\quad \sup_n|\nu_n(E)|\le5\eta .
$$
任意可测 $B\subseteq E$ 也满足相同的假设；在 $E$ 内对 $\nu_n$ 的正、负 Hahn 部分分别用这条界，就得 $|\nu_n|(E)\le10\eta$。$\eta$ 可任意选小，故 (20.2) 成立。

最后，逐集合极限保留有限可加性，并在零测集上为零。若 $E_j$ 两两不交，$\mu$ 有限意味着尾并 $T_N=\bigcup_{j>N}E_j$ 的测度趋零。借助 (20.2)，有 $|\nu(T_N)|\le\sup_n|\nu_n|(T_N)\to0$。把尾并从全并中拆出，得到可数可加性。$\nu$ 每处取有限实数，故是有限符号测度；它在零测集上为零，正是 $\nu\ll\mu$。整个论证中，存在一颗球让许多集合的读数同时接近，比仅知道单点极限强；分拆 $E$ 则把这颗可能远离空集的球转成对所有小集的约束。

## 20.3　从集合测试回到弱 $L^1$ 收敛

**推论 20.3（有限测度上 $L^1$ 弱序列完备）。** 若 $f_n\in L^1(\mu)$，且对每个 $g\in L^\infty(\mu)$，$\int f_n g\,d\mu$ 都是 Cauchy 序列，则存在 $f\in L^1(\mu)$，使对每个这样的 $g$，
$$
\int f_n g\,d\mu\longrightarrow\int f g\,d\mu .
\tag{20.3}
$$

**证明。** 每个 $f_n$ 在 $L^\infty$ 上定义有界线性泛函，范数恰是 $\|f_n\|_1$，因为可以取测试函数为 $\operatorname{sgn}f_n$。逐 $g$ 的 Cauchy 性和一致有界原理给 $C=\sup_n\|f_n\|_1<\infty$。令 $\nu_n(A)=\int_A f_n\,d\mu$，用指标函数测试即可得逐集合收敛。定理 20.2 得到有限符号测度 $\nu\ll\mu$；[第十章的 Radon–Nikodym 定理](10_radon_nikodym_and_lebesgue_decomposition.md)给 $\nu=f\,\mu$，$f\in L^1$。对任意有限值简单函数 $s$，(20.3) 由逐集合收敛和有限加法直接成立。对一般 $g\in L^\infty$，取 $s$ 使 $\|g-s\|_\infty$ 任意小，两次误差积分之和至多 $(C+\|f\|_1)\|g-s\|_\infty$；先令 $n\to\infty$ 再令近似误差趋零，得 (20.3)。这只是弱收敛，不能据此断言 $\|f_n-f\|_1\to0$。

## 习题

<div data-mb-exercise="ch20-ex01">

**习题 20.1。** 若 $\mu(A_n\triangle A_{n+1})\le2^{-n}$ 对所有 $n\ge1$ 成立，显式写出一个极限集合 $A$，并证明 $\mu(A_n\triangle A)\le2^{1-n}$。

</div>

<div data-mb-exercise="ch20-ex02">

**习题 20.2。** 在 $[0,1]$ 上令 $\nu_n$ 的密度为 $n\mathbf1_{(0,1/n)}$。证明它们对每个连续函数的积分趋于该函数在零点的值；再用 $a_j=2^{-2^j}$ 和交替的小区间构造一个可测集 $E$，使 $\nu_n(E)$ 不收敛。

</div>

<div data-mb-exercise="ch20-ex03">

**习题 20.3。** 在 $[0,1]$ 上取 $f_n(x)=\sin(2\pi n x)$。先对区间的指标函数求积分，再用连续近似证明 $f_n$ 在 $L^1$ 中弱趋于零；核对 $\|f_n\|_1$，解释为什么不强收敛。

</div>

<div data-mb-exercise="ch20-ex04">

**习题 20.4。** 若 $(f_n)$ 处在推论 20.3 的假设下，证明 $\sup_n\int_{\{|f_n|>R\}}|f_n|\,d\mu\to0$。比较习题 20.2 的密度列，说明只知道 $\sup_n\|f_n\|_1<\infty$ 不够。

</div>

<div data-mb-exercise="ch20-ex05">

**习题 20.5。** 假设已有 $f_n\rightharpoonup f$ 于 $L^1(\mu)$，并且 $f_n\to f$ 依测度。用 (20.2) 在大误差集和其补集上分别估计，证明 $\|f_n-f\|_1\to0$。

</div>

[本章习题解答](SOLUTIONS.md#第二十章)
