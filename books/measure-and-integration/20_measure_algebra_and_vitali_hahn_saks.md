# 第二十章　完备测度代数与 Vitali–Hahn–Saks 定理

绝对连续测度列可能在原测度任意小的集合上产生积分集中。Vitali–Hahn–Saks 定理表明，在有限参考测度下，对每个可测集的测度值均收敛这一条件可推出该列总变差测度的一致绝对连续性。证明以测度代数的完备性和 Baire 范畴定理为基础。

## 20.1 测度代数及其完备性

设 $(X,\mathcal F,\mu)$ 为有限测度空间。若 $\mu(A\triangle B)=0$，令 $A,B$ 属于同一等价类 $[A]=[B]$。按零测对称差关系取商所得的 Boolean 代数称为测度代数，其距离为
$$
d_\mu([A],[B])=\mu(A\triangle B).
\tag{20.1}
$$
对称差包含关系 $A\triangle C\subseteq (A\triangle B)\cup(B\triangle C)$ 保证三角不等式，也保证更换等价类的代表元不改变距离。

**引理 20.1（测度代数的完备性）。** 每个关于 $d_\mu$ 的 Cauchy 序列都收敛到一个可测集合的等价类。

**证明。** 取一条子列 $A_{n_j}$，使 $\sum_j\mu(A_{n_j}\triangle A_{n_{j+1}})<\infty$。若一点不属于这些对称差集合的上极限，则其集合成员关系最终稳定。因此除一个零集外，$\mathbf1_{A_{n_j}}$ 最终恒定；零集结论直接由任意尾并的测度不超过相应尾和、这些尾和趋零得到。令 $A$ 为最终属于这些集合的点构成的集合（写成 $\bigcup_m\bigcap_{j\ge m}A_{n_j}$ 可见它可测）。更精确地，
$$
d_\mu(A_{n_j},A)\le\sum_{k\ge j}\mu(A_{n_k}\triangle A_{n_{k+1}})\longrightarrow0,
$$
因为不在右侧尾并中的点从 $j$ 起不再改变。原序列 Cauchy，再由三角不等式可知原序列收敛。

## 20.2 Vitali–Hahn–Saks 定理及一致绝对连续性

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
每个 $F_m$ 都闭，逐集 Cauchy 条件表明这些闭集的并覆盖整个测度代数。由引理 20.1 与 Baire 定理（见《泛函分析》第七章），某个 $F_m$ 含有一个非空开球 $B([A_0],r)$。若 $\mu(E)<r$，$A_0$、$A_0\setminus E$ 与 $A_0\cup E$ 都在同一球中。令 $\omega_n=\nu_n-\nu_m$（$n\ge m$），便有
$$
|\omega_n(A_0\cap E)|\le2\eta,\qquad
|\omega_n(E\setminus A_0)|\le2\eta,
$$
分别来自把 $A_0\setminus E$ 从 $A_0$ 中减掉、把 $A_0$ 从 $A_0\cup E$ 中减掉。合并两个不交部分得 $|\omega_n(E)|\le4\eta$。现在把 $r$ 进一步缩小为 $\delta>0$，使有限组 $\nu_1,\ldots,\nu_m$ 对 $\mu(E)<\delta$ 都有 $|\nu_j|(E)<\eta$。则
$$
\mu(E)<\delta\quad\Longrightarrow\quad \sup_n|\nu_n(E)|\le5\eta .
$$
任意可测 $B\subseteq E$ 也满足相同的假设；将该估计分别应用于 $E$ 与 $\nu_n$ 的 Hahn 正集和负集的交，得到 $|\nu_n|(E)\le10\eta$。$\eta$ 可任意选小，故 (20.2) 成立。

最后，逐集合极限保留有限可加性，并在零测集上为零。若 $E_j$ 两两不交，$\mu$ 有限意味着尾并 $T_N=\bigcup_{j>N}E_j$ 的测度趋零。借助 (20.2)，有 $|\nu(T_N)|\le\sup_n|\nu_n|(T_N)\to0$。把尾并从全并中拆出，得到可数可加性。$\nu$ 每处取有限实数，故是有限符号测度；它在零测集上为零，正是 $\nu\ll\mu$。证明的关键在于 Baire 定理给出一个球内的统一估计，再通过集合分解将该估计推广至任意足够小测度的集合 $E$。

## 20.3 $L^1$ 空间的弱序列完备性

**推论 20.3（有限测度上 $L^1$ 弱序列完备）。** 若 $f_n\in L^1(\mu)$，且对每个 $g\in L^\infty(\mu)$，$\int f_n g\,d\mu$ 都是 Cauchy 序列，则存在 $f\in L^1(\mu)$，使对每个这样的 $g$，
$$
\int f_n g\,d\mu\longrightarrow\int f g\,d\mu .
\tag{20.3}
$$

**证明。** 先证实值情形。每个 $f_n$ 在 $L^\infty$ 上定义有界线性泛函，范数恰是 $\|f_n\|_1$，因为可以取测试函数为 $\operatorname{sgn}f_n$。对每个 $g$ 的 Cauchy 条件和一致有界原理给 $C=\sup_n\|f_n\|_1<\infty$。令 $\nu_n(A)=\int_A f_n\,d\mu$，用指标函数测试即可得逐集合收敛。定理 20.2 得到有限符号测度 $\nu\ll\mu$；[第十章的 Radon–Nikodym 定理](10_radon_nikodym_and_lebesgue_decomposition.md)给 $\nu=f\,\mu$，$f\in L^1$。对任意有限值简单函数 $s$，(20.3) 由逐集合收敛和有限加法直接成立。对一般 $g\in L^\infty$，取 $s$ 使 $\|g-s\|_\infty$ 任意小，两次误差积分之和至多 $(C+\|f\|_1)\|g-s\|_\infty$；先令 $n\to\infty$ 再令近似误差趋零，得 (20.3)。若 $f_n$ 为复值，先对实值 $g$ 测试，把 Cauchy 性分别传给 $\Re f_n$ 和 $\Im f_n$。将实值结论得到的两个极限合成 $f$，再将任意复值 $g$ 按实、虚部分拆，便得 (20.3)。两个分量各自满足 (20.2)，而 $|f_n|\le|\Re f_n|+|\Im f_n|$，故小集合上的绝对值积分也一致趋零。这只是弱收敛，不能据此断言 $\|f_n-f\|_1\to0$。

## 习题

<div data-mb-exercise="ch20-ex01">

**习题 20.1。** 若 $\mu(A_n\triangle A_{n+1})\le2^{-n}$ 对所有 $n\ge1$ 成立，显式写出一个极限集合 $A$，并证明 $\mu(A_n\triangle A)\le2^{1-n}$。

</div>

<div data-mb-exercise="ch20-ex02">

**习题 20.2。** 在 $[0,1]$ 上令 $\nu_n$ 的密度为 $n\mathbf1_{(0,1/n)}$。证明它们对每个连续函数的积分趋于该函数在零点的值；再利用 $a_j=2^{-2^j}$ 确定的交替区间构造一个可测集 $E$，使 $\nu_n(E)$ 不收敛。

</div>

<div data-mb-exercise="ch20-ex03">

**习题 20.3。** 在 $[0,1]$ 上取 $f_n(x)=\sin(2\pi n x)$。先对区间的指标函数求积分，再用连续近似证明 $f_n$ 在 $L^1$ 中弱趋于零；计算 $\|f_n\|_1$，并证明该列不强收敛。

</div>

<div data-mb-exercise="ch20-ex04">

**习题 20.4。** 若 $(f_n)$ 处在推论 20.3 的假设下，证明 $\sup_n\int_{\{|f_n|>R\}}|f_n|\,d\mu\to0$。以习题 20.2 的密度列说明仅有 $\sup_n\|f_n\|_1<\infty$ 不够。

</div>

<div data-mb-exercise="ch20-ex05">

**习题 20.5。** 假设已有 $f_n\rightharpoonup f$ 于 $L^1(\mu)$，并且 $f_n\to f$ 依测度。用 (20.2) 分别估计误差超过给定阈值的集合及其补集，证明 $\|f_n-f\|_1\to0$。

</div>

[本章习题解答](SOLUTIONS.md#第二十章)
