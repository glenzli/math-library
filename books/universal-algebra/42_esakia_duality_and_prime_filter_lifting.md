# 第四十二章　Esakia 对偶：保蕴涵的映射必须能提升反例

把 Heyting 代数送到它的有序拓扑谱以后，还得回答两件事才能叫对偶：一个合格的空间能否由它的开闭上集重建？保持蕴涵的同态，反过来对应哪一类连续映射？重建空间只需把一个点看成它所接受的开闭上集，紧性保证任何相容的接受清单都真有一个点。映射的关键则是上方提升：目标有一个更大的状态时，源位置也必须能向上延伸到它。有限下集里的回溯条件，在这个一般版本中变成了一个素滤子扩张问题。

## 42.1 从开闭上集重建空间

设 $X$ 是 [Esakia 空间](41_priestley_topology_and_clopen_upsets.md)，记 $A_X$ 为其开闭上集的集合，以交、并、空集、全体作有界格运算。由 Esakia 条件，定义

$$
 U\Rightarrow V=X\setminus\downarrow(U\setminus V)
$$

得到的仍是开闭上集；从「上方无反例」的集合条件，便知它是满足 $W\cap U\subseteq V$ 的最大开闭上集 $W$。所以 $A_X$ 是 Heyting 代数。

对每个 $x$，令 $F_x=\{U\in A_X:x\in U\}$。它是素滤子，且 $x\le y$ 时 $F_x\subseteq F_y$。反过来若 $x\nleq y$，Priestley 分离给一个开闭上集含 $x$ 不含 $y$，故 $F_x\nsubseteq F_y$。因此 $x\mapsto F_x$ 是序嵌入。

**命题。** 这个映射满射，且为同胚。

**证明。** 若 $F$ 是 $A_X$ 中的素滤子，考虑全部闭集 $U$（$U\in F$）与全部闭集 $X\setminus V$（$V\notin F$）。它们有有限交性质：若某个有限交为空，则有 $\bigcap_iU_i\subseteq\bigcup_jV_j$，左侧在 $F$ 中，故右侧也在 $F$；素性使某个 $V_j$ 在 $F$，矛盾。没有负项时，右边是空集，仍与 $F$ 真矛盾。由紧性存在公共点 $x$，而其所有正、负记录恰为 $F$，故 $F=F_x$。基本集 $U_a$ 的逆像就是开闭上集 $a$ 自己，所以映射连续。连续双射从紧空间到 Hausdorff 谱是同胚，得重建。

## 42.2 空间映射的上方提升条件

设 $g:X\to Y$ 连续并保序，且每个 $x\in X$ 满足

$$
 g(\uparrow x)=\uparrow g(x).
$$

保序自动给包含于右侧；反向要求每个在 $g(x)$ 上方的点，都可在 $x$ 上方选到一个原像。这个条件与[有限偏序上的回溯](38_heyting_back_condition_and_boolean_quotients.md)只差使用上集还是下集的取向。

逆像 $g^*:A_Y\to A_X$ 显然保有限交、并与上下端；连续性给开闭，保序给向上闭。对蕴涵，$x\in g^{-1}(U\Rightarrow V)$ 恰等于 $\uparrow g(x)\cap U\subseteq V$。用上方提升替换 $\uparrow g(x)$，得到 $\uparrow x\cap g^{-1}(U)\subseteq g^{-1}(V)$，这正是逆像的两输入之间的蕴涵。所以 $g^*$ 是 Heyting 同态。

## 42.3 同态反向作用时为何确实可以提升

设 $\varphi:A\to B$ 是 Heyting 同态，定义谱映射

$$
 \varphi^\star:\Sigma(B)\longrightarrow\Sigma(A),\qquad G\longmapsto\varphi^{-1}(G).
$$

保 $0,1,\wedge,\vee$ 保证逆像是素滤子；映射保包含序，且 $U_a$ 的逆像是 $U_{\varphi(a)}$，故连续。要证上方提升，给定素滤子 $G$（在 $B$ 中）与 $F$（在 $A$ 中），其中 $\varphi^{-1}(G)\subseteq F$。我们要找 $H\supseteq G$，使 $\varphi^{-1}(H)=F$。

在 $B$ 中，令 $K$ 为由 $G\cup\varphi[F]$ 生成的滤子，$L$ 为由 $\varphi[A\setminus F]$ 生成的理想。$K$ 中每个元素都在某个 $g\wedge\varphi(a)$ 上方，$g\in G,a\in F$；$L$ 中每个元素都在某个 $\varphi(b)$ 下方，$b\notin F$，因为不在素滤子中的集合对有限并封闭。若 $K,L$ 相交，就有

$$
 g\wedge\varphi(a)\le\varphi(b),\qquad g\in G,\quad a\in F,\quad b\notin F.
$$

这推出 $g\le\varphi(a)\Rightarrow\varphi(b)=\varphi(a\Rightarrow b)$，所以 $a\Rightarrow b\in\varphi^{-1}(G)\subseteq F$。与 $a\in F$ 合用得到 $b\in F$，矛盾。因此 $K,L$ 不相交，按[素滤子分离](40_prime_filter_spectra_and_heyting_representation.md)可把 $K$ 扩成仍避开 $L$ 的素滤子 $H$。它含 $G$ 和 $\varphi[F]$，且不含 $\varphi[A\setminus F]$ 中任意元素，因此 $\varphi^{-1}(H)=F$。这就完成提升。

上章把代数重建为谱的开闭上集；本章把空间重建为其开闭上集代数之谱。两个构造在映射上都取逆像，保持恒等、反转复合，并与刚才的重建自然相容。例如对 $a\in A$ 有 $U_{\varphi(a)}=(\varphi^\star)^{-1}(U_a)$；空间侧则因「$g(x)$ 落在 $U$」等价于「$x$ 落在 $g^{-1}(U)$」，两种点记录完全一致。这就是 Heyting 代数与 Esakia 空间之间的对偶，空间侧采用连续保序且能上方提升的映射。

## 习题

<div data-mb-exercise="ch42-ex01">

给有限偏序离散拓扑，证明它是 Esakia 空间，且它的开闭上集代数可以通过把偏序倒过来解释为前面的有限下集构造。

</div>

<div data-mb-exercise="ch42-ex02">

把单点空间映到二点链 $p<q$ 的较小点 $p$，均取离散拓扑。证明这是连续保序映射但不满足上方提升；以 $U=\{q\}$、$V=\varnothing$ 计算逆像怎样不保蕴涵。

</div>

<div data-mb-exercise="ch42-ex03">

证明两个连续保序且具有上方提升条件的映射复合后仍具有该条件。再说明连续取逆像的复合方向。

</div>

<div data-mb-exercise="ch42-ex04">

设 $F_0$ 是 Heyting 代数 $A$ 的滤子，$\pi:A\to A/{\sim_{F_0}}$ 是[滤子商](39_heyting_congruence_filters_and_local_witnesses.md)。证明素滤子 $G$ 能从商中某素滤子逆像得到，当且仅当 $F_0\subseteq G$。

</div>

<div data-mb-exercise="ch42-ex05">

在上题的商下，说明其谱如何同胚到 $\Sigma(A)$ 的一个闭上集。若 $F_0$ 为主滤子 $\uparrow u$，写出这个闭上集并说明它还是开集。

</div>
