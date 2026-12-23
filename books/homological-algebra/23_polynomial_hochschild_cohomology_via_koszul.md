# 第二十三章　多项式环的 Hochschild 上同调：沿对角线求解

对一个变量的多项式环求导，已经会给出无穷多个线性算子；可是在上同调里，一个求导方向只能用一次。两个不同方向才有机会产生非零的二次类。要看清这个差别，不必在庞大的 bar 复形中逐项求商。左右两份多项式坐标在代数本身作用相同，它们的差恰好定义了对角线。用这些差造一条短分解，再逐个算杯积在短分解上的值，就能同时确定所有次数和所有乘法，还能解释为什么特征为二时仍是外代数。

## 23.1　对角线上的自由分解

设 $A=k[x_1,\ldots,x_n]$，其中 $n\ge1$，$k$ 是域。写
$$
S=A^e=k[x_1,\ldots,x_n,y_1,\ldots,y_n],\qquad
\ell_i=x_i-y_i .
$$
在 $S$ 中，$x_i$ 来自左因子，$y_i$ 来自右因子；在来源双模 $A$ 中，二者都作用为乘 $x_i$。所以作为 $S$-模，$A=S/(\ell_1,\ldots,\ell_n)$。每换掉一个变量 $x_i$ 为 $\ell_i+y_i$ 都是可逆的坐标变换，于是对任意 $r\le n$，模掉前 $r$ 个差得到的仍是多项式环 $k[\ell_{r+1},\ldots,\ell_n,y_1,\ldots,y_n]$。这说明下一个差在上一个商内不是零因子。

取 $k$-向量空间 $V$ 的基 $e_1,\ldots,e_n$，用第十二章的 Koszul 形式：
$$
K_q=S\otimes_k\bigwedge\nolimits^q V,\qquad
\partial(e_{i_1}\wedge\cdots\wedge e_{i_q})
=\sum_{s=1}^{q}(-1)^{s-1}\ell_{i_s}
 e_{i_1}\wedge\cdots\wedge\widehat{e_{i_s}}\wedge\cdots\wedge e_{i_q}
\quad(i_1<\cdots<i_q).
\tag{23.1}
$$
两种取出同一对基向量的顺序带相反符号，而 $\ell_i$ 交换，所以 $\partial^2=0$。为看正合性，记 $K^{(r)}$ 只用前 $r$ 个差。以最后向量 $e_r$ 是否出现，把 $K^{(r)}_q$ 写为 $K^{(r-1)}_q\oplus(K^{(r-1)}_{q-1}\wedge e_r)$；由 (23.1)，前一块是子复形，后一块在商复形内以低一次的同调计算。在相应长正合列上，连接映射为乘 $\ell_r$（可能带移位符号），正是去掉最后的 $e_r$ 所产生的项。起步 $K^{(0)}=S$ 只有零次。若上一步只有零次同调 $S/(\ell_1,\ldots,\ell_{r-1})$，连接映射在此模块上单射；故这一步只有零次同调，等于其余核 $S/(\ell_1,\ldots,\ell_r)$。归纳得 $K_\bullet\to A$ 是自由分解。

因此 $\operatorname{Hom}_S(K_\bullet,A)$ 的各项为 $A\otimes_k\bigwedge^q V^\vee$，微分全为零：在目标 $A$ 上，每个 $\ell_i$ 都作用为零。已经由此得到各次 $\operatorname{HH}^q(A,A)$ 的群，但若要得到乘法，还需把 bar 复形上的杯积送到这里。

## 23.2　从交替张量读出杯积

把 $K_\bullet$ 映到[双模 bar 分解](22_hochschild_bar_resolution_and_yoneda_cup.md)，在基元素上取
$$
\Phi_q(e_{i_1}\wedge\cdots\wedge e_{i_q})
=\sum_{\sigma\in\mathfrak S_q}\operatorname{sgn}(\sigma)
 (1|x_{i_{\sigma(1)}}|\cdots|x_{i_{\sigma(q)}}|1),
\qquad \Phi_0(1)=(1|1),
\tag{23.2}
$$
再由 $S$-线性延拓。内部某处合并时，把相邻两变量互换，乘积不变且排列符号反转，故这部分两两相消。若取第 $s$ 个选中变量到最左端合并，移动本身带 $(-1)^{s-1}$；若移至最右端再合并，移动带 $(-1)^{q-s}$，bar 微分的末项又带 $(-1)^q$，净符号为 $(-1)^s$。于是外端合并恰给出两侧乘法的差 $(-1)^{s-1}(x_{i_s}-y_{i_s})$，这就是式 (23.1)。因此 $\Phi_\bullet$ 是链映射且在增广处覆盖 $\mathrm{id}_A$。两端都是投射分解，[第四章](04_projective_and_injective_resolutions.md)的提升与同伦唯一性给出链同伦逆：取一个反向提升，其两次复合都是恒等映射的提升。故预复合 $\Phi_\bullet$ 在上同调上是同构。

**定理 23.1（多项式环的 Hochschild 杯代数）。** 对任意域 $k$，映射
$$
\bigwedge\nolimits_A^\ast\operatorname{Der}_k(A)
\ \longrightarrow\ \operatorname{HH}^\ast(A,A),
\qquad
D_1\wedge\cdots\wedge D_q\longmapsto
[D_1\smile\cdots\smile D_q]
\tag{23.3}
$$
是分次 $A$-代数同构。零次是 $A$，大于 $n$ 次全为零。

**证明。** 指定每个 $D(x_i)$ 就唯一指定一个导子，因为 Leibniz 法则在单项式上决定其值；反向用 $\sum_i D(x_i)\partial/\partial x_i$ 实现任意一组值。因此 $\operatorname{Der}_k(A)$ 是秩 $n$ 的自由 $A$-模。预复合 (23.2) 后，式 (23.3) 右边的上链在 $e_{i_1}\wedge\cdots\wedge e_{i_q}$ 上值为
$$
\det\bigl(D_r(x_{i_s})\bigr)_{1\le r,s\le q}.
\tag{23.4}
$$
该行列式对导子是 $A$-多线性且交替的，包括特征为 $2$ 的情形。由于预复合在上同调上同构，杯积的类满足相同关系，故 (23.3) 确实从外代数出发；它是代数映射，因为任意纯外积的乘法由拼接这些导子给定，零次乘法是系数乘法。以坐标导子 $\partial/\partial x_i$ 的递增外积为基，行列式在同名的 Koszul 基元素上是 $1$，在其余基元素上是 $0$，所以映射逐次为同构。

这里没有除以 $q!$。尤其在特征二，不能只用「奇次交换会变号」来说明平方为零；真正的理由是重复行使 (23.4) 消失。另须区分上链与上同调：$D\smile D$ 在 bar 复形上可能不是零上链，只是代表零类。以上证明用的是多项式环对角线的显式生成元，不预设任意代数都有这种短分解，也未计算 Hochschild 上同调上的括号。补充阅读见 Sarah Witherspoon 的 [Hochschild Cohomology for Algebras，第 3.1 节](https://people.tamu.edu/~sjw/pub/gsm204.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 对 $A=k[u,v]$，直接展开 $d_2\Phi_2(e_u\wedge e_v)$ 的六项，核对与 $\Phi_1\partial(e_u\wedge e_v)$ 相同。请区分 $u$ 在两外端作用时对应的变量。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 在 $k[x,y,z]$ 上取 $D=x\partial_x+y\partial_z$、$E=\partial_y+z\partial_z$。以 $\partial_x\wedge\partial_y$、$\partial_x\wedge\partial_z$、$\partial_y\wedge\partial_z$ 为基，计算 $[D\smile E]$；再说明反向乘积如何变，特别注意特征为 $2$ 时的说法。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 在 $A=k[x]$ 上令 $D=\partial_x$，$H(f)$ 为 $f(x+t)$ 的 $t^2$ 系数。显式找出一个一次上链 $c$ 令 $\delta c=D\smile D$，论证在特征为 $2$ 时仍有效，并给出一个 $D\smile D$ 不为零的输入。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 令 $A=k[u,v]$，给 $M=k$ 如下双模结构：左边在点 $(0,0)$ 评价，右边在点 $(1,0)$ 评价。写出 $\operatorname{Hom}_S(K_\bullet,M)$ 两个微分的矩阵，求 $\operatorname{HH}^q(A,M)$ 的每一次，并解释为什么这与 $M=A$ 的计算不同。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 在 $A=k[u,v]$ 中，给定 Hochschild 二次循环 $F$，证明 $F(u,v)-F(v,u)$ 决定它的上同调类；为该类给出一个由偏导数写成的代表。特别说明为什么一个对称的二次循环必为边界，而「对称」本身不意味着是循环。

</div>
