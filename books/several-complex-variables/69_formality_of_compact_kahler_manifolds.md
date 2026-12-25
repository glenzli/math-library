# 第六十九章　形式性：不需要让调和代表直接相乘

Hodge 理论选出的代表很整齐：每个类有唯一的调和形式。但若为了计算乘法，就把两份调和形式直接楔起来，所得有时并不调和。紧致 Kähler 流形仍然有一种更强、也更准确的简化：整个 de Rham 微分分次代数与它的上同调环之间，可以搭一段保持乘法的桥。那座桥用的不是调和形式空间，而是所有 $d^c$ 闭的形式。

## 69.1　先明确要保留什么

设 $Y$ 为紧致无边界 Kähler 流形，记 $A^\bullet=\mathcal A^\bullet(Y;\mathbb R)$ 为实光滑形式，乘法是楔积，微分是 $d$。一般的**微分分次代数**由分次代数 $A^\bullet$ 和升一次的线性微分 $D$ 组成，要求 $D^2=0$，且
$$
                 D(ab)=D(a)b+(-1)^{|a|}aD(b)
$$
对齐次 $a,b$ 成立。保持分次、乘积、单位和微分的映射若在上同调上诱导同构，称为**拟同构**。若一个微分分次代数能用有限条拟同构（箭头方向可以来回）连到自身的上同调环、后者的微分取零，就称它**形式的**。这比“两个向量空间的维数相同”强得多；箭头须在取上同调以前就尊重乘法。

[第六十八章](68_ddc_lemma_and_global_kahler_potentials.md)定义 $d^c=i(\bar\partial-\partial)$ 并证明它保持实形式。因 $\partial,\bar\partial$ 均带次数符号地满足 Leibniz 法则，$d^c$ 也是升一次的微分。记
$$
                  B^\bullet=\ker(d^c:A^\bullet\to A^{\bullet+1}),
                  \qquad C^\bullet=H^\bullet_{d^c}(A).
$$
$B^\bullet$ 对楔积封闭，且 $dd^c=-d^c d$ 使 $d$ 保持 $B^\bullet$。$C^\bullet$ 是分次代数：$d^c$-闭形式的积仍闭，若一个闭因子改了一个 $d^c$ 边界，积也只改变边界，故其乘法可由代表取楔积。给 $C^\bullet$ 取零微分，考虑
$$
                    (A^\bullet,d)\ \xleftarrow{\ \iota\ }\ (B^\bullet,d)
                                      \ \xrightarrow{\ \pi\ }\ (C^\bullet,0),
                   \qquad \pi(b)=[b]_{d^c}.
\tag{69.1}
$$
$\iota$ 显然保微分与乘法。对 $\pi$，只有保微分需要检查：若 $b\in B^\bullet$，$db\in\operatorname{im}d\cap\ker d^c$，由 $dd^c$ 引理 $db=dd^c a=-d^c da$，所以 $\pi(db)=0$。由此两条箭头都确实是微分分次代数映射。

## 69.2　对两条箭头分别检查满射和单射

**包含 $\iota$ 在上同调上满射。** 若 $d\alpha=0$，则 $d^c\alpha$ 在 $\ker d\cap\operatorname{im}d^c$ 中，故有 $d^c\alpha=dd^c u$。改取 $\alpha+du$，其 $d^c$ 为 $dd^c u+d^c d u=0$，仍然闭且与 $\alpha$ 同一个 de Rham 类。所以任一类都有 $B^\bullet$ 中的代表。

**包含 $\iota$ 在上同调上单射。** 若 $\alpha\in B^\bullet$ 且 $\alpha$ 在 $A^\bullet$ 中 $d$-恰当，则 $\alpha\in\operatorname{im}d\cap\ker d^c$，由引理 $\alpha=dd^c u=d(d^c u)$。因 $(d^c)^2=0$，$d^c u$ 本身就在 $B^\bullet$ 中，因此这个边界已经是在 $B^\bullet$ 里的边界。

**投影 $\pi$ 在上同调上满射。** 给任一 $d^c$ 类，取代表 $\alpha$ 满足 $d^c\alpha=0$。同样 $d\alpha\in\operatorname{im}d\cap\ker d^c$，所以 $d\alpha=dd^c u$。于是 $\alpha-d^c u$ 同时 $d,d^c$ 闭，并且不改 $d^c$ 类。它给 $\pi$ 的一个闭原像。

**投影 $\pi$ 在上同调上单射。** 若 $\alpha$ 同时 $d,d^c$ 闭，且其 $d^c$ 类为零，则 $\alpha\in\ker d\cap\operatorname{im}d^c$，引理给 $\alpha=dd^c u$，又是在 $B^\bullet$ 中的 $d$ 边界。

在低次数中，上述方程里若所需 $u$ 的次数为负，$dd^c$ 的像按零空间理解，候选误差已为零。四步合起来证明 (69.1) 的两个箭头都是拟同构。它们诱导 $H_d^\bullet(A)\simeq C^\bullet$ 的分次代数同构，两侧取零微分也就可以接到 (69.1) 的最右端。因此得到**紧致 Kähler 流形的实 de Rham 微分分次代数形式性**。用复值形式的同一个证明也成立。

## 69.3　为何不直接拿调和形式当作桥

在一条光滑平面四次曲线上，有非零全纯一形式 $\eta$；[第五十七章](57_degree_and_canonical_forms_of_plane_curves.md)给它的零点总重数为四。由[第六十五章](65_kahler_identities_and_laplacians.md)，$\eta$ 和 $\bar\eta$ 都调和，但 $i\eta\wedge\bar\eta$ 有零点且不恒为零。紧致连通实曲面上，调和最高次形式只能是体积形式的常数倍：若顶形式写成 $f\,\mathrm{vol}$，$d^*$ 为零等价于 $df=0$（按体积形式与 $0$ 次形式之间的 Hodge 星识别）；可直接将 $f\,\mathrm{vol}$ 与 $d\beta$ 配对并分部积分检验。故这个积不调和。形式性并不与这个例子冲突，因为 (69.1) 的中间空间允许改用别的 $d^c$ 闭代表，而不要求调和形式逐点构成子代数。

## 习题

<div data-mb-exercise="ch69-ex01">

**练习 69.1。** 设 $\alpha,\beta$ 都 $d^c$ 闭，将它们分别换成 $\alpha+d^c u,\beta+d^c v$。证明积的 $d^c$ 类不变，并给出差值的一枚 $d^c$ 原形式（用 $\alpha,u,v$ 与换过的 $\beta$ 表示）。

</div>

<div data-mb-exercise="ch69-ex02">

**练习 69.2。** 分别说明在 (69.1) 中，$\iota,\pi$ 为什么都能在取上同调之前定义为微分分次代数映射。若只知道 $B^\bullet$ 对 $d$ 不变，究竟还缺哪一步才能证明 $\pi$ 保微分？

</div>

<div data-mb-exercise="ch69-ex03">

**练习 69.3。** 对平坦复环面 $\mathbb C^n/\Gamma$，不用 $dd^c$ 引理，直接以常系数形式子代数证明实 de Rham 形式性。该证明的哪一性质在一般紧致 Kähler 流形上不能假定？

</div>

<div data-mb-exercise="ch69-ex04">

**练习 69.4。** 取光滑平面四次曲线上的一份非零全纯一形式 $\eta$。不借助 Hodge 星公式，仅直接用分部积分证明 $i\eta\wedge\bar\eta$ 不是调和形式；说明调和代表为何无法按这种方式形成子代数。

</div>

<div data-mb-exercise="ch69-ex05">

**练习 69.5。** 对复值双分次形式，改以 $\bar\partial$ 为微分。令 $B'=\ker\partial$、$C'=H_\partial^\bullet(A_{\mathbb C})$ 取零微分。证明
$(A_{\mathbb C},\bar\partial)\leftarrow (B',\bar\partial)\to (C',0)$
的两个箭头都是拟同构；说明这里用的是 $\partial\bar\partial$ 引理的哪两个包含关系。

</div>

[本章习题解答](SOLUTIONS.md#第六十九章)
