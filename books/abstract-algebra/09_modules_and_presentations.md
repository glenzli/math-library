# 第九章　模、子模与有限呈示

有限维向量空间总能挑出一组基，再凭坐标做计算。把系数从域换成整数或者一般环以后，有时只能选出生成元，并且它们之间会有关系。例如模六整数由一个元生成，同时满足把它相加六次得到零。把关系写成映射，就可以从一个自由对象出发经商得到所求的模。同调代数后来反复用到的核、像与正合性，也在这里得到具体的含义。

## 9.1 模和同态

设 $R$ 为含幺环。左 $R$-模是阿贝尔群 $M$，带运算 $(r,m)\mapsto rm$，对两个变量分别可加，且 $(rs)m=r(sm)$、$1m=m$。右模使用 $(m,r)\mapsto mr$，要求 $(mr)s=m(rs)$ 并保持加法与单位。在交换环上，左作用可通过 $mr=rm$ 化为右作用。$\mathbb Z$-模就是阿贝尔群，因为整数作用由有限次相加和取负唯一确定；域上的模就是向量空间。

左模同态是保加法且保左标量乘法的函数。两个同态的逐点和仍为同态，得到阿贝尔群 $\operatorname{Hom}_R(M,N)$。映射 $f:M\to N$ 的核是 $f^{-1}(0)$，像是 $f(M)$，二者在加法和标量下封闭，因而是子模。对任意子模 $K\subseteq M$，加法商 $M/K$ 上令 $r[m]=[rm]$；同类代表的差在 $K$ 中，故公式良定义，单位和结合分配律由 $M$ 继承。商映射的核是 $K$，从 $M$ 出发并将 $K$ 送到零的同态唯一经过它。于是
$$
M/\ker f \longrightarrow \operatorname{im} f,\qquad [m]\longmapsto f(m)
$$
是同构，并由商泛性质唯一给出。称 $N/\operatorname{im}f$ 为 $f$ 的余核；它代表从 $N$ 出发且复合 $f$ 为零的同态。

对一族模 $M_i$，积 $\prod_i M_i$ 的运算逐坐标定义；直和 $\bigoplus_i M_i$ 是只在有限坐标非零的子模。从任意模映入积，由各投影的复合唯一确定。由直和映出，给定各因子上的同态后，在有限支撑向量上取对应像的有限和，得到唯一诱导同态。有限族中积与直和相同；对空族，两者都是零模。

## 9.2 自由模与呈示

对任意集合 $S$，定义自由左模 $R^{(S)}=\bigoplus_{s\in S}R$。元素惟一写成 $\sum_s r_s e_s$，仅有限个 $r_s$ 非零。给定函数 $u:S\to M$，公式 $\sum_s r_s e_s\mapsto\sum_s r_su(s)$ 给出唯一线性延拓。称 $u(S)$ 生成 $M$，如果延拓满射，等价于每个 $m\in M$ 是这些元素的有限线性组合。取 $S$ 为 $M$ 的底集可得每个模都有一个自由模满射到它。

若 $M$ 有有限个生成元，可写成 $R^n/K$。若对某组有限生成元其关系子模 $K$ 也有有限生成元，则称 $M$ 有限呈示。把这些有限关系看成 $R^m$ 的基的像，得到
$$
R^m\xrightarrow{A}R^n\twoheadrightarrow M
$$
且 $M=\operatorname{coker}A$。在交换环上可用矩阵 $A$ 记录每个关系的坐标，各列就是关系向量。例 $\mathbb Z/n\mathbb Z$ 由一元生成而满足 $n$ 倍为零，呈示矩阵为 $(n)$。在任意环上都有零模的空呈示。

有限呈示的性质与有限生成元的选择无关。设 $p:R^n\to M$ 的核 $K$ 有限生成，另一个有限生成系给出 $q:R^m\to M$。沿 $p$ 提升 $q$ 所指定的基像，得 $u:R^m\to R^n$ 使 $pu=q$；沿 $q$ 提升 $p$ 的基像，得 $v:R^n\to R^m$ 使 $qv=p$。于是 $v(K)\subseteq\ker q$，且 $q(1-vu)=0$。任取 $x\in\ker q$，有 $u(x)\in K$，而
$$
x=v(u(x))+(1-vu)(x).
$$
这说明 $\ker q$ 由 $v(K)$ 与 $(1-vu)(R^m)$ 生成。前者可用 $K$ 的有限个生成元的像生成，后者可用有限个标准基向量的像生成。于是更换生成元并不会把有限关系变成必须无限书写的关系。

有限生成与有限呈示在一般环上仍有差别。取 $R=k[t_1,t_2,\ldots]$，$I=(t_1,t_2,\ldots)$。若 $I$ 有有限个生成元，这些多项式只用到有限多个变量。将这些变量设为零、保留一个未用变量 $t_j$，每个假设的生成元均消失，因为它在 $I$ 中而无常数项。于是它们生成的整个理想在该代入下消失，但 $t_j\in I$ 仍为 $t_j$，矛盾。因此循环模 $R/I$ 在标准单生成元下的关系不有限生成，由上一段可知它也没有其他有限呈示。

## 9.3 正合与分裂

复合 $p i=0$ 给出 $\operatorname{im}i\subseteq\ker p$。若两者相等，称 $A\xrightarrow{i}B\xrightarrow{p}C$ 在 $B$ 处正合。短正合列
$$
0\longrightarrow A\xrightarrow{i}B\xrightarrow{p}C\longrightarrow0
$$
还要求 $i$ 单射、$p$ 满射。此时 $B/i(A)\cong C$。关于 $B$ 何时能拆成 $A\oplus C$，可以直接用核与商回答。若存在 $s:C\to B$ 使 $ps=1_C$，对每个 $b\in B$，取 $c=p(b)$，再由 $b-s(c)\in\ker p$ 唯一写成 $i(a)$。这给出同构 $(a,c)\mapsto i(a)+s(c)$。反之，若存在回缩 $r:B\to A$ 使 $ri=1_A$，则 $p$ 在 $\ker r$ 上为同构到 $C$：给定 $c$ 选原像 $b$，$b-i r(b)$ 有同一像且在 $\ker r$ 中；若 $b$ 躺在 $\ker r\cap\ker p$，写成 $i(a)$ 则 $a=0$。取限制的逆给出截面。故两种分裂条件等价。

在 $0\to\mathbb Z\xrightarrow{\times 2}\mathbb Z\to\mathbb Z/2\mathbb Z\to0$ 中，商的 $[1]$ 若有线性截面下的像，这个整数必须被 $2$ 消去，只能为零，无法投回 $[1]$。因此这条短正合列不会给出直和分解。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="module-free-cyclic">

**练习 9.1.** 求由 $e_1,e_2$ 生成、满足 $2e_1=0$ 和 $e_1+e_2=0$ 的阿贝尔群。

</div>

<div data-mb-exercise="module-infinite-sums">

**练习 9.2.** 设 $M_i=\mathbb Z$（$i\ge1$）。写出 $\bigoplus_iM_i$ 到 $\mathbb Z$ 的坐标和同态，并说明为什么不能用相同的有限和公式在整个积上定义它。

</div>

<div data-mb-exercise="module-split-example">

**练习 9.3.** 证明 $0\to K\to K\oplus N\to N\to0$ 用第一因子的包含与第二因子的投影时正合且分裂。

</div>
