# 第二章　用拉回复合 Quillen 的跨度

在向量空间 $Y$ 里，先选子空间 $U$，再取它的商 $U/K$，就能从 $Y$ 中读出另一个空间 $X$。若给出 $U/K\cong X$，这份数据可画成 $X$ 与 $Y$ 两端之间的一份跨度。要把两份跨度接起来，须找出下一份跨度中恰好落回前一个子空间的部分。拉回正好完成这件事。

## 2.1 容许单态射与满态射的拉回

沿用[第一章](01_exact_structures_and_grothendieck_groups.md)的小正合范畴 $\mathcal E$。给定容许单态射 $i:U\rightarrowtail Y$ 与容许满态射 $q:V\twoheadrightarrow Y$。

**引理 2.1（两条投影都有所需的容许性）。** 拉回 $P=U\times_Y V$ 存在。到 $U$ 的投影 $\pi_U:P\to U$ 是容许满态射，到 $V$ 的投影 $\pi_V:P\to V$ 是容许单态射。

**证明。** 第一条容许性及拉回的存在性来自正合公理。取一个容许满态射 $c:Y\twoheadrightarrow C$ 使 $i=\ker c$。复合 $cq$ 是容许满态射，故存在容许单态射 $j:K\rightarrowtail V$ 为其核。由 $cqj=0$，$qj$ 唯一通过 $i$ 因子分解，得到 $K\to U$。若给任意 $T$ 的两条态射 $a:T\to U,\ b:T\to V$ 满足 $ia=qb$，则 $cqb=0$，故 $b$ 唯一通过 $j$。由于 $i$ 是单态射，这个因子到 $U$ 的复合也必须是 $a$。因此 $K$ 和这两条箭头也是同一个拉回，$P\to V$ 与该核同构，因而容许。$\square$

## 2.2 用跨度定义一个范畴

定义 $Q\mathcal E$ 的对象为 $\mathcal E$ 的对象。一条态射 $f:X\to Y$ 由跨度
$$
 X\xleftarrow{\,p\,}U\xrightarrow{\,i\,}Y
\tag{2.1}
$$
的同构类表示，其中 $p$ 是容许满态射，$i$ 是容许单态射。两个跨度等价，若有中间对象的同构同时使到两端的箭头交换。端点 $X,Y$ 在这项等价里固定。

若 $g:Y\to Z$ 用 $Y\xleftarrow{q}V\xrightarrow{j}Z$ 表示，令 $P=U\times_Y V$。复合约定从右向左写为 $gf$，其代表如下式。
$$
 X\xleftarrow{\,p\pi_U\,} P\xrightarrow{\,j\pi_V\,} Z .
\tag{2.2}
$$
引理 2.1 与两类箭头的复合公理保证它仍是所需的跨度。

**命题 2.2（复合良定且结合）。** 公式 (2.2) 给出 $Q\mathcal E$ 的范畴复合，单位为中间对象等于端点且两个腿都是恒等的跨度。

**证明。** 改换 $U,V$ 的同构代表，会给相容的拉回图同构。由泛性质得到的拉回同构交换到两个端点的箭头，所以复合不依赖代表。若一侧跨度是恒等，拉回等同于另一份跨度的中间对象，给出两个单位律。

对三个可复合跨度，重复拉回的两种括法都是以下数据的泛对象。从任意测试对象分别给出到三个中间对象的态射，并要求相邻两条在共同端点处相等。第一种括法先满足第一项相等，第二种先满足后一项相等。两者都唯一满足同一组条件，故由泛性质有交换三条投影的同构，尤其交换最终到两端的箭头。这给出结合律。$\square$

若 $i:X\rightarrowtail Y$，以 $i_!$ 表示中间对象为 $X$ 的跨度，其满态射一腿是 $1_X$。若 $p:Y\twoheadrightarrow X$，以 $p^!$ 表示中间对象为 $Y$ 的跨度，其单态射一腿是 $1_Y$。于是 $i_!:X\to Y$ 与 $p^!:X\to Y$ 都是 $Q\mathcal E$ 的态射，第二条方向与原满态射相反。任一 (2.1) 都是 $i_!p^!$。在同一侧，复合退化为原有复合，例如 $(j i)_!=j_!i_!$，若 $q:Z\twoheadrightarrow Y$，则 $(p q)^!=q^!p^!$。这些等式由其中一个拉回箭头为恒等得到。

## 2.3 在子商中计算跨度

选 $i:U\rightarrowtail Y$ 为一个容许子对象。如果 $a:K\rightarrowtail U$ 是 $p$ 的核，$p$ 就给出从商 $U/K$ 到 $X$ 的同构，这里的商指所选列中 $a$ 的余核。反过来，给定两层容许子对象 $K\rightarrowtail U\rightarrowtail Y$ 与一个 $U/K\cong X$，用这个同构复合余核便得到 (2.1)。在固定 $U$ 和 $i$ 时，不同的 $p$ 给出不同的跨度，因为与 $i$ 相容的中间对象自同构只能是恒等。

**例题 2.3（拉回选出真正被使用的部分）。** 在有限维向量空间里，令 $f:k\to k^2$ 由包含 $i(x)=(x,0)$ 的 $i_!$ 给出，令 $g:k^2\to k^3$ 由投影 $q(x,y,z)=(x,y)$ 的 $q^!$ 给出。拉回是在 $k^3$ 中满足第二坐标为零的平面，通过 $(x,(x,0,z))\mapsto(x,0,z)$ 与 $U\times_{k^2}k^3$ 识别。这个平面到 $k$ 的满态射为 $(x,0,z)\mapsto x$，核是第三坐标轴。因此 $gf$ 选中了 $k^3$ 中一个二维子空间，并把它除以其中第三坐标轴。仅仅在两个端点间写一个线性映射，记录不到作为中间对象的这个平面。

正合函子指保持所选正合列的加性函子。这样的函子 $F:\mathcal E\to\mathcal F$ 把容许两腿的跨度送到同类跨度，并保持 (2.2) 的复合。为检验后者，在引理 2.1 的证明中把拉回看作 $cq$ 的核。$F$ 保持相应正合列，所以 $F(P)$ 是 $F(c)F(q)$ 的核，$F(i)$ 也是 $F(c)$ 的核。仍由引理中的泛性质，这就是 $\mathcal F$ 中所需的拉回。于是得到函子 $QF$。

$Q$ 范畴的标准定义见 [Weibel，《The K-book》第 IV 章，定义 6.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.IV.pdf#page=53)。第三章将用这些跨度构造边，用复合关系构造三角形。

## 习题

[本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 设 $k=\mathbb F_2$，在有限维 $k$ 向量空间中计算 $Q\mathcal E$ 从 $k$ 到 $k^2$ 的态射数。按中间子空间的维数分别计数。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 将例题 2.3 的 $i$ 换成 $i(x)=(0,x)$，其余数据相同。写出 $gf$ 的具体跨度、到 $k$ 的满态射及其核，并说明它与原例的复合何以不同。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 在有限维 $k$ 向量空间中，列出 $Q\mathcal E$ 中从 $0$ 到 $k$ 的全部态射。把各自后接由 $k\to k^2,\ x\mapsto(x,0)$ 诱导的容许单态射型 $Q$ 态射，说明得到 $k^2$ 中哪些子对象。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 对任意有限维向量空间 $X$，证明在 $Q\mathcal E$ 中任一 $X\to X$ 都来自向量空间自同构，且这些态射在复合下组成与 $\operatorname{GL}(X)$ 同构的群。指出与普通向量空间范畴的自态射集合之差。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 设 $i:X\rightarrowtail Y$ 是 $p:Y\twoheadrightarrow Z$ 的核，在 $Q\mathcal E$ 中令 $u_Z=(0\rightarrowtail Z)_!$，$v_X=(X\twoheadrightarrow0)^!$。用拉回验证 $p^!u_Z=i_!v_X:0\to Y$。

</div>
