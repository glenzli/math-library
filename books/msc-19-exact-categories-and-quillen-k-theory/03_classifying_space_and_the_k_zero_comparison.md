# 第三章　从分类空间的闭路读出 Grothendieck 群

对非零向量空间 $X$，在 $Q\mathcal E$ 里从 $0$ 到 $X$ 至少有两条不同的边。一条选出零子空间，一条选出整个 $X$ 后再商到零。沿第二条走到 $X$，再逆着第一条返回，得到一个闭路。我们将证明这种闭路恰好记录 $[X]$，而复合跨度产生的三角形恰好让短正合列变成加法关系。

## 3.1 只用对象、边与三角形

给小范畴 $\mathcal C$，其**神经** $N\mathcal C$ 的 $n$ 单形是 $n$ 条可复合的态射构成的链。面映射删除端点，或把两个相邻态射复合，退化映射插入恒等。分类空间 $B\mathcal C$ 是该神经的几何实现。这个实现把每个非退化单形当作一个开胞，边界沿对应的面贴合。特别地，顶点是对象，边是非恒等态射，二维单形把连续走 $f,g$ 的路径和直接走 $gf$ 的路径连起来。如果某条边对应恒等，可把它视为常值路径。

我们使用基本群的一个标准外部输入。对连通 CW 复形，选取一维骨架的生成树后，基本群由剩余的带向边生成，逆向边给生成元的逆，关系来自二维胞的边界。更高维胞不改变基本群。[Hatcher，《Algebraic Topology》第 1 章 §1.2，命题 1.26](https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf#page=30)与[附录 §1.A，命题 1A.2](https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf#page=64)分别给出附加胞和生成树的计算。

对于 $Q\mathcal E$，令
$$
 u_X=(0\rightarrowtail X)_!,
 \qquad v_X=(X\twoheadrightarrow0)^!,
 \qquad g_X=[u_X^{-1}v_X]\in\pi_1(BQ\mathcal E,0).
\tag{3.1}
$$
边 $u_X$ 从 $0$ 指向 $X$，故这些边为一维骨架提供了以零对象为中心的生成树，$u_0$ 是常边。空间因此连通。复合和路径都用从右向左的记法，$u_X^{-1}v_X$ 表示先走 $v_X$ 再逆走 $u_X$。

对任一态射 $f:X\to Y$，写 $L_f=[u_Y^{-1} f u_X]$。由所列的基本群计算，全部这样的 $L_f$ 生成 $\pi_1(BQ\mathcal E,0)$，可用关系
$$
 L_{1_X}=1,\qquad L_{u_X}=1,\qquad L_{gf}=L_gL_f
\tag{3.2}
$$
给出呈示。第一类对应恒等边，第二类把生成树压掉，第三类来自复合三角形。即使 $gf$ 等于恒等，也仍给出相应三角形关系。

## 3.2 一条跨度的闭路只记录满态射一腿的核

若 $i:U\rightarrowtail Y$，则 $i_!u_U=u_Y$，故 $L_{i_!}=1$。若 $p:U\twoheadrightarrow X$，令 $k:K\rightarrowtail U$ 为它的核。用上一章的复合法计算 $p^!u_X$ 时，要将 $p$ 沿 $0\to X$ 拉回。这个拉回就是核对象 $K$，它到 $0$ 的满态射与到 $U$ 的容许单态射给出 $k_!v_K$。因此
$$
 p^!u_X=k_!v_K,\qquad
 L_{p^!}=[u_U^{-1}k_!v_K]=[u_K^{-1}v_K]=g_K.
\tag{3.3}
$$
于是任一跨度 $f=i_!p^!$ 都满足 $L_f=g_{\ker p}$，故这些 $g_K$ 已生成基本群。

若 $A\rightarrowtail B\xrightarrow{p}C$ 是所选正合列，则 $p^!v_C=v_B$，因为相反方向的两条容许满态射复合为 $B\twoheadrightarrow0$。由 (3.2)–(3.3) 有
$$
 g_B=g_Ag_C .
\tag{3.4}
$$
若 $t:X\to Y$ 是 $\mathcal E$ 中的同构，则 $t_!u_X=u_Y$，且 $t_!v_X=v_Y$。后一式的中间对象同构就是 $t$。故 $g_X=g_Y$，可用对象的同构类作为指标。分裂列使 $g_Ag_C=g_{A\oplus C}=g_{C\oplus A}=g_Cg_A$，所以生成元两两交换。式 (3.4) 从而给出一个满同态
$$
 \Psi:K_0^{\rm rel}(\mathcal E)\longrightarrow \pi_1(BQ\mathcal E,0),
 \qquad [X]\longmapsto g_X .
\tag{3.5}
$$

## 3.3 用核的可加性排除更多关系

给跨度 $f=[X\xleftarrow{p}U\xrightarrow{i}Y]$，记 $\kappa(f)=[\ker p]\in K_0^{\rm rel}(\mathcal E)$。因为变换中间对象的同构会给出核对象的同构，这个值定义良好。

**引理 3.1（复合时核的关系）。** 对可复合的 $Q$ 态射 $f,g$，有 $\kappa(gf)=\kappa(f)+\kappa(g)$。

**证明。** 仍以 $p:U\twoheadrightarrow X$、$q:V\twoheadrightarrow Y$ 为两条满态射腿，$P=U\times_Y V$。到 $U$ 的投影 $\pi_U$ 是 $q$ 的拉回，因此其核同构于 $\ker q$。具体而言，从 $\ker q$ 到 $V$ 的箭头与到 $U$ 的零箭头相容，从而给出一条到 $P$ 的箭头。测试一个满足 $\pi_U a=0$ 的 $a:T\to P$，其到 $V$ 的复合经 $q$ 也为零，故唯一通过 $\ker q$。这验证了核的识别。

把 $\pi_U:P\twoheadrightarrow U$ 沿 $\ker p\rightarrowtail U$ 再拉回。此时拉回对象就是 $\ker(p\pi_U)$，因为到 $P$ 的任意态射经 $p\pi_U$ 为零，恰在它经 $\pi_U$ 唯一通过 $\ker p$ 时成立。拉回投影到 $\ker p$ 是容许满态射，其核仍同构于 $\ker\pi_U$，理由同上。于是得到选定的正合列
$$
 \ker q\ \rightarrowtail\ \ker(p\pi_U)\ \twoheadrightarrow\ \ker p .
$$
它的加法关系正是所求。$\square$

**定理 3.2（零阶比较）。** 同态 $\Psi$ 是同构。若定义第 $i$ 阶 Quillen 群 $K_i(\mathcal E)=\pi_{i+1}(BQ\mathcal E,0)$（$i\ge0$），则第零阶恰是由正合列关系给出的 Grothendieck 群。

**证明。** 恒等与所有 $u_X$ 的满态射腿的核为零。由引理 3.1，$L_f\mapsto\kappa(f)$ 尊重 (3.2) 的所有关系，给出基本群到 $K_0^{\rm rel}(\mathcal E)$ 的同态 $\Phi$。它把 $g_X=L_{v_X}$ 送到 $[X]$，因为 $v_X$ 的满态射腿为 $X\twoheadrightarrow0$。因此 $\Phi\Psi$ 在所有 $[X]$ 上为恒等，$\Psi$ 单射。结合先前的满射，得到比较同构。$\square$

对正合函子 $F:\mathcal E\to\mathcal F$，关系群的映射把 $[X]$ 送到 $[F(X)]$。第二章的 $QF$ 将两条定义 $g_X$ 的边送到相应的 $F(0)\to F(X)$ 边。沿目标中选定的零对象到 $F(0)$ 的唯一同构换基点后，这两条边正好给出 $g_{F(X)}$。因此比较同构与正合函子相容。

例如对有限维向量空间，$\kappa$ 将跨度的闭路送到 $\dim\ker p$。其中 $g_k$ 送到 $1$，从任意维数 $n$ 的空间得到的 $g_{k^n}$ 正好是 $g_k^n$。这把分类空间的基本群与第一章的维数计算接在一起。

在 (1.2) 的模范畴里选用所有短正合列时，闭路满足 $g_R=g_k^2$。改用分裂结构，第一章的 $\dim_k(\varepsilon M)$ 可作为 $\Phi$ 后面的群值函数，给 $g_R$ 与 $g_k^2$ 不同的值。于是原来的范畴对象虽然相同，选定的跨度和接出的三角形却能改变基本群。Quillen 的原始表述见 [〈Higher Algebraic K-Theory I〉，§2，定理 1](https://people.math.rochester.edu/faculty/doug/otherpapers/Quillen-Higher-I.pdf#page=18)。

## 习题

[本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 把一个群 $G$ 看成只有一个对象的范畴，态射就是群元素，复合就是群乘法。用边与三角形呈示计算其分类空间的基本群。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 在有限维向量空间中，对例题 2.3 的 $f,g$，求 $L_f,L_g,L_{gf}$，用 $\dim\ker p$ 核验它们满足 (3.2)。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 对 $R=k[\varepsilon]/(\varepsilon^2)$ 的有限维模范畴，比较闭路 $g_Rg_k^{-2}$ 在两种正合结构的基本群中的值。给出能确证其非平凡性的具体同态。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 从有限维 $R$ 模忘掉 $\varepsilon$ 的作用，得到到有限维 $k$ 向量空间的正合函子。使用练习 1.5 的生成元，计算它分别在两种正合结构的 $K_0$ 上的同态和核。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 在有限维 $k$ 向量空间中，令 $p:k^2\to k$ 为首坐标投影，令 $q:k^3\to k^2$ 为前两坐标投影。计算 $q^!p^!$ 的左腿，并写出引理 3.1 的三个核与正合列。分别求三条边对应的闭路在 $\mathbb Z$ 中的值。

</div>
