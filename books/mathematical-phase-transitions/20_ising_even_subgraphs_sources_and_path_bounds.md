# 第二十章　偶子图展开与 Ising 两点函数的路径界

不必先数完所有自旋配置，再问两个自旋有多相关。对每条边先展开它的 Boltzmann 因子；把自旋求和之后，留下的是端点度数满足某种奇偶性的边集合。配分函数只留下偶子图，而两点函数恰好在所问的两个顶点留下奇度。这个差异让路径直接进入估计。我们会用两种相反的操作：从已有的边集中抽出一条路径得到上界，沿指定路径翻转边的选与不选得到下界。

## 20.1 每个顶点独立消掉奇次幂

令 $G=(V,E)$ 是有限无向简单图。每个顶点配置自旋 $\sigma_v\in\{-1,1\}$。对边 $e=\{u,v\}$，取耦合强度 $K_e\ge0$，也允许给它一个固定符号 $\eta_e\in\{-1,1\}$。无外场时配分函数及平均为
$$
Z(\eta,K)=\sum_{\sigma}\exp\Bigl(\sum_{e=\{u,v\}}K_e\eta_e\sigma_u\sigma_v\Bigr),
\qquad
\langle F\rangle_{\eta,K}
=Z(\eta,K)^{-1}\sum_\sigma F(\sigma)\exp\Bigl(\sum_e K_e\eta_e\sigma_u\sigma_v\Bigr).
$$
记 $t_e=\tanh K_e$。对边集 $A$，记 $t(A)=\prod_{e\in A}t_e$、$\eta(A)=\prod_{e\in A}\eta_e$，空积为 $1$；记 $\partial A$ 为 $(V,A)$ 中度数为奇数的顶点集合。这里的“边界”是组合意义的，和图在空间中的外圈无关。

**定理 20.1（高温图展开）。** 对任意顶点集 $U\subseteq V$，
$$
Z(\eta,K)\left\langle\prod_{u\in U}\sigma_u\right\rangle_{\eta,K}
=2^{|V|}\prod_{e\in E}\cosh K_e \sum_{\partial A=U}\eta(A)t(A).
\tag{20.1}
$$
特别地，$U=\varnothing$ 给配分函数，$U=\{a,b\}$ 给两点函数分子。若 $|U|$ 为奇数，平均为零。

**证明。** 利用 $\sigma_u\sigma_v\in\{-1,1\}$，逐边写成
$$
e^{K_e\eta_e\sigma_u\sigma_v}
=\cosh K_e\,\bigl(1+t_e\eta_e\sigma_u\sigma_v\bigr).
$$
在每个因子选常数项或第二项，选第二项的边组成 $A$。乘上观测量后，$\sigma_v$ 的指数为 $\deg_A(v)+\mathbf 1_{\{v\in U\}}$。对 $\sigma_v=\pm1$ 求和，偶指数给 $2$，奇指数给 $0$；这些求和可逐个顶点作。于是只有 $\partial A=U$ 的边集留下相同的因子 $2^{|V|}$，得到（20.1）。每个有限图的奇度点数为偶数，所以奇数 $|U|$ 时没有留下的边集。

虽然惯称“高温”展开，（20.1）是有限和的恒等式，不需要 $K_e$ 很小。小耦合的作用是让较长的边集权重衰减，而不是保证代数展开本身收敛。

**例 20.2（三角形）。** 三条边都取正号，权重分别为 $t_{ab},t_{bc},t_{ca}$。偶子图只有空集和整个三角形。要使 $a,b$ 为奇度，或者选单边 $ab$，或者选 $ac,cb$，故
$$
\langle\sigma_a\sigma_b\rangle=
\frac{t_{ab}+t_{ac}t_{bc}}{1+t_{ab}t_{bc}t_{ca}}.
$$
分子是两条路的权重和，但配分函数还记住了闭环，不能把两条路的贡献直接当成相关值。

## 20.2 先抽一条路，或事先指定一条路

本节只取铁磁符号 $\eta_e=1$。令 $W_U=\sum_{\partial A=U}t(A)$，$W_\varnothing\ge1$。任取不同顶点 $a,b$，$\Gamma(a,b)$ 记两点之间的简单路径集合，并把路径视为其边集。

**定理 20.3（路径上界与下界）。** 任意 $\gamma_0\in\Gamma(a,b)$ 都给出下界，同时有上界
$$
t(\gamma_0)\ \le\ \langle\sigma_a\sigma_b\rangle\
\le\sum_{\gamma\in\Gamma(a,b)} t(\gamma).
\tag{20.2}
$$
若两点不连通，相关为零。

**证明。** 首先，在任一 $\partial A=\{a,b\}$ 的子图中，$a,b$ 必在同一分量，因为每个分量的奇度点数都是偶数。选其中一条从 $a$ 到 $b$ 的简单路径 $\gamma(A)$；只要固定一个选路规则即可。删去该路径，剩余边集 $H=A\setminus\gamma(A)$ 满足 $\partial H=\varnothing$：删去路径只翻转两个端点的度数奇偶性。映射 $A\mapsto(\gamma(A),H)$ 单射，因为两部分的并恢复 $A$，且 $t(A)=t(\gamma(A))t(H)$。固定路径后，让 $H$ 遍历所有偶子图只会增大权重和，因而 $W_{\{a,b\}}\le W_\varnothing\sum_\gamma t(\gamma)$。若没有路径，原分子也为空。

反过来，固定 $\gamma_0$。对称差 $H\mapsto H\triangle\gamma_0$ 将偶子图双射到边界为 $\{a,b\}$ 的子图：度数奇偶性按照模二相加，而重复作同一个对称差还原原集。对每个偶子图，有
$$
t(H)t(\gamma_0)=t(H\triangle\gamma_0)\prod_{e\in H\cap\gamma_0}t_e^2
\le t(H\triangle\gamma_0),
$$
因为 $0\le t_e\le1$。这个式子不除以任何 $t_e$，也适用于零耦合。求和并除以 $W_\varnothing$，得到下界。

对同一条关联，两个证明走的方向相反：上界从每个含源子图中抽一条不共边的路径，允许多算搭配；下界固定一条路径，通过奇偶的双射把每个偶子图变成一个含源子图。

**推论 20.4（树与高温有限距离界）。** 若 $G$ 为树，则 $\langle\sigma_a\sigma_b\rangle$ 等于唯一简单路径的边权乘积。更一般地，若图的最大度数不超过 $\Delta\ge2$，边权都不超过 $t_*$，且 $(\Delta-1)t_*<1$，则图距离为 $d\ge1$ 的两点满足
$$
0\le \langle\sigma_a\sigma_b\rangle
\le \frac{\Delta t_*[(\Delta-1)t_*]^{d-1}}{1-(\Delta-1)t_*}.
\tag{20.3}
$$

**证明。** 树的上下界是同一个路径权重。一般图中，长度为 $\ell$ 的简单路径从 $a$ 出发时，第一步最多 $\Delta$ 种，随后每步不能立刻退回，至多 $\Delta-1$ 种；排除其他已访问顶点只会减少选择。即使再要求终点是 $b$，总数仍不超过 $\Delta(\Delta-1)^{\ell-1}$，边权积至多是 $t_*^\ell$。对 $\ell\ge d$ 求等比和，得到（20.3）。$t_*=0$ 时所有不同顶点的相关为零，公式按 $d=1$ 时的零次幂为 $1$ 理解。

[第七章](07_random_cluster_comparison_and_planar_duality.md)通过开边概率的比较也得到一类高温充分界；这里直接用 $t_e=\tanh K_e$，且能保留每条路径的不同边权。它不把任意充分界当作临界值。下章在有限环面上重新允许符号 $\eta_e$，闭合子图的周回奇偶不同，几组配分和因此分开。

## 习题

<div data-mb-exercise="ch20-ex01">

在长度为 $L\ge3$ 的有限环上取共同边权 $t$，两点间一条弧的长度为 $d$，$1\le d<L$。用偶子图展开求配分函数的边集因子和两点函数。

</div>

<div data-mb-exercise="ch20-ex02">

树上给定偶数个观测顶点 $U$。证明对于任意边 $e$，是否应放进边集与删去 $e$ 后某一侧含 $U$ 的奇偶有关，并由此给出 $\partial A=U$ 的唯一边集。求三叶星形树中四个顶点自旋乘积的平均。

</div>

<div data-mb-exercise="ch20-ex03">

完全图 $K_4$ 上所有边都取共同耦合 $K$。按大小列出偶子图数量，求配分函数，并用对共同参数求导把一条边的两点函数写成 $t=\tanh K$ 的有理函数。

</div>

<div data-mb-exercise="ch20-ex04">

三角形只有边 $ab$ 的耦合符号为负，其余为正，三边 $0<t<1$ 相同。算出 $\langle \sigma_a\sigma_b\rangle$，说明路径正权估计不能直接用于有负号的模型。

</div>

<div data-mb-exercise="ch20-ex05">

方格矩形有两个内点 $a,b$，在同一行且横距 $d\ge1$，每条水平边权为 $h\in(0,1)$、每条竖直边权为 $v\in(0,1)$。写出（20.2）的一个下界；若 $3\max(h,v)<1$，再写一个不依赖矩形总大小的上界。特意选择含竖直绕行的一条路径，可以改善所写的下界吗？

</div>
