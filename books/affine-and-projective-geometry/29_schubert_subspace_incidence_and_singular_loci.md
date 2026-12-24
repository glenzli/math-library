# 第二十九章　一个相交条件如何产生 Schubert 奇点

三维射影空间里，“与一条固定直线相交”是一个自然条件，但所有满足条件的线并不组成光滑曲面：其中恰有一条特殊的线是奇点。把直线换成一般的子空间，可以看到同一个机制。真正使条件退化的不是“已经相交”，而是交集比要求的大。我们先用上一章的图坐标算出小矩阵，再比较原地的切空间与实际维数，最后用记录相交方向的方法把奇点展开。

## 29.1 分清自动条件与真正的限制

设 $V$ 是 $n$ 维复向量空间，$F\subset V$ 的维数为 $f$，令 $q=n-f$。Grassmann 簇中考虑闭代数集合
$$
X_s(F)=\{U\in\operatorname{Gr}(r,V):\dim(U\cap F)\ge s\}.
\tag{29.1}
$$
它是一类 Schubert 关联簇，这里只加这一个条件，并视为约化簇。因为 $\dim(U\cap F)\ge \max(0,r-q)$，若 $s$ 不超过该下界，(29.1) 是全 Grassmann 簇；若 $s>\min(r,f)$，则为空。其余情形称为真关联条件。以下取 $\max(0,r-q)<s\le\min(r,f)$。

**命题 29.1（图中的秩切片）。** 设 $U_0\in X_s(F)$、$t=\dim(U_0\cap F)$。存在以 $U_0$ 为原点的 Grassmann 图，使 $X_s(F)$ 是下列矩阵秩锥与一个仿射空间的积：
$$
D_{q-r+t,t}^{\,t-s}
 =\{A\in\operatorname{Mat}_{(q-r+t)\times t}(\mathbb C):
          \operatorname{rank}A\le t-s\}.
\tag{29.2}
$$
这个秩条件是因为新子空间 $\widetilde U$ 的交维数在图内恰为 $t-\operatorname{rank}A$。

**证明。** 写 $S=U_0\cap F$、$U_0=S\oplus T$、$F=S\oplus F'$, 再选 $H$ 使 $V=S\oplus T\oplus F'\oplus H$。此时 $V/F$ 从 $T\oplus H$ 识别，而 $\dim H=q-r+t$。图上的新子空间是 $Z:S\oplus T\to F'\oplus H$ 的图。商映射将图中参数 $(x,y)\in S\oplus T$ 送到
$$
\bigl(y,\ A x + (Z_H|_T)y\bigr),\qquad A=Z_H|_S .
$$
它的核先要求 $y=0$，再要求 $Ax=0$。映射 $Z$ 的其余块不受限制，便是仿射因子。$\square$

## 29.2 相交太多，正是奇异处

**定理 29.2（维数和奇点）。** 对真关联条件，$X_s(F)$ 在 Grassmann 簇中的余维是 $s(q-r+s)$，光滑点恰是满足 $\dim(U\cap F)=s$ 的点。因此奇异集为 $X_{s+1}(F)$；若 $s=\min(r,f)$，则奇异集为空。

**证明。** 先分析 $a\times b$ 矩阵秩至多 $\ell$ 的空间，其中 $0\le\ell<\min(a,b)$。对 $\ell=0$ 它只是原点。若 $\ell>0$，每个这样的矩阵都能分解成一个 $a\times\ell$ 与一个 $\ell\times b$ 矩阵的积，所以秩锥是不可约仿射空间在多项式映射下的像，因而不可约。秩恰为 $\ell$ 的非空开集上，选一个可逆 $\ell$ 阶块 $C$。写矩阵为 $\begin{pmatrix}C&E\\G&J\end{pmatrix}$，块消元给 $J=GC^{-1}E$；其余块自由，故秩锥维数为 $\ell(a+b-\ell)$，余维为 $(a-\ell)(b-\ell)$。在原点，每条秩一矩阵方向都是秩锥内一整条直线。这些方向含全部矩阵单位，故原点的 Zariski 切空间是整个矩阵空间；当 $\ell>0$ 时，秩锥又是真子集且维数更小，所以原点奇异。

在 (29.2)，用 $a=q-r+t,b=t,\ell=t-s$。真关联条件保证 $a-\ell=q-r+s>0$ 且 $b-\ell=s>0$，故上述算出的余维处处为 $s(q-r+s)$，各图的中心在 $\ell=0$ 时光滑、在 $\ell>0$ 时奇异。这正给两个交维数的判据，并包括奇异集为空的端点。$\square$

**例 29.3。** 取 $n=4,r=f=2,s=1$，则 $X_1(F)$ 是空间中与 $\mathbb P(F)$ 相交的直线组成的三维簇。唯一可能有 $t>1$ 的点是 $U=F$。在该点的 Grassmann 图，方程是一个 $2\times2$ 矩阵的行列式为零；它就是第十六章 Klein 曲面的切超平面截面。可用同一个坐标检查：若 $F=\operatorname{span}(e_1,e_2)$，相交条件是 $p_{34}=0$，在 $p_{12}=1$ 图变成二阶行列式。

## 29.3 记住一个相交子空间

**命题 29.4（光滑关联解消）。** 令
$$
Y_s(F)=\{(W,U):W\subset F,\ \dim W=s,\ W\subset U,\ \dim U=r\}.
\tag{29.3}
$$
投影 $(W,U)\mapsto U$ 是从光滑簇 $Y_s(F)$ 到 $X_s(F)$ 的射影双有理映射。它在 $\dim(U\cap F)=s$ 的开集上是同构，在交维数为 $t$ 的点上纤维为 $\operatorname{Gr}(s,U\cap F)$。

**证明。** 先投影到 $\operatorname{Gr}(s,F)$。固定 $W$ 后，可以在 $V/W$ 任选一个 $(r-s)$ 维子空间，对应得到 $U$。在 $W$ 的一个图上，把 $F$ 写成固定的 $s$ 维空间及它的固定补空间，$W$ 在其中是一个图；再加 $F$ 在 $V$ 中的固定补空间，得到一个处处与 $W$ 互补的固定 $(n-s)$ 维空间。以此识别 $V/W$，(29.3) 局部是两个光滑 Grassmann 图族的平凡乘积。特别地 $Y_s(F)$ 光滑且不可约：基和纤维的坐标图覆盖使它局部为不可约开集，任意两个基图的交有非空纤维，而 Grassmann 簇本身不可约（满行秩矩阵的不可约开集连续满射到它）。

另一方面，$W\subset U$ 是闭条件：在图中是 $W$ 到 $V/U$ 的映射为零。因此 (29.3) 是 $\operatorname{Gr}(s,F)\times\operatorname{Gr}(r,V)$ 的闭子簇；由 Grassmann 的 Plücker 嵌入知投影是射影映射。其像恰为 (29.1)，故后者也不可约。纤维描述来自 (29.3)。交维数恰为 $s$ 的点存在：在 $F$ 中选出 $s$ 维，在一个补空间中选出 $r-s$ 维即可。此非空开集上唯一的 $W$ 是 $U\cap F$。以某个非零极大子式把 $U\to V/F$ 的核作行消元，可以在相同开图上用正则系数求出一个核基，故 $U\mapsto (U\cap F,U)$ 正则，是投影的逆。$\square$

这不是说换一个坐标系就能让原来的奇点消失。解消增加了选择：相交过多处的一个点，被替换为其中所有恰好 $s$ 维的选择。

## 习题

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 在 $\mathbb C^6$ 取 $F=\operatorname{span}(e_1,e_2,e_3)$、$U_0=\operatorname{span}(e_1,e_2,e_4)$。写出 $X_1(F)$ 和 $X_2(F)$ 的图中方程。若图映射 $Z$ 满足 $Z(e_1)=e_3+e_5$、$Z(e_2)=2e_5$、$Z(e_4)=e_6$，求其图与 $F$ 的交。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 在 $\operatorname{Gr}(3,\mathbb C^7)$ 取 $\dim F=4,s=1$。求 $X_1(F)$ 和奇异集的维数；分别写出交维数为 $2$ 和 $3$ 时的横向秩锥。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 设 $F$ 是一维向量空间、$1\le r<n$。给出 $X_1(F)$ 与 $\operatorname{Gr}(r-1,V/F)$ 的双向映射，检查它的余维和奇异集。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 在 $\operatorname{Gr}(3,\mathbb C^6)$ 取 $\dim F=3,s=1$。在交维数 $t=2,3$ 的层上分别求解消的纤维、该层逆像的维数；判断解消逆像的异常集合是否含有除子。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 设 $r=q$。证明 $X_1(F)$ 在 Plücker 嵌入中由一个坐标超平面切出。再到 $U_0$ 的交维数为 $t$ 的图中说明：当 $t>1$ 时，这个超平面为何包含 Grassmann 簇在 $U_0$ 的整个嵌入切空间。

</div>

[查看本章题解](SOLUTIONS.md#第二十九章)
