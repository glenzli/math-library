# 第四十九章　仅拉长一条边：临界群在一个素数上的秩怎样跳变

若不把所有边一起细分，而只在某条边上添点，整个循环格仍没有变，只是每份环流通过该边时能量增加了。相对于旧的 Gram 基，这个改动是一个秩一矩阵。它容易计算新旧生成树数之比，但还存在一个更细的问题：对某个固定素数取模，临界群里含此素数的循环因子数究竟是增加一、减少一，还是不变？答案由旧矩阵零空间与新增方向的相对位置决定。只要先识别方向是否落进旧矩阵的像，再计算一个标量，就能分辨这三种情形。

## 49.1 循环格的秩一改动

设连通图 $G$ 的循环秩为 $g$，选取循环格整基列成边坐标矩阵 $Z$（大小为 $|E|\times g$），记 $S=Z^\mathsf T Z$。选定一条有向边 $e$，令 $a^\mathsf T$ 为 $Z$ 在该边的一行。将 $e$ 换成长度为 $1+t$ 的单位边链，其中 $t$ 为非负整数。依照[均匀细分的环流复制](48_uniform_edge_subdivision_and_critical_group_extensions.md)，只有这一行的能量被放大，故新 Gram 矩阵为
$$
 S'=S+t aa^\mathsf T .
$$
若 $e$ 是桥，所有循环在其上的系数为零，即 $a=0$。反过来若 $e$ 不是桥，它属于一个有向简单圈（自环可单独作为圈），该圈在这一边的系数为正负一。故 $a$ 非零，且各坐标的最大公因数为一，否则任何整循环在该边的系数都应为其公因数的倍数。

矩阵行列式引理给出
$$
 \det S'=\det S(1+t a^\mathsf TS^{-1}a).
$$
当 $g>0$，标量 $\alpha=a^\mathsf TS^{-1}a$ 正是整圈空间的实正交投影矩阵 $Z S^{-1}Z^\mathsf T$ 的第 $e$ 个对角元。根据[圈割投影与电势](43_integral_cycle_cut_discriminants_and_planar_anti_isometry.md)，其正交补的投影对应割空间，且该补投影的同一对角元等于边两端的有效电阻 $R_e$（自环时取零）：若 $B$ 是去根关联矩阵，该元为 $b_e^\mathsf T(BB^\mathsf T)^{-1}b_e$，其中 $b_e$ 为该边的关联列。故 $\alpha=1-R_e$，新临界群的阶为 $|K(G)|[1+t(1-R_e)]$。当 $g=0$ 时全图是树，改变任意边仍为树，直接得到阶一。

## 49.2 模素数的精确三分规律

设 $p$ 为素数，横杠表示模 $p$ 化为有限域矩阵或向量。定义 $N=\ker\bar S$，其维数是临界群中被 $p$ 整除的不变量因子个数。若 $\bar t=0$，则新零空间与旧零空间完全相同。下面设 $\bar t\ne0$。

**定理。** 若 $\bar a\notin\operatorname{im}\bar S$，则 $\dim\ker\overline{S'}=\dim N-1$。若 $\bar a\in\operatorname{im}\bar S$，取 $\bar y$ 满足 $\bar S\bar y=\bar a$，记 $c=\bar a^\mathsf T\bar y$，则
$$
 \dim\ker\overline{S'}=
 \begin{cases}
 \dim N,&1+\bar t c\ne0,\\
 \dim N+1,&1+\bar t c=0.
 \end{cases}
$$

**证明。** 对称性给 $\operatorname{im}\bar S=N^\perp$。先考虑 $\bar a$ 不在像内的情形。若 $\bar x$ 属于新零空间，等式 $\bar S\bar x=-\bar t\bar a(\bar a^\mathsf T\bar x)$ 迫使 $\bar a^\mathsf T\bar x=0$，否则右边不在旧像内。于是新零空间正好是 $N\cap\bar a^\perp$。由于 $\bar a\notin N^\perp$，后一条件在 $N$ 上是一个非零线性约束，维数减少一。

若 $\bar a=\bar S\bar y$，它与 $N$ 正交，所以 $c$ 不依赖所选 $\bar y$。零向量的方程等价于
$$
 \bar x+\bar t\bar y(\bar a^\mathsf T\bar x)\in N.
$$
设括号内所得向量为 $\bar z\in N$，对上式左乘 $\bar a^\mathsf T$ 得 $(1+\bar t c)(\bar a^\mathsf T\bar x)=0$。若系数非零，便知 $\bar a^\mathsf T\bar x=0$，新零空间仍是 $N$。若系数为零，则每个 $\bar x=\bar z+\lambda\bar y$ 都满足新方程，且这些向量已包含全部解。此时 $c=-1/\bar t\ne0$，故 $\bar y\notin N$，新零空间比 $N$ 增加一个维数。

特别地，若 $p$ 原来不整除群阶，则 $\bar S$ 可逆，$c$ 是 $\alpha=a^\mathsf TS^{-1}a$ 的模 $p$ 值。在这个情形下，可以用一个标量条件 $1+\bar t c=0$ 判断是否出现一个新的 $p$ 循环方向。若 $p$ 原来整除群阶，就不能直接在有限域取 $S^{-1}$，必须使用定理中关于像空间的分支。

## 49.3 三路连通图的完整群

设两端点由三条内部互不相交的路径连接，路径长度为 $a_1,a_2,a_3$，均为正整数，统一从一个端点定向到另一个。任何整循环在每条路上为常数，三份常数的和为零；以第一条路减第三条路、第二条路减第三条路作为整基，便有
$$
 S=\begin{bmatrix}a_1+a_3&a_3\\a_3&a_2+a_3\end{bmatrix}.
$$
令 $h=\gcd(a_1,a_2,a_3)$，则所有一阶子式的公因数为 $h$，行列式为 $a_1a_2+a_1a_3+a_2a_3$。因此临界群为
$$
 \mathbb Z/h\mathbb Z\oplus
 \mathbb Z/\left((a_1a_2+a_1a_3+a_2a_3)/h\right)\mathbb Z.
$$
每增加一条单位边长度，等价于某一路长度加一，其矩阵改变是前文的秩一形式。例如三路都为一时，旧群为三阶循环群；把任一路变为两段，得到五阶循环群。因此同一个素数的方向可以消失，而另一个素数的方向同时出现，不能把群阶的增大理解为原每个素数部分都增大。

## 习题

<div data-mb-exercise="ch49-ex01">

证明将一条桥换成任意长度的单位路径后，临界群连同原圈格判别配对不变。若该桥原来分隔两点，两点间的电阻改变多少？

</div>

<div data-mb-exercise="ch49-ex02">

在六边形上选一条边将其变成两段。取 $p=2,3,7$，分别用秩一更新定理求新旧零空间的维数，并核对新群。

</div>

<div data-mb-exercise="ch49-ex03">

三路连通图的路径长度为 $(1,1,1)$，将第一条变成两段。先用两张 Gram 矩阵求新旧群，再验证行列式改变的标量 $\alpha$。

</div>

<div data-mb-exercise="ch49-ex04">

将路径长度 $(2,4,6)$ 的三路连通图第一条路增加一段，求新旧不变量因子，并对 $p=2,3$ 逐个核对秩一跳变的分支。

</div>

<div data-mb-exercise="ch49-ex05">

若 $p$ 不整除旧群的阶，考虑 $t$ 在模 $p$ 的不同剩余类。证明至多一个剩余类使新群的阶被 $p$ 整除；解释何时一个也没有，何时恰好一个。

</div>
