# 第二十六章　自旋求和之后，只剩哪些子图：Ising 的偶边与整数流

几个格点的自旋相关并不只由它们之间最短的一条路给出。若先把每条边的 Boltzmann 因子展开，自旋求和会把大多数项逐个消掉，恰好留下符合顶点奇偶条件的子图。两点相关要让两个指定顶点变成奇点，四点相关也有自己的奇点集。这样同一个配分函数可以从有限边子集来算，也可以看成整数边重数的总权重；后者还保留了每条边的多重度，便于下一章把两份流合在一起重新着色。

## 26.1　零外场的每个相关量都有源点

固定有限无向简单图 $G=(V,E)$，边耦合 $K_e\ge0$（可以把逆温度吸收到 $K_e$），没有外场。自旋 $\sigma_v\in\{-1,1\}$ 的权重为 $\exp(\sum_{e=xy}K_e\sigma_x\sigma_y)$，配分函数记 $Z$，相应期望写 $\langle\cdot\rangle$。对顶点集 $A$ 定义 $\sigma_A=\prod_{v\in A}\sigma_v$，空乘积为一；$\sigma_A\sigma_B=\sigma_{A\triangle B}$，其中 $\triangle$ 为对称差。

对子边集 $F\subseteq E$，记 $\partial F$ 为在 $F$ 中度数为奇的顶点集合，称为源点集。记 $t_e=\tanh K_e$，$t(F)=\prod_{e\in F}t_e$。以下的“流”只记边重数，不是带方向、每点守恒的网络流。

**定理 26.1（高温子图展开）。** 对每个 $A\subseteq V$，
$$
 Z=2^{|V|}\left(\prod_{e\in E}\cosh K_e\right)
       \sum_{\partial F=\varnothing}t(F),\qquad
 \langle\sigma_A\rangle=
 \frac{\displaystyle\sum_{\partial F=A}t(F)}
      {\displaystyle\sum_{\partial F=\varnothing}t(F)} .
\tag{26.1}
$$
分子和中若没有符合条件的 $F$，值为零。尤其相关都非负，$|A|$ 为奇数时一定为零。

**证明。** 对每条边使用 $e^{K_e\sigma_x\sigma_y}=\cosh K_e(1+t_e\sigma_x\sigma_y)$。将一组选择第二项的边记成 $F$，乘上 $\sigma_A$ 后，在顶点 $v$ 的自旋指数为 $\deg_F(v)+\mathbf1_{\{v\in A\}}$。若任一项为奇，求和该自旋就相消；若全偶，求和产生 $2^{|V|}$。全偶恰为 $\partial F=A$。空集 $A$ 给 $Z$，相除得 (26.1)。所有 $t_e$ 非负，分母至少有空边集的权重一；奇点数为偶由度数和等于两倍边数得出。

这个式子并未要求 $K_e$ 很小。“高温”说的是展开变量 $t_e$ 在弱耦合时小；有限图上等式也可用于大的 $K_e$。若 $K_e=0$，任何含 $e$ 的边集权重为零，判断是否有正相关时应把这条边视作不存在。

## 26.2　树上只有路径，绕环才有替代

**命题 26.2（树与单环上的两点相关）。** 在树上，两点 $x,y$ 的相关是唯一路径 $P$ 上的乘积 $t(P)$。若整个图是一条简单环，有两条 $x$ 到 $y$ 的弧 $P_1,P_2$，则
$$
 \langle\sigma_x\sigma_y\rangle
 =\frac{t(P_1)+t(P_2)}{1+t(E)} .
\tag{26.2}
$$

**证明。** 对任意 $F,F'$，$\partial(F\triangle F')=\partial F\triangle\partial F'$，因为各点的度数奇偶按模二相加。树上无非空偶子图：非空边森林的某连通分量有边，就有度为一的叶。对任一满足两源点的 $F$，拿它和唯一路径作对称差，得到偶子图，只能为空。因此分子是路径乘积，分母是一。若图是单环，一个偶子图含某条边就必须也含相接的下一条，直至填满整环，所以偶子图恰为空集和整环。对弧 $P_1$ 作对称差把两源点子图一一送到这两个偶子图，反过来就是 $P_1,P_2$，得公式。

**例 26.3（连通性先于权重大小）。** 在仅保留正耦合边的图里，$\langle\sigma_A\rangle>0$ 当且仅当每个连通分量含偶数个 $A$ 中顶点。必要性来自各分量内的度数和。充分性可在每分量配对这些顶点，对每对任选一条路径，再取所有路径边集的对称差。内部顶点的奇偶相消，源点恰为 $A$；保留的每条边耦合为正，因而该子图有正权重。零耦合处有图论边，不代表可以传递这种正相关。

## 26.3　把同一条边的次数留下，就得到随机流

设 $n=(n_e)_{e\in E}\in\mathbb Z_{\ge0}^{E}$，定义
$$
 w(n)=\prod_{e\in E}\frac{K_e^{n_e}}{n_e!},\qquad
 \partial n=\left\{v:\sum_{e\ni v}n_e\text{ 是奇数}\right\},\qquad
 \mathcal Z_A=\sum_{\partial n=A}w(n).
\tag{26.3}
$$
用 $0^0=1$。支撑图的边是具有 $n_e>0$ 的边，它不一定与奇重数边集相同。一条边可以出现偶数次，在奇偶边界中没有贡献，却在支撑图中连接两点。

**定理 26.4（整数流展开与条件 Poisson 解释）。** 有 $Z=2^{|V|}\mathcal Z_\varnothing$、$\langle\sigma_A\rangle=\mathcal Z_A/\mathcal Z_\varnothing$。若 $\mathcal Z_A>0$，定义源为 $A$ 的随机流为概率质量 $w(n)/\mathcal Z_A$，限于 $\partial n=A$；这与让各边先独立取参数 $K_e$ 的 Poisson 变量、再对源点集 $A$ 条件化相同。它的奇重数边集 $F$ 的概率正比于 $t(F)$，限于 $\partial F=A$。

**证明。** 按普通指数级数展开每条边，$n_e$ 是选取的指数次数。与定理 26.1 一样，自旋和只在 $\partial n=A$ 时不为零，贡献 $2^{|V|}$。有限顶点和与级数的交换绝对收敛，因为 $\sum_n w(n)=\prod_e e^{K_e}$；故得到等式。各边独立的 Poisson 联合质量为 $e^{-\sum_e K_e}w(n)$，条件化后共同常数消掉。对一份给定的奇重数边集 $F$，逐边汇总偶项或奇项，所得分别为 $\cosh K_e$ 或 $\sinh K_e$；权重为 $\prod_e\cosh K_e$ 乘 $t(F)$，所以奇边概率如述。在 $F$ 已知且权重为正时，边重数仍独立，各自只被限制为给定奇偶。

两个表示记下的量不一样：只算配分函数与相关，可以把所有偶重数汇总掉；用两份同时发生的流谈连接事件时，重数为 $2$ 的边不能删。下一章的着色论证正依靠这个区别。

## 习题

<div data-mb-exercise="ch26-ex01">

**习题 26.1。** 四顶点链 $1-2-3-4$ 的 $t_e$ 依次为 $1/2,1/3,3/4$。算 $\langle\sigma_1\sigma_4\rangle$、$\langle\sigma_2\sigma_4\rangle$ 和 $\langle\sigma_1\sigma_2\sigma_3\sigma_4\rangle$，指出对应的边子集。

</div>

<div data-mb-exercise="ch26-ex02">

**习题 26.2。** 四环每边 $t_e=1/2$。求相邻点与对角点的两点相关。计算配分函数除以 $2^4\prod_e\cosh K_e$ 后的值。

</div>

<div data-mb-exercise="ch26-ex03">

**习题 26.3。** 只有一条耦合 $K>0$ 的边 $xy$。分别算空源流的 $n=0$ 概率与源为 $\{x,y\}$ 的流的 $n=1$ 概率。若 $K=0$，哪一个条件分布不再存在？

</div>

<div data-mb-exercise="ch26-ex04">

**习题 26.4。** 两条正耦合边 $ab,cd$ 之间只有一条零耦合边 $bc$。求 $\langle\sigma_a\sigma_d\rangle$ 与四点相关；用正边的连通分量复核这两个值为何一个为零、一个为正。

</div>

<div data-mb-exercise="ch26-ex05">

**习题 26.5。** 对不同的 $x,y$，借助式 (26.1) 证明 $\langle\sigma_x\sigma_y\rangle\le\sum_\gamma t(\gamma)$，其中 $\gamma$ 遍历所有简单的 $x$ 到 $y$ 路径。说明在树上为何取等。

</div>

[解答见本册习题解答](SOLUTIONS.md#第二十六章)。
