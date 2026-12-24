# 第三十四章　Grassmannian 的切超平面，为什么要找交替形式的核

一张 Plücker 超平面本身已经能判断某个二平面上的一对向量是否互相正交，但要在 Grassmannian 上相切，还要让这个判断在二平面发生一阶倾斜时保持为零。于是只要求两条原来选定的向量配对为零并不够：每条向量都必须和空间里任意方向的向量配对为零。这个更强的条件，把切超平面、切点的整族和对偶簇的维数都还原成同一个核计算。

## 34.1　二平面一阶移动的两部分

在 $\mathbb C$ 上取 $n$ 维向量空间 $V$，$n\ge4$。用[第二十八章](28_grassmann_charts_and_general_plucker_relations.md)的 Plücker 嵌入
$$
 G=\operatorname{Gr}(2,V)\longrightarrow\mathbb P(\Lambda^2V),\qquad
 L=\langle u,v\rangle\longmapsto[u\wedge v].
$$
这里的「二平面」指向量空间中的二维子空间，它在 $\mathbb P(V)$ 中是一条射影直线。固定补空间 $W$ 使 $V=L\oplus W$，邻近的二平面写成线性映射 $L\to W$ 的图。若 $u$、$v$ 的一阶改变量分别是 $a,b\in W$，则
$$
 (u+t a)\wedge(v+t b)
   =u\wedge v+t(a\wedge v+u\wedge b)+t^2 a\wedge b .
$$
加入沿 $u\wedge v$ 的缩放方向，Plücker 点的射影切空间对应的向量子空间为
$$
 \widehat T_LG=u\wedge V+v\wedge V=L\wedge V .
\tag{34.1}
$$
由图坐标可知写出的方向全部实现；唯有 $\Lambda^2L$ 那一维是从仿射锥的缩放加入的。维数核对为 $\dim\widehat T_LG=1+2(n-2)$，故射影切空间维数 $2(n-2)$，正合 Grassmannian 的维数。

## 34.2　把切超平面读成核的包含

任一非零交替形式 $\omega\in\Lambda^2V^*$ 在 $\Lambda^2V$ 上给线性读数 $u\wedge v\mapsto\omega(u,v)$，故定出超平面 $H_\omega$。记它的核为
$$
 \ker\omega=\{x\in V:\omega(x,y)=0\text{ 对所有 }y\in V\}.
$$

**定理 34.1（切点与对偶簇）。** $H_\omega$ 在 $L$ 处与 $G$ 相切，当且仅当 $L\subseteq\ker\omega$。因而它的全部切点构成 $\operatorname{Gr}(2,\ker\omega)$。特别地，
$$
 G^\vee=\{[\omega]\in\mathbb P(\Lambda^2V^*):\dim\ker\omega\ge2\}.
\tag{34.2}
$$

**证明。** 相切就是超平面包含 (34.1) 所示的整个切空间。用 $u\wedge w$、$v\wedge w$ 读它的方程，得到 $\omega(u,w)=\omega(v,w)=0$ 对所有 $w$ 成立，这恰好是核的包含。反过来若核包含 $L$，这两个式子让超平面消去全部切方向及 Plücker 点本身，故相切。存在这样的 $L$ 当且仅当核维数至少二。右侧是由秩上界给出的闭集，所以在定义对偶簇时再取闭包也不会添入别的点。$\square$

请区别 $H_\omega$ 包含 $L$ 对应的 Plücker 点与它在那里相切：前者只要求 $\omega(u,v)=0$，即 $L$ 在 $\omega$ 下各向同性；后者才要求 $L$ 落进核。若 $\omega$ 非退化，前一种超平面截面仍可非空，却没有切点。

## 34.3　偶维与奇维的对偶有不同余维

交替形式的秩为偶数。确实，若形式非零，就可选 $\omega(u,v)\ne0$ 的一对向量，把它们张成的二平面拆为非退化块；减去该块上的分量后得到正交补。在补空间上重复，最后剩下的是核。因此在 $n$ 偶数时，(34.2) 要求秩至多 $n-2$；在 $n$ 奇数时，要求秩至多 $n-3$。

对一个固定的偶数秩 $r>0$，令 $c=n-r$。先选择 $c$ 维核，耗费 $cr$ 个维数；再在 $V/\ker\omega$ 上选择一个非退化交替形式至比例，耗费 $\binom r2-1$ 个维数。这个计数可以在核的图坐标上实现：图坐标给出商空间的局部基，非退化只是在其中去掉行列式为零的闭集。所以这个秩层在整个射影交替形式空间内的余维是
$$
 \binom n2-1-\left(cr+\binom r2-1\right)=\binom c2 .
\tag{34.3}
$$
较低秩可以由较高秩退化得到：在原核上添若干个大小为 $t$ 的非退化二阶块，$t\ne0$ 时秩增加，令 $t\to0$ 回到原形式。因此对偶簇的最高秩层稠密。偶维时一般核二维，余维一，超平面只在一个二平面处切；奇维时一般核三维，余维三，它的切点集是 $\operatorname{Gr}(2,3)\cong\mathbb P^2$，通过取所湮灭的一维对偶方向得此同构。

**例 34.2。** 当 $n=5$ 时，对偶恰由秩二交替形式组成（零形式没有射影点）。它们每个都能写成 $\alpha\wedge\beta$，其中 $\alpha,\beta$ 独立；反之这种式子的秩为二。于是对偶是对偶向量空间里的另一个 $\operatorname{Gr}(2,5)$。当 $n=6$ 时，对偶含秩四的一般点和秩二的较低层；下一章会算出这两处的局部方程为何不同。

关于这种 Grassmannian–Pfaffian 对偶在七维的具体几何构造，可参阅 [Borisov 与 Căldăraru](https://sites.math.rutgers.edu/~borisov/pubs/pdf/0608404.pdf)。本章只讨论经典射影对偶，不把它与导出范畴的对偶概念混为一谈。

## 习题

<div data-mb-exercise="ch34-ex01">

对 $V=\mathbb C^4$，求 $L=\langle e_1,e_2\rangle$ 处的切超平面在 Plücker 坐标里的方程，并写出代表它的交替形式及其核。

</div>

<div data-mb-exercise="ch34-ex02">

在 $\mathbb C^5$ 中取 $\omega=e_1^*\wedge e_2^*$。给出它的切点集，并用核中的三个基向量直接写出切点集在 Plücker 空间里所张的射影平面。

</div>

<div data-mb-exercise="ch34-ex03">

在 $\mathbb C^8$ 的射影交替形式空间内，求秩四层与秩六层的维数、余维及各自的一般切点集维数。不要将交替形式空间的维数误认成原 Grassmannian 的维数。

</div>

<div data-mb-exercise="ch34-ex04">

给定秩为 $r_0$ 的交替形式 $\omega_0$，且 $0<r_0<r\le2\lfloor n/2\rfloor$（两秩均为偶数），明确构造一参数形式族，使非零参数时秩为 $r$、零时回到 $\omega_0$。说明何以整个秩不超过 $r$ 的射影闭集是不可约的。

</div>

<div data-mb-exercise="ch34-ex05">

取 $\omega=e_1^*\wedge e_2^*+e_3^*\wedge e_4^*$ 于 $\mathbb C^4$，以及 $L=\langle e_1,e_3\rangle$。验证 $H_\omega$ 经过 $L$ 的 Plücker 点，却不在此处相切，并给出一阶项读数非零的具体二平面变动。

</div>

[本章习题解答](SOLUTIONS.md#第三十四章)
