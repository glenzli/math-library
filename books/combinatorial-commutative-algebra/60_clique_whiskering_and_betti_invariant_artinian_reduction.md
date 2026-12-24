# 第六十章　一个新点替代一整个团的配对：团分割加叶与 Betti 不变量

给每个原顶点各增加一个叶子，可以使任意图的面环成为 Cohen–Macaulay。但若原图中有一个团，任何独立集本来就至多使用团内一个顶点，是否需要为团内每个顶点分别增加叶子？事实上可将整个团与一个新点配对，该新点只连接团内所有原点。若将原图分割成不交的团，再对每个团添加一个新点，就可以得到更少变量的 Cohen–Macaulay 面环。尽管不同团分割能给出维数和几何结构不同的面环，它们在各自自然多项式环中的全部总分次 Betti 数却完全相同。这个现象来自同一个显式 Artinian 约化，而不仅仅是 Hilbert 分子的巧合。

## 60.1 团分割及统一的线性参数

设 $H$ 为有限简单图，顶点集 $V$ 有 $n$ 个元素。选定一个把 $V$ 分割为互不相交非空团的集合
$$
 V=C_1\sqcup\cdots\sqcup C_r.
$$
称 $C_j$ 为团是指其任意两个不同顶点之间都有边；单点也属于此类。定义新图 $W_\pi(H)$：保留原图，并对每个团 $C_j$ 新增一个顶点 $y_j$，该新增点只邻接 $C_j$ 内的全部顶点。这种构造通常仍称为团加叶；当团大小超过一时，新增点不是真正的度一叶子。使用同样的符号 $y_j$ 记对应变量，原顶点变量记为 $x_v$。

每个 $C_j\cup\{y_j\}$ 仍是团。独立集至多在每个此类块中选一个点。若一个极大独立集在某个块中完全没有点，则可将 $y_j$ 加入，因为它只连接该团内的原点，违背极大性。因此所有极大独立集恰在每块选择一个点，面环 $R_\pi$ 的维数为 $r$。

在其自然多项式环中设置
$$
 l_j=y_j+\sum_{v\in C_j}x_v,\qquad 1\le j\le r.
$$
由于线性换元可逆，原关系 $x_v y_j=0$（$v\in C_j$）可改写为
$$
 l_jx_v-x_v^2-\sum_{\substack{w\in C_j\\w\ne v}}x_vx_w=0.
$$
团条件使求和中每个乘积都是原图边关系。因此若用 $c(v)=j$ 表示 $v$ 所属团，则面环可呈示为
$$
 R_\pi=T[x_v:v\in V]/
 (x_v^2-l_{c(v)}x_v,\ x_vx_w:\{v,w\}\in E(H)),
 \qquad T=K[l_1,\ldots,l_r].
$$

## 60.2 自由基与 Cohen–Macaulay 性质

关系 $x_v^2=l_{c(v)}x_v$ 降低 $x$ 变量幂次；原图边关系杀掉非独立支集。因此原图独立集单项式 $x_I$ 仍在 $T$ 上张成环。为证明其无关性，以符号 $e_I$ 标记所有独立集，构造自由 $T$ 模，并定义交换乘法
$$
 e_Ie_J=
 \begin{cases}
 \bigl(\prod_{v\in I\cap J}l_{c(v)}\bigr)e_{I\cup J},
    &I\cup J\in\operatorname{Ind}(H),\\
 0,&\text{其他}.
 \end{cases}
$$
若多个支集之并不独立，两种括号的乘积都为零；若独立，每个重复顶点给参数因子，其指数只由该顶点出现次数决定。故该乘法结合。单位为空集符号，且 $e_{\{v\}}$ 满足呈示所需的全部关系。映射 $R_\pi\to\bigoplus_I T e_I$ 将 $x_I$ 送至 $e_I$，反向将 $e_I$ 送至 $x_I$，两者互逆。由此得到分次自由模同构
$$
 R_\pi\cong\bigoplus_{I\in\operatorname{Ind}(H)} T(-|I|).
$$
这与[逐点加叶的自由基](58_whiskered_graph_face_rings_and_explicit_free_basis.md)形式相同，唯一改变是参数个数从 $n$ 减至 $r$。它证明 $l_1,\ldots,l_r$ 是正则参数序列，且 $\operatorname{depth}R_\pi=\dim R_\pi=r$，所以在任意底域上 $R_\pi$ 是 Cohen–Macaulay 环。Hilbert 级数为
$$
 H_{R_\pi}(t)=\frac{I_H(t)}{(1-t)^r},
 \qquad I_H(t)=\sum_{I\in\operatorname{Ind}(H)}t^{|I|}.
$$
分母依赖团分割的块数，但 $h$ 多项式不依赖分割。

## 60.3 全部总分次 Betti 数为何与团分割无关

将全部 $l_j$ 置零，得到
$$
 R_\pi/(l_1,\ldots,l_r)
 =K[x_v:v\in V]/(x_v^2,\ x_vx_w:\{v,w\}\in E(H)).
$$
这个商环完全不含团分割数据。设它为 $A_H$，它也是逐点加叶图的 Artinian 约化。

设自然多项式环为 $S_\pi$，换元后为 $K[l_1,\ldots,l_r,x_v:v\in V]$。因参数序列在 $S_\pi$ 与 $R_\pi$ 上都正则，按照[正则参数约化保持极小分解](59_whiskered_graph_socle_last_betti_and_levelness.md)的证明，将 $R_\pi$ 的分次极小分解张量 $S_\pi/(l_1,\ldots,l_r)=K[x_v:v\in V]$，所得分解仍然正合而且极小。因此
$$
 \beta_{i,j}^{S_\pi}(R_\pi)
 =\beta_{i,j}^{K[x_v:v\in V]}(A_H)
 \quad\text{对所有 }i,j.
$$
当逐点分割、其他团分割乃至全部顶点形成一个大团时，右侧都相同。这说明各自自然变量环上的**总分次** Betti 多项式完全不变。不能直接把这个等式说成原顶点及新顶点公共多分次的一一对应，因为不同分割的顶点集合不同，且线性换元并未保留原变量的各自多重次数。

由上一章的末端 Betti 公式，所有这些面环的投射维数均为 $n$，正则度为 $\alpha(H)$，末端 $\beta_{n,n+d}$ 计数原图大小为 $d$ 的极大独立集。其 Cohen–Macaulay type、level 与 Gorenstein 判据也完全相同；不同的只是维数和多项式环变量总数，它们分别为 $r$ 和 $n+r$。

## 习题

<div data-mb-exercise="ch60-ex01">

对完全图 $K_3$，比较逐点分割与只取一个三点团的分割：分别写出自然变量总数、面环维数、深度、Hilbert 级数与共有的末端 Betti 数。

</div>

<div data-mb-exercise="ch60-ex02">

对原图三点路径，取团分割 $C_1=\{1,2\},C_2=\{3\}$，写出新图的边关系、参数换元后的呈示及自由基（不要忘记原图边 $23$）。

</div>

<div data-mb-exercise="ch60-ex03">

说明为什么第60.1节必须假定每块为团。以两个互不相邻的原顶点放在同一块为例，说明新图的维数和换元关系如何与本章定理不同。

</div>

<div data-mb-exercise="ch60-ex04">

若原图 $H$ 有五个顶点，一个团分割有三个团，另一个团分割有四个团，比较所得两环的维数、深度和投射维数。证明其总分次 Betti 数一致并不意味着 Hilbert 级数一致。

</div>

<div data-mb-exercise="ch60-ex05">

原图由两条不相交的边构成，比较以两条边作团分割和逐点分割所得环的正则度与末端 Betti 数，求其中任一环的 Cohen–Macaulay type，判断是否 level。

</div>
