# 第八十二章　图停车函数是拉普拉斯整格的唯一约化代表

上一章把图停车函数与生成树配对，由此得到了停车函数的总数。这里从另一个方向理解这一计数：所有整数标签向量可以按图拉普拉斯矩阵生成的整格分成若干类，每一类恰含一个停车函数。这样，停车函数不仅是一个有限集合，还是一个有限阿贝尔群的具体坐标表示。需要解决的两个问题是：怎样将任意整数向量化为满足全部割不等式的非负向量？为什么不能有两个不同的停车函数相差一个拉普拉斯整格向量？

## 82.1 删根拉普拉斯矩阵与有限商群

设 $G=(V,E)$ 为有限连通无向无自环多重图，固定根 $r$，令 $W=V\setminus\{r\}$，以下假设 $n=|W|\ge1$。对于 $v,u\in V$，$v\ne u$，记 $a_{vu}$ 为两者间的边数，$d_v=\sum_{u\ne v}a_{vu}$。删根拉普拉斯矩阵 $L\in M_n(\mathbb Z)$ 定义为
$$
 L_{vv}=d_v,\qquad L_{vu}=-a_{vu}\quad(v\ne u).
$$
任意 $x\in\mathbb R^W$ 均可延拓为 $\widetilde x\in\mathbb R^V$，令 $\widetilde x(r)=0$。逐边展开得到
$$
 x^\mathsf T Lx=\sum_{\{v,u\}\in E}
                  (\widetilde x(v)-\widetilde x(u))^2,
 \tag{82.1}
$$
平行边分别求和。若右边为零，则每条边两端值相同；图的连通性和根处的零值迫使 $x=0$。因此 $L$ 对称正定，在实数和有理数上均可逆。

**定义。** 图的以 $r$ 为根的临界群（critical group）是有限阿贝尔群
$$
 K_r(G)=\mathbb Z^W/L\mathbb Z^W.
 \tag{82.2}
$$
加法是整数向量加法取商。此处暂不讨论不同根的同构如何建立，只固定给定根。因为 $L\operatorname{adj}(L)=(\det L)I$，故 $(\det L)\mathbb Z^W\subseteq L\mathbb Z^W$，商群有限。

对于整数向量 $f,g$，写 $f\equiv g$ 当且仅当存在 $z\in\mathbb Z^W$ 满足 $f-g=Lz$。上一章定义的图停车函数，即非负整数向量 $f$ 满足
$$
 \forall\varnothing\ne S\subseteq W, \exists v\in S:\quad f(v)<\operatorname{out}_S(v),
 \qquad
 \operatorname{out}_S(v)=\sum_{u\notin S}a_{vu}.
 \tag{82.3}
$$
下面将证明每个同余类中有且只有一个这样向量。

## 82.2 降势函数与约化算法

为了控制整格约化步骤，需要找到一个所有分量都正的权向量。令 $w=L^{-1}\mathbf1$，其中 $\mathbf1\in\mathbb R^W$ 的全部分量为一。用根处零值延拓，若某个 $w_v\le0$，选一个非根最小分量所在的顶点 $v$；此时对所有邻接顶点 $u$（包括根），$\widetilde w(v)-\widetilde w(u)\le0$，所以
$$
 1=(Lw)_v=\sum_u a_{vu}(\widetilde w(v)-\widetilde w(u))\le0,
$$
矛盾。因此 $w_v>0$ 对每个 $v\in W$ 都成立。又因 $L$ 为整数矩阵，$w$ 为有理向量；取正整数 $q$ 清除所有分母，则 $z_0=qw\in\mathbb Z^W$ 且
$$
 Lz_0=q\mathbf1.
 \tag{82.4}
$$
这给出一个每个分量都严格为正的整格向量。

给任意 $b\in\mathbb Z^W$，首先选择足够大的非负整数 $k$，使 $f=b+kq\mathbf1$ 非负。若 $f$ 不满足 (82.3)，必有非空 $S\subseteq W$ 使得 $f(v)\ge\operatorname{out}_S(v)$ 对所有 $v\in S$ 都成立。记 $\mathbf1_S\in\mathbb Z^W$ 为 $S$ 的示性向量，执行约化
$$
 f\longmapsto f-L\mathbf1_S.
 \tag{82.5}
$$
因为
$$
 (L\mathbf1_S)_v=
 \begin{cases}
 \operatorname{out}_S(v),&v\in S,\\
 -\sum_{u\in S}a_{vu},&v\in W\setminus S,
 \end{cases}
$$
所以减法在集合内仍保持非负，集合外只会增大分量。每步保持向量的同余类。问题在于是否可能无限迭代。

定义非负向量上的势函数
$$
 \Phi(f)=w^\mathsf T f\ge0.
$$
由对称性与 $Lw=\mathbf1$，
$$
 \Phi(f)-\Phi(f-L\mathbf1_S)
 =w^\mathsf TL\mathbf1_S
 =\mathbf1^\mathsf T\mathbf1_S
 =|S|\ge1.
 \tag{82.6}
$$
所以至多经过 $\lfloor\Phi(f_0)\rfloor$ 步，算法必须停止，其中 $f_0=b+kq\mathbf1$ 是进入约化时的非负向量。若尚有集合违反割条件，(82.5) 就仍可执行，故最终向量必为停车函数。这里允许每一步任意选择一个违反割条件的非空集合，无需固定优先顺序。

## 82.3 唯一性由整数最大值决定

**定理。** 对上述有限连通带根图，每个同余类 $b+L\mathbb Z^W$ 含唯一图停车函数。因此映射
$$
 \{f:\ f\text{ 满足 }(82.3)\}\longrightarrow K_r(G),
 \qquad f\longmapsto[f]
 \tag{82.7}
$$
为双射，且 (82.5) 的结果与初始非负平移和约化集合选择无关。

**证明。** 存在性见 82.2。设两个停车函数 $f,g$ 满足 $f-g=Lz$，其中 $z\in\mathbb Z^W$。将 $z$ 延拓到根，取 $\widetilde z(r)=0$。若 $z$ 有严格正的最大值 $M$，令 $S=\{v\in W:z_v=M\}$，非空。对于每个 $v\in S$，内部边的差值为零，跨割边的差值至少为一（这里使用 $z$ 的整数性）。于是
$$
 f(v)-g(v)=(Lz)_v
 =\sum_{u\notin S}a_{vu}(M-\widetilde z(u))
 \ge\operatorname{out}_S(v).
$$
因 $g(v)\ge0$，故所有 $v\in S$ 都满足 $f(v)\ge\operatorname{out}_S(v)$，违背 $f$ 的停车条件。因此 $z$ 不可能有正分量。

如果 $z$ 有负分量，则 $-z$ 有正分量，交换 $f,g$ 后使用完全相同的最大值论证，即得到与 $g$ 的停车条件矛盾。故 $z=0$，从而 $f=g$。同余类中存在且唯一的停车函数立即保证所有按前述步骤得到的终止向量相同。证毕。

将任意向量的唯一停车函数代表记作 $\rho(b)$。由于 (82.7) 是双射，
$$
 f\oplus g=\rho(f+g)
$$
在停车函数集合中给出有限阿贝尔群结构；零函数是单位元，因为图连通保证任意非空 $S\subseteq W$ 至少有一条跨割边，所以零函数满足 (82.3)。结合上章的燃烧双射与矩阵树公式，
$$
 |K_r(G)|=\#\{\text{生成树}\}=\det L.
 \tag{82.8}
$$
生成树的边优先次序会改变树与停车函数的配对，但不影响这里的唯一代表或群运算。

## 82.4 圈图中可以直接读取同余类

设 $G=C_N$，$N\ge3$，从根依次给其他顶点编号 $1,\ldots,N-1$。删根矩阵的对角元均为二，相邻非根顶点的非对角元为负一。定义
$$
 \psi:\mathbb Z^{N-1}\longrightarrow\mathbb Z/N\mathbb Z,
 \qquad \psi(b)=\sum_{i=1}^{N-1}i b_i\pmod N.
$$
对列 $Le_j$，若 $1<j<N-1$，其加权和为 $2j-(j-1)-(j+1)=0$；第一列为 $2-2=0$，末列为 $2(N-1)-(N-2)=N$。因此 $\psi$ 在 $L\mathbb Z^{N-1}$ 上恒为零，诱导同余类映射 $\bar\psi$。因 $\psi(e_1)=1$，该映射满射。上章已经证明圈图的停车函数正好是 $0,e_1,\ldots,e_{N-1}$；由唯一代表定理，有限源群和目标群均有 $N$ 个元素，满射必为同构。所以
$$
 K_r(C_N)\cong\mathbb Z/N\mathbb Z,
 \qquad
 \rho(b)=
 \begin{cases}
 0,&\psi(b)=0,\\
 e_j,&\psi(b)=j\in\{1,\ldots,N-1\}.
 \end{cases}
$$
例如在五顶点圈上，$b=(2,-1,4,0)$ 的加权和为 $2-2+12=12$，模五为二。它的约化代表必为 $e_2$，无需逐次寻找违反割不等式的集合。

## 82.5 完全图的临界群

对 $K_{n+1}$，删根矩阵 $L=(n+1)I-J$，其中 $J$ 为全一矩阵。令 $m=n+1$，则 $L\mathbf1=\mathbf1$ 且 $Le_i=me_i-\mathbf1$。所以
$$
 L\mathbb Z^n=m\mathbb Z^n+\mathbb Z\mathbf1:
$$
包含关系从每个生成元 $Le_i$ 的表达式得到；反向包含关系从 $\mathbf1=L\mathbf1$、$me_i=Le_i+\mathbf1$ 得到。由此
$$
 K_r(K_{n+1})\cong(\mathbb Z/m\mathbb Z)^n/
             \langle(1,\ldots,1)\rangle.
$$
映射 $(x_1,\ldots,x_n)\mapsto(x_1-x_n,\ldots,x_{n-1}-x_n)$ 满射到 $(\mathbb Z/m\mathbb Z)^{n-1}$，其核恰为所有分量相等的向量。因此
$$
 K_r(K_{n+1})\cong(\mathbb Z/(n+1)\mathbb Z)^{n-1}.
$$
当 $n=1$ 时目标为零个因子的直积即平凡群，符合单边树的计数。该结构说明普通停车函数的数目虽然为 $(n+1)^{n-1}$，一般却不能将其群结构简单看作同阶循环群。

## 习题

<div data-mb-exercise="ch82-ex01">

三角形带根图的删根矩阵为 $\begin{pmatrix}2&-1\\-1&2\end{pmatrix}$。从非负向量 $(2,0)$ 出发，写出一条 (82.5) 的实际约化序列，并计算每一步的势函数。

</div>

<div data-mb-exercise="ch82-ex02">

证明图停车函数唯一性证明中的整数假设不可直接去掉：在三角形带根图上，给出两个不同的非负实向量满足全部严格割不等式，但其差属于 $L\mathbb R^2$。

</div>

<div data-mb-exercise="ch82-ex03">

在六顶点圈 $C_6$ 上，依顺序编号非根顶点 $1$ 至 $5$。求向量 $(3,-2,0,1,4)$ 的停车函数代表，并计算 $e_4\oplus e_5$。

</div>

<div data-mb-exercise="ch82-ex04">

设图仅有根和一个非根顶点，两者之间有 $k\ge1$ 条平行边。求临界群与所有停车函数，并将约化操作写成一维取余。

</div>

<div data-mb-exercise="ch82-ex05">

在 $K_4$ 上根外三点按 $1,2,3$ 编号。证明 $f,g$ 的同余类相同恰当且仅当 $(f_1-f_3,f_2-f_3)$ 与 $(g_1-g_3,g_2-g_3)$ 在模四下相同。求停车函数 $(0,0,2)$ 的群逆元的停车函数代表。

</div>
