# 第二百九十二章 Raviart–Thomas RT0 通量基、Piola 映射与散度交换

一维混合有限元借助连续分片线性通量保证了节点流量一致和单元守恒。到了二维，通量是向量场，跨单元需要保持的是法向分量，而不必强制两个向量分量全部连续。本章介绍三角形上最低阶 Raviart–Thomas（RT0）通量空间，建立面通量自由度、仿射 Piola 映射、散度交换关系和混合离散的秩条件。

## 292.1 二维混合弱形式与 H(div) 结构

在有界连通多边形区域 $\Omega$ 上考虑 $-\nabla\cdot(\kappa\nabla u)=f$、齐次 Dirichlet，$\kappa$ 为有界严格正标量系数，$f\in L^2$。定义向量通量 $\boldsymbol q=-\kappa\nabla u$，则 $\nabla\cdot\boldsymbol q=f$。适当空间是

$$
H(\operatorname{div},\Omega)=
\{\boldsymbol r\in L^2(\Omega)^2:\nabla\cdot\boldsymbol r\in L^2(\Omega)\}
$$

（散度取分布意义）。混合弱形式为

$$
(\kappa^{-1}\boldsymbol q,\boldsymbol r)
-(u,\nabla\cdot\boldsymbol r)=0,\qquad
(\nabla\cdot\boldsymbol q,v)=(f,v).
$$

测试空间分别为 $H(\operatorname{div})$ 与 $L^2$。第一式由零 Dirichlet 条件及弱分部积分得到。在分片光滑向量场的情形，如果相邻三角形公共边上的法向通量迹在相同选定法向下完全一致，分片散度的积分中界面项抵消，因此其分布散度就是分片普通散度；向量的切向分量依然可以有跳跃。这是构造 $H(\operatorname{div})$ 符合有限元的基本条件。

## 292.2 单三角形 RT0 与边通量基

设非退化三角形 $K$ 顶点为 $\boldsymbol v_0,\boldsymbol v_1,\boldsymbol v_2$、面积 $A_K>0$。局部 RT0 空间为

$$
RT_0(K)=\{\boldsymbol a+c\boldsymbol x:\boldsymbol a\in\mathbb R^2,\ c\in\mathbb R\}.
$$

其维数为3，且在任何一条直边 $e$ 上 $\boldsymbol r\cdot\boldsymbol n_e$ 为常数，因为 $\boldsymbol x\cdot\boldsymbol n_e$ 在整条边固定。定义与顶点 $\boldsymbol v_i$ 对边 $e_i$ 对应的基函数

$$
\boldsymbol\phi_i(\boldsymbol x)=\frac{\boldsymbol x-\boldsymbol v_i}{2A_K}.
$$

在 $e_i$ 上，由面积公式知 $(\boldsymbol x-\boldsymbol v_i)\cdot\boldsymbol n_i=2A_K/|e_i|$，其中 $\boldsymbol n_i$ 是外单位法向。于是 $\int_{e_i}\boldsymbol\phi_i\cdot\boldsymbol n_i\,\mathrm ds=1$。在经过顶点 $\boldsymbol v_i$ 的其他两边，差向量沿边切向，故法向积分为0。因此

$$
\int_{e_j}\boldsymbol\phi_i\cdot\boldsymbol n_j\,\mathrm ds=\delta_{ij},\qquad
\nabla\cdot\boldsymbol\phi_i=1/A_K .
$$

三个边通量自由度线性无关并与空间维数一致，所以局部通量由三个边通量积分唯一决定。这里边通量积分的符号依赖外法向方向，组装相邻单元时不能遗漏方向变换。

## 292.3 仿射 Piola 映射保持法向通量

设参考三角形 $\widehat K$ 通过仿射映射 $\boldsymbol x=\boldsymbol b+J\widehat{\boldsymbol x}$ 到物理三角形，$J$ 可逆且假定 $\det J>0$。定义通量的逆变 Piola 映射

$$
\boldsymbol r(\boldsymbol x)=\frac1{\det J}J\widehat{\boldsymbol r}(\widehat{\boldsymbol x}).
$$

如果参考向量场是 $\widehat{\boldsymbol a}+\widehat c\,\widehat{\boldsymbol x}$，物理场为 $(J\widehat{\boldsymbol a}-\widehat c\,\boldsymbol b)/\det J+(\widehat c/\det J)\boldsymbol x$，仍属于局部 RT0 空间。

由链式求导和迹的循环性，

$$
\nabla_{\boldsymbol x}\cdot\boldsymbol r
=\frac1{\det J}\widehat\nabla\cdot\widehat{\boldsymbol r}.
$$

同时边法向线元的变换为
$\boldsymbol n\,\mathrm ds=(\det J)J^{-\mathsf T}\widehat{\boldsymbol n}\,\mathrm d\widehat s$（可由二维旋转切向量和外法向关系证明）。所以

$$
\boldsymbol r\cdot\boldsymbol n\,\mathrm ds
=\widehat{\boldsymbol r}\cdot\widehat{\boldsymbol n}\,\mathrm d\widehat s .
$$

即通量积分在参考边与物理边之间保持不变。这是采用 Piola 映射而不是简单把参考向量场逐分量平移复制的原因：它同时保持局部散度结构和正确的边通量自由度。若参考映射改变方向，需要改用一致的定向约定，不能不区分正负行列式直接复用上式的外法向证明。

## 292.4 交换散度和局部守恒

对具有足够正则性的向量场 $\boldsymbol q$（例如每个三角形上光滑且全局法向迹匹配），定义 $\Pi_{RT}\boldsymbol q$ 为各单元上与真实边法向通量积分相同的 RT0 插值。由局部基的自由度唯一性，插值良定义；共享边通量按照统一法向记录，两边外法向相反，故组装得到全局 $H(\operatorname{div})$ 符合场。

因为局部 RT0 散度为常数，由散度定理，

$$
\begin{aligned}
A_K\,\nabla\cdot(\Pi_{RT}\boldsymbol q)|_K
&=\int_{\partial K}(\Pi_{RT}\boldsymbol q)\cdot\boldsymbol n\,\mathrm ds\\
&=\int_{\partial K}\boldsymbol q\cdot\boldsymbol n\,\mathrm ds
=\int_K\nabla\cdot\boldsymbol q\,\mathrm dx .
\end{aligned}
$$

所以 $\nabla\cdot(\Pi_{RT}\boldsymbol q)=P_0(\nabla\cdot\boldsymbol q)$，其中 $P_0$ 是按三角形取平均的 $L^2$ 投影。对任意 $H(\operatorname{div})$ 场的边自由度定义还需使用适当的弱法向迹理论；这里明确使用足以使边积分可定义的正则性条件。

混合离散取全局法向连续的 RT0 通量空间和分片常数势空间。第二条混合方程以每个单元的特征函数测试即得

$$
\int_{\partial K}\boldsymbol q_h\cdot\boldsymbol n=\int_K f.
$$

每个三角形的入出通量得到严格平衡，相邻三角形公共边的通量互相抵消。这个局部守恒性质不是仅仅从全局线性方程的小残量推断，而是由散度空间和自由度结构直接编码。

## 292.5 散度满射的图论证明与局部计算

设三角形剖分的单元邻接图通过公共边连通，并且至少有外边界；在 Dirichlet 混合问题中，边界通量自由度未被固定。给每条内部边指定一个统一法向方向，记其通量为一个实未知量。在单元的平衡方程中，每条内部边贡献相反的符号，而边界边对应把流量释放到区域之外。

将区域外部增加为一个虚拟节点，选取连接所有单元和虚拟节点的生成树。对于任意所需的单元积分散度 $b_K$，可先令树外边通量为零，再从树叶往虚拟根节点递推设置每条树边流量，使叶单元及随后剥去的单元满足其指定净流出。虚拟节点不需要满足预定流量，因此任意 $b_K$ 都可实现。由 RT0 局部自由度唯一性，这证明了离散散度矩阵 $B$ 对分片常数势空间满行秩。当外部所有边通量均被预先固定时，必须另行满足总流量相容性，不能沿用这个无约束满射论证。

通量加权质量矩阵 $M$ 严格正定，故混合 Schur 补 $BM^{-1}B^\mathsf T$ 严格正定。这一图论秩证明只给每个有限网格的可解性，没有提供网格无关的 inf-sup 常数；后者需要几何形状与有界散度右逆的更强论证。

例如参考三角形顶点 $(0,0),(1,0),(0,1)$，面积为 $1/2$，$\kappa=1$。对应三个外边通量基是 $(x,y),(x-1,y),(x,y-1)$，它们的质量矩阵与散度矩阵分别为

$$
M=\begin{pmatrix}1/6&0&0\\0&1/3&-1/6\\0&-1/6&1/3\end{pmatrix},
\qquad B=\begin{pmatrix}1&1&1\end{pmatrix}.
$$

这些质量积分可以用 $\int_K x=\int_K y=1/6$、$\int_K x^2=\int_K y^2=1/12$ 逐项计算。若 $f=1$，混合载荷为 $1/2$。因为 $M^{-1}B^\mathsf T=(6,6,6)^\mathsf T$，Schur 矩阵为18，离散势 $u_h=1/36$，三个外边通量均为 $1/6$，正好使总外流量为 $1/2$。这说明局部守恒不需要真实势恰属于分片常数空间。

## 习题

<div data-mb-exercise="ch292-ex01">

参考三角形 $K=\operatorname{conv}\{(0,0),(1,0),(0,1)\}$。对基函数 $\boldsymbol\phi_0=(x,y)$，直接计算其在三条外边上的法向通量积分，并核对其散度常数。

</div>

<div data-mb-exercise="ch292-ex02">

取仿射矩阵 $J=\operatorname{diag}(2,3)$、平移为0，参考通量 $\widehat{\boldsymbol r}=(\widehat x,\widehat y)$。计算物理域上的 Piola 通量和散度，并核对物理三角形的总散度积分等于参考三角形的总散度积分。

</div>

<div data-mb-exercise="ch292-ex03">

若一块三角形面积为2，三个外边通量分配为 $1,2,-1$，求其 RT0 通量的常数散度。如果真实载荷在该单元的积分为1，这一通量是否满足局部守恒？

</div>

<div data-mb-exercise="ch292-ex04">

在第292.5节参考三角形例子中，若常数载荷改为 $f=3$，使用所给 $M$ 与 $B$ 计算离散势和三个外边通量，并核对单元总外流量。

</div>

<div data-mb-exercise="ch292-ex05">

假设网格有两个相邻三角形，只允许公共边通量成为未知量，所有外边界通量均固定为0。写出关于这个公共边通量未知量的两个积分散度方程，说明为何无法实现任意两个载荷积分。这和本章 Dirichlet 自由外边通量假设有何不同？

</div>

[本章习题解答](SOLUTIONS.md#第二百九十二章)
