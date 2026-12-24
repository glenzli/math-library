# 第四十五章　Cox 分次坐标与零次局部环：怎样从射线变量恢复整个环面扇

上一章将正规环面概形的除子类群表示为一张整数射线矩阵的余核。于是可以为每一条射线引入一个独立多项式变量，并赋予该变量相应射线除子的类作为次数。与普通射影空间只用一种整数次数相比，这里允许更一般的自由或含挠分次群。本章将证明，每一张环面仿射图恰能从这些变量的适当局部化中抽取零次部分得到，公共面上的粘合也与原扇相同。在光滑满维锥上，类群的自由基甚至直接由锥外的变量次数给出，局部化环随之成为仿射图乘以一个代数环面。这建立了 Cox 齐次坐标的直接局部解释，而无需先引用一般几何商定理。

## 45.1 射线变量及类群分次

沿用[环面除子类群精确序列](44_toric_divisor_class_groups_and_q_factoriality.md)，设 $N,M,\Sigma,X_\Sigma$ 满足其中条件，令 $r=|\Sigma(1)|$。定义多项式环
$$
 S=k[x_\rho:\rho\in\Sigma(1)],\qquad
 \deg(x_\rho)=[D_\rho]\in\operatorname{Cl}(X_\Sigma).
$$
这是由可能含有限挠部分的交换群 $\operatorname{Cl}(X_\Sigma)$ 给出的分次：对整数指数向量 $a=(a_\rho)$ 的单项式，定义次数为 $\sum_\rho a_\rho[D_\rho]$。在原多项式环中要求所有 $a_\rho\ge0$，局部化后允许相应变量取负指数。按上一章的精确序列，
$$
 \deg(x^a)=0\quad\Longleftrightarrow\quad
 a=\nu(m)=(\langle m,v_\rho\rangle)_\rho\ \text{对某 }m\in M,
$$
且此 $m$ 唯一。这里零次的意思是分次群中的单位元，可以有不同的指数向量；若分次群含挠部分，某些正次数变量的某个幂也可能是零次，不能简单按通常的非负整数次数来理解。

对任意锥 $\sigma\in\Sigma$，记
$$
 x^{\widehat\sigma}=\prod_{\rho\not\subseteq\sigma}x_\rho
$$
为所有不属于 $\sigma$ 的射线变量之积（空积为一）。局部化
$$
 S_\sigma=S[(x^{\widehat\sigma})^{-1}]
$$
恰允许锥外的全部变量分别取负指数，因为一旦它们的乘积可逆，每个因子的逆可由其余因子与乘积的逆得到；锥内变量仍须非负指数。

## 45.2 零次环与环面仿射图

**定理。** 局部化环 $S_\sigma$ 的零次部分与原环面仿射图的单项式半群环自然同构：
$$
 \boxed{\displaystyle
 k[\sigma^\vee\cap M]\xrightarrow{\ \sim\ }(S_\sigma)_0,\qquad
 \chi^m\longmapsto\prod_\rho x_\rho^{\langle m,v_\rho\rangle}.}
$$

**证明。** 一个 $S_\sigma$ 中的单项式 $x^a$ 恰满足 $a_\rho\ge0$ 对所有 $\rho\subseteq\sigma$ 成立，其它指数可为任意整数。若它零次，则由类群序列存在唯一 $m\in M$ 使 $a_\rho=\langle m,v_\rho\rangle$。对应的非负条件正好是 $m$ 对 $\sigma$ 的全部射线非负，因此 $m\in\sigma^\vee$。反之任意此类格点给出合法零次单项式。由 $\nu$ 单射，不同 $m$ 给不同单项式；Laurent 单项式线性无关，这给两个向量空间的基之间的双射，而指数相加对应乘法。所以是所求环同构。

这一同构还与公共面的局部化相容。若 $\tau$ 是 $\sigma$ 的面，则 $\rho\not\subseteq\tau$ 包含所有 $\rho\not\subseteq\sigma$，所以 $S_\tau$ 可由 $S_\sigma$ 继续局部化得到。零次部分上，这恰对应[第四十章的面开嵌入](40_toric_ray_valuations_and_cartier_support_functions.md)：取 $m_0\in M$ 使其在 $\tau$ 上为零、在 $\sigma$ 的其他射线上严格为正，原坐标环的局部化是倒转 $\chi^{m_0}$。在 Cox 局部化环中，$\chi^{m_0}$ 对应的单项式在 $\sigma\setminus\tau$ 的变量上有严格正指数，其在 $\tau$ 的变量上指数零，其他可能负的指数只涉及原本已倒转的变量。所以倒转该单项式等价于继续倒转这些 $\sigma\setminus\tau$ 的变量。同构既保持这一局部化，也保持其与更小面的复合限制。

令 $\mathfrak B_\Sigma$ 为这些 $x^{\widehat\sigma}$（只需取极大锥）生成的理想，定义开子概形
$$
 U_\Sigma=\operatorname{Spec}S\setminus V(\mathfrak B_\Sigma)
          =\bigcup_{\sigma\text{ 极大}}D(x^{\widehat\sigma}).
$$
这是 Cox 的可用坐标开集；不能一般直接用整个仿射空间的全部点。每张 $D(x^{\widehat\sigma})=\operatorname{Spec} S_\sigma$ 通过零次包含 $(S_\sigma)_0\hookrightarrow S_\sigma$ 映到 $U_\sigma=\operatorname{Spec} k[\sigma^\vee\cap M]$。两个 Cox 开图的交为 $D(x^{\widehat{\sigma\cap\sigma'}})$，因为一个射线同时属于两锥恰属于其交面，倒转两组锥外变量的并即可。由上一段相容性，这些态射在公共面上完全吻合，故粘成
$$
 U_\Sigma\longrightarrow X_\Sigma .
$$
这给出 Cox 坐标的局部环重建，不依赖于先建立全局商的理论。

## 45.3 光滑极大锥上的局部乘积结构

若扇面光滑，极大锥 $\sigma$ 的原始射线 $v_{\rho_1},\ldots,v_{\rho_n}$ 构成 $N$ 的整数基。令 $m_i$ 为其对偶基，则 $\nu(m_i)$ 在这 $n$ 个射线位置上的坐标就是第 $i$ 个标准单位向量。故射线矩阵的投影
$$
 M\xrightarrow{\nu}\mathbb Z^{\Sigma(1)}
       \longrightarrow\mathbb Z^{\sigma(1)}
$$
为整数同构。也因此类群自由，并有具体基：所有**锥外射线**的除子类构成 $\operatorname{Cl}(X_\Sigma)$ 的一组自由基。证明是任取整数指数向量，唯一用某个 $\nu(m)$ 消去锥内坐标，得到代表同一类的锥外指数向量；若两个锥外向量属于同类，则它们之差为 $\nu(m)$ 且锥内坐标零，故 $m=0$，代表唯一。

置
$$
 y_i=x_{\rho_i}\prod_{\rho\not\subseteq\sigma}
                       x_\rho^{\langle m_i,v_\rho\rangle}.
$$
它们是零次单项式，恰对应 $\chi^{m_i}$。由于锥光滑，$\sigma^\vee\cap M$ 由 $m_1,\ldots,m_n$ 非负整数生成。因此局部零次环为 $k[y_1,\ldots,y_n]$。更完整地，
$$
 S_\sigma\simeq k[y_1,\ldots,y_n]\otimes_k
             k[t_\rho^{\pm1}:\rho\not\subseteq\sigma],
$$
其中 $t_\rho=x_\rho$。证明可以直接给双向换元：从右到左按 $y_i,t_\rho$ 的定义，从左到右则以 $y_i$ 除以对应 $t$ 单项式表示 $x_{\rho_i}$，其余变量保持不变。因锥外变量已可逆，这两个同态互逆。分次上 $y_i$ 为零次，而各 $t_\rho$ 的次数构成类群基。

由此可见，光滑扇面时 $U_\Sigma\to X_\Sigma$ 在这些仿射图上局部为
$$
 \mathbb A^n\times(\mathbb G_m)^{r-n}
    \longrightarrow\mathbb A^n.
$$
还要核对这确实是全局态射在 $U_\sigma$ 上的原像开图：若另一张图的点映入 $U_\sigma$，其像在两张环面图的公共面开子概形上；根据前节的 $\chi^{m_0}$ 局部化说明，这要求且只要求对应公共面以外的 Cox 变量非零。于是原像正是 $D(x^{\widehat\sigma})$。作为一个局部代数环面商，这里的环面作用固定 $y_i$，独立缩放 $t_\rho$，并在每个纤维上自由且传递。全局作用由类群分次定义：一个 $k$ 点字符 $\lambda:\operatorname{Cl}(X)\to k^\times$ 将同次单项式乘以该次数的 $\lambda$ 值。局部分次基说明这与上述独立缩放一致。我们只在光滑情形作这个自由环面纤维结论；对于含挠类群或非光滑锥，零次环公式仍正确，但不自动意味着同样的自由环面作用。

## 45.4 射影空间与非光滑仿射锥

对于 $\mathbb P^2$，类群为 $\mathbb Z$，三个射线变量 $x_1,x_2,x_3$ 的次数均为一。每个极大锥只缺一条射线，故 $\mathfrak B_\Sigma=(x_1,x_2,x_3)$，可用开集是去掉原点的三维仿射空间。在 $x_3\ne0$ 上取零次部分得到
$$
 (k[x_1,x_2,x_3,x_3^{-1}])_0
   =k[x_1/x_3,x_2/x_3].
$$
其余两图类似，公共图粘合为熟悉的射影平面仿射坐标。在这里普通齐次坐标恰是类群分次的特例。

对于非光滑仿射锥 $\sigma=\langle(1,0),(1,d)\rangle$，上一章算得 $\operatorname{Cl}(U_\sigma)=\mathbb Z/d\mathbb Z$，两射线变量可赋次数 $-1,1\bmod d$。因仅有一个极大锥，锥外变量为空，故 $S_\sigma=S=k[x,y]$。零次单项式 $x^a y^b$ 恰满足 $a,b\ge0$ 且 $a\equiv b\pmod d$，可以写 $a=dp+r,b=dq+r$（$0\le r<d$），从而由 $x^d,y^d,xy$ 生成。令 $A=x^d,B=y^d,C=xy$，它们满足 $AB=C^d$，且没有其他关系：同样用该关系可将任何单项式约化成 $A^pB^qC^r$ 的形式，其中 $0\le r<d$；映回多项式环得互不相同的指数对 $(dp+r,dq+r)$。线性无关性便证明环同构
$$
 k[\sigma^\vee\cap M]\simeq S_0\simeq k[A,B,C]/(AB-C^d).
$$
这一计算作为分次零次部分在任何底域特征下成立；无需额外假定所有 $d$ 阶单位根都在底域中。

## 习题

<div data-mb-exercise="ch45-ex01">

对 $\mathbb P^1$ 的两射线扇，计算 Cox 类群分次、可用坐标开集与两个零次局部环，并写出它们公共重叠图上的坐标关系。

</div>

<div data-mb-exercise="ch45-ex02">

对 $\mathbb P^1\times\mathbb P^1$，采用上一章射线顺序，写出四个 Cox 变量的双次数。计算只倒转第三、第四变量后（对应第一象限锥）的零次局部环。

</div>

<div data-mb-exercise="ch45-ex03">

在仿射锥 $(1,0),(1,3)$ 的 Cox 分次下，列出所有通常总次数不超过三的非恒定零次单项式，并说明为何它们生成整个零次环。

</div>

<div data-mb-exercise="ch45-ex04">

对上一章的吹起 $\mathbb P^2$ 扇，取射线 $(1,0),(1,1),(0,1),(-1,-1)$ 的顺序。给变量 $x_1,\ldots,x_4$ 赋 $(H,E)$ 坐标次数，计算锥 $\langle(1,0),(1,1)\rangle$ 上倒转 $x_3,x_4$ 后的两个零次仿射坐标。

</div>

<div data-mb-exercise="ch45-ex05">

设光滑极大锥有射线基 $v_{\rho_i}$，解释为何锥外射线的除子类在类群中线性无关，并构造任意分次为零的局部单项式的唯一表达作为 $y_1,\ldots,y_n$ 的非负指数单项式。

</div>
