# 第四十四章　环面除子类群的整格表示：光滑、单纯与有限扭结从哪里来

前面的环面几何章节已把每条射线解释成一个不变素除子，并用整数线性方程判断一个不变 Weil 除子是否为 Cartier 除子。现在要从局部方程进入全局分类：所有 Weil 除子的线性等价类是否都可以用那些射线代表，射线之间又有哪些独立的主除子关系？由于稠密环面本身的坐标环为 Laurent 多项式唯一分解整环，限制到环面后可以先消去全部非边界除子；剩余关系则只能来自环面上的单位，即标量乘字符。因此整个除子类群实际上是一个有限整数矩阵的余核。这一表示还使 Cartier 类、Picard 群和有理因子性之间的区别变得非常具体。

## 44.1 类群精确序列

沿用[环面射线与赋值](40_toric_ray_valuations_and_cartier_support_functions.md)，设 $N$ 为秩 $n$ 的格，$M=\operatorname{Hom}(N,\mathbb Z)$，$\Sigma$ 为有限有理强凸扇面，假定其极大锥满维（例如正维完备扇满足）。令 $X=X_\Sigma$ 为对应正规积分环面概形，$T=\operatorname{Spec}k[M]$ 为稠密环面。射线集合记为 $\Sigma(1)$，其元素 $\rho$ 的原始格生成元为 $v_\rho$，对应素除子为 $D_\rho$。

记 $\operatorname{Cl}(X)$ 为 Weil 除子群模主除子子群的商，即除子类群。定义整数映射
$$
 \nu:M\longrightarrow \mathbb Z^{\Sigma(1)},\qquad
 m\longmapsto\big(\langle m,v_\rho\rangle\big)_\rho .
$$
因为至少一个满维锥的射线张成 $N_\mathbb R$，所有射线的共同正交格为零，所以 $\nu$ 单射。

**定理。** 存在精确序列
$$
 \boxed{0\longrightarrow M\xrightarrow{\nu}
 \mathbb Z^{\Sigma(1)}\xrightarrow{\,a\mapsto[\sum_\rho a_\rho D_\rho]\,}
 \operatorname{Cl}(X)\longrightarrow0.}
$$

**证明。** 对任意 Weil 除子 $D$，限制到稠密开子概形 $T$，得到 $T$ 上的 Weil 除子 $D|_T$。由于
$k[M]\simeq k[t_1^{\pm1},\ldots,t_n^{\pm1}]$ 是多项式唯一分解整环的局部化，仍为唯一分解整环，所以其每个 Weil 除子都是主除子。具体而言，将有限个不可约因子按照所需整数指数相乘，就得到一个非零有理函数 $f$ 使 $\operatorname{div}_T(f)=D|_T$。函数域在稠密开子概形上不变，故可将 $f$ 视为 $X$ 上有理函数。于是 $D-\operatorname{div}_X(f)$ 的支撑不交 $T$，只含余维一边界分量，而这些分量正好是射线除子 $D_\rho$。因此每个 Weil 类都有射线代表，给出末端满射。

反之，若一个射线除子 $\sum a_\rho D_\rho$ 为 $\operatorname{div}_X(f)$，将其限制到 $T$ 得 $\operatorname{div}_T(f)=0$。在 Laurent 唯一分解整环的分式域中，按不可约因子分解分子分母，所有赋值零迫使分子分母的不可约因子抵消殆尽，所以 $f|_T$ 是 Laurent 环的单位。这个环的单位恰为 $c\chi^m$（$c\in k^\times,m\in M$）：从普通多项式环局部化掉各变量后，只有标量与各变量的任意整数幂成为单位。由前述射线赋值公式，
$$
 \operatorname{div}_X(c\chi^m)
   =\sum_\rho\langle m,v_\rho\rangle D_\rho.
$$
所以所有主除子关系恰为 $\nu(M)$ 中的向量。结合 $\nu$ 单射即得精确序列。

若射线数为 $r$，在 $M$ 的整数基下，$\nu$ 由 $r\times n$ 整数矩阵给出，行向量就是各射线的坐标。其 Smith 标准形具有 $n$ 个非零正对角元 $d_1\mid\cdots\mid d_n$，因此
$$
 \operatorname{Cl}(X)\simeq
   \mathbb Z^{r-n}\oplus\bigoplus_{i=1}^n\mathbb Z/d_i\mathbb Z .
$$
对于环面扇，这将自由秩和所有有限挠部分化成明确的整数矩阵算法。

## 44.2 Cartier 类、Picard 群与有理因子性

积分正规概形上的 Cartier 除子类群与 Picard 群 $\operatorname{Pic}(X)$ 同构：给定可逆层，可在泛点取一个非零有理截面，在各局部平凡化上得到 Cartier 数据；改变有理截面只差主除子。在正规积分概形上 Cartier 除子可由其对应的 Weil 除子确定，因此有自然单射 $\operatorname{Pic}(X)\hookrightarrow\operatorname{Cl}(X)$。

由精确序列，每个 Weil 类有不变代表；若原类有 Cartier 代表，和它线性等价的射线代表也仍是 Cartier，因为两者相差一个主除子，而主除子必为 Cartier。结合第四十章局部整数判据，可将 Picard 群具体写为
$$
 \operatorname{Pic}(X)
 \simeq
 \frac{\{a\in\mathbb Z^{\Sigma(1)}:
       \ \text{对每个极大锥 }\sigma\text{ 存在 }m_\sigma\in M,\
       \langle m_\sigma,v_\rho\rangle=-a_\rho\ (\rho\subseteq\sigma)\}}
 {\nu(M)}.
$$
这在类群中可看作整分段线性支撑函数所生成的子群。分母确实在分子内，因为全局角色数据可以统一给出每张仿射图的局部方程。

称 $X$ **有理因子化**（$\mathbb Q$-factorial），若每个 Weil 除子有某个正整数倍为 Cartier。注意这里所谓正整数倍可以依赖除子，不是要求它本身就在 Picard 类群中。

**定理。** 对上述扇面，
$$
 X_\Sigma\text{ 有理因子化}
 \quad\Longleftrightarrow\quad
 \text{每个锥的原始射线在 }N_\mathbb R\text{ 线性无关}.
$$
右边就是单纯形扇的条件。若每个极大锥的原始射线进一步构成 $N$ 的整数基，则每个 Weil 除子都为 Cartier，因而 $\operatorname{Pic}(X)=\operatorname{Cl}(X)$。

**证明。** 若锥为单纯形，则在每个极大锥上，其射线向量线性无关（在满维假设下构成一个 $\mathbb Q$ 基），所以对于任意整数射线系数，局部方程 $\langle m_\sigma,v_\rho\rangle=-a_\rho$ 在 $M_\mathbb Q$ 中可解。极大锥仅有有限个，选择一个公分母 $d>0$ 清掉所有这些解的分母，得到 $dD$ 的整数解，所以 $dD$ Cartier。对一般 Weil 除子先换成不变代表，主除子的倍数仍 Cartier，故整个概形有理因子化。

反过来若某个极大锥含线性相关射线，其整数坐标保证存在非零有理关系 $\sum_\rho c_\rho v_\rho=0$。选一条 $c_{\rho_0}\ne0$ 的射线，令整数系数 $a_{\rho_0}=1$，其他系数为零（全扇其他射线也置零）。如果其正整数倍可 Cartier，则在该锥上有 $m_\sigma\in M$ 满足 $\langle m_\sigma,v_\rho\rangle=-da_\rho$，配对此线性关系得到 $0=-dc_{\rho_0}$，矛盾。故有理因子化迫使所有极大锥单纯形，而它们的面继承此性质。

最后若各极大锥射线构成整数基，则上述局部线性方程对每个整数右端都有整数解，无需清分母。所以每个不变 Weil 除子已 Cartier，而任意 Weil 除子线性等价于不变代表，从而每个 Weil 除子也 Cartier。由前述包含关系即得 Picard 群等于类群。

## 44.3 几个整格实例

取二维锥 $\sigma$ 的两条原始射线 $(1,0),(1,d)$，其中整数 $d\ge2$，扇仅由此锥与其面组成。则
$$
 \nu(m_1,m_2)=(m_1,m_1+dm_2),\qquad
 \operatorname{Cl}(U_\sigma)\simeq\mathbb Z/d\mathbb Z
$$
（以第二坐标减第一坐标模 $d$ 给商映射）。$D_2$ 的类生成这个有限群。局部整数 Cartier 判据要求 $m_1=-a_1,\ m_1+dm_2=-a_2$，即 $d\mid (a_1-a_2)$。因此 Cartier 类在该仿射锥上均为零，$\operatorname{Pic}(U_\sigma)=0$，而 $\operatorname{Cl}(U_\sigma)$ 不为零；它是有理因子化的，因为锥单纯形。

对 $\mathbb P^2$ 的三条射线 $(1,0),(0,1),(-1,-1)$，类群矩阵将 $(a,b)$ 送到 $(a,b,-a-b)$，故商自由秩一，三个射线除子类相同，且每个极大锥的两射线构成整数基，因此 Picard 群同样为 $\mathbb Z$。

若在正象限锥加入中间射线 $(1,1)$（即吹起对应固定点），按射线 $(1,0),(1,1),(0,1),(-1,-1)$ 排列，主除子关系为
$$
 D_1+D_2-D_4=0,\qquad D_2+D_3-D_4=0.
$$
选 $H=[D_4],E=[D_2]$，得到 $[D_1]=[D_3]=H-E$，类群由 $H,E$ 自由生成。所有极大锥仍光滑，故 Picard 群也有自由秩二。这与该吹起引入一条例外除子的几何直觉一致。

## 习题

<div data-mb-exercise="ch44-ex01">

对二维锥的射线 $(1,0),(2,5)$，求类群及 Cartier 系数条件，计算第二射线除子的类阶及其最小正 Cartier 倍数。

</div>

<div data-mb-exercise="ch44-ex02">

对 $\mathbb P^1\times\mathbb P^1$，四条射线取 $(1,0),(0,1),(-1,0),(0,-1)$。计算其类群、射线关系，并指出 Picard 群。

</div>

<div data-mb-exercise="ch44-ex03">

在 $N=\mathbb Z^3$ 中取锥的四条射线 $(1,0,1),(0,1,1),(-1,0,1),(0,-1,1)$。找出非零整数线性关系，并构造一个没有任何正 Cartier 倍数的射线除子。

</div>

<div data-mb-exercise="ch44-ex04">

对上述吹起 $\mathbb P^2$ 的四射线扇，求整数系数向量 $(a_1,a_2,a_3,a_4)$ 所代表的 $H,E$ 坐标，并验证两个主除子生成元都映为零。

</div>

<div data-mb-exercise="ch44-ex05">

设满维仿射单纯形锥的恰好 $n$ 条原始射线组成方阵 $V$，$|\det V|=d>0$。证明类群是阶为 $d$ 的有限群，且每个 Weil 除子的 $d$ 倍为 Cartier。是否可以由 $d$ 的数值断言该有限群总是循环群？

</div>
