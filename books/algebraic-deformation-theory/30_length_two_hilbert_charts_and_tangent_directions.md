# 第三十章　两个点碰到一起，为什么还留下一个方向

两个不同点的无序对，可由中点与两点差描述，只是差向量可以换号。若让两个点碰到一起，差向量变成零；但平坦的长度二子概形没有变成一个普通点，它仍记着一条碰撞方向。这条方向可以不用看路径、也不用猜退化极限，直接从二阶商代数里读出来。工具只有乘法的迹和一个二阶特征多项式。

## 30.1 用迹分开标量和方向因子

固定域 $k$，假定 $\operatorname{char}k\ne2$，令环境空间为 $\mathbb A^d_k$，$d\ge1$。在任意交换 $k$-代数 $S$ 上考虑一个族：
$$
 A=S[x_1,\ldots,x_d]/I,\qquad A\text{ 作为 }S\text{-模有限局部自由，秩为 }2.
$$
这就是长度二嵌入零维族所需的数据。记 $\bar x_i$ 为坐标在 $A$ 中的像、$m_b:A\to A$ 为乘以 $b$，令
$$
 c_i=\tfrac12\operatorname{tr}(m_{\bar x_i}),\qquad
 A_0=\{b\in A:\operatorname{tr}(m_b)=0\}.
$$
因为 $\operatorname{tr}(m_1)=2$，$A=S\cdot1\oplus A_0$，其中 $A_0$ 是秩一局部自由模。映射 $b\mapsto b-\tfrac12\operatorname{tr}(m_b)\,1$ 给出了取无迹部分的投影。各 $\bar x_i-c_i$ 均落在这一秩一部分。

**引理 30.1（无迹方向的平方是标量）。** 对任一 $b\in A_0$，有 $b^2=-\det(m_b)\,1$。若 $b$ 生成 $A_0$，则 $A\cong S[T]/(T^2-\delta)$，其中 $\delta=-\det(m_b)$，同构将 $T$ 送到 $b$。

**证明。** 二阶 Cayley–Hamilton 恒等式对任一交换环上的二阶矩阵成立，局部取基后可用于 $m_b$；迹为零使其变为 $m_b^2+\det(m_b)I_2=0$。作用到 $1$ 即给平方关系。这一等式不依赖取基，故整体成立。若 $b$ 生成 $A_0$，两边分别具有基 $1,T$ 和 $1,b$，自然的代数映射发送基到基，所以是同构。特别是无论基环有没有幂零元，这个归一化仍成立。

## 30.2 一组显式图册，参数没有暗藏的关系

对每个 $j\in\{1,\ldots,d\}$，取 $1,\bar x_j$ 组成基的开图。此时 $\tau_j=\bar x_j-c_j$ 生成无迹直线，并唯一写
$$
 \bar x_i=c_i+\lambda_i\tau_j,\qquad \lambda_j=1,\qquad \tau_j^2=\delta_j.
$$
这里 $\lambda_i$ 依赖当前图的选择，在图内不另标 $j$；$c_i$ 则与图无关。

**定理 30.2（长度二 Hilbert 图）。** 第 $j$ 图由互不受限的 $2d$ 个参数 $c_1,\ldots,c_d,(\lambda_i)_{i\ne j},\delta_j$ 给出。它的通用理想为
$$
 I_j=\bigl(x_i-c_i-\lambda_i(x_j-c_j):i\ne j,\ \
                  (x_j-c_j)^2-\delta_j\bigr).
$$
各图覆盖 $\operatorname{Hilb}^2(\mathbb A^d_k)$。与第 $h$ 图的交上 $\lambda_h$ 可逆，且坐标变换为
$$
 \tau_h=\lambda_h\tau_j,\qquad
 \lambda_i'=\lambda_i/\lambda_h,\qquad
 \delta_h=\lambda_h^2\delta_j
$$
（$c_i$ 全部不变）。

**证明。** 给定族及单位基 $1,\bar x_j$，引理给 $1,\tau_j$ 为基且平方为标量，故所有参数按所写式唯一读出。反过来，以上理想先消去 $i\ne j$ 的坐标，再留一个首一二次方程；商作为 $S$-模以 $1,x_j-c_j$ 为基，且后者的乘法矩阵在此基下为
$\begin{pmatrix}0&\delta_j\\1&0\end{pmatrix}$。因此确是长度二族，既没有额外关系，也没有漏掉迹条件。这两构造对基环变换相容，证明开图由所写仿射空间表示。

在任一几何纤维中，若所有 $\bar x_i$ 都是标量，则它们无法作为代数生成一个二维代数。因此至少一项的无迹坐标非零，在该纤维中与 $1$ 成基。「与 $1$ 成基」是行列式不为零的开条件，于是这些开图覆盖。给定第 $j$ 图，第 $h$ 次坐标的无迹部分是 $\lambda_h\tau_j$，它生成当且仅当 $\lambda_h$ 是单位；改用它作基元立即给出变换式。

这个论证让图册保留整个参数的家族信息，不只是逐个几何点分类；例如在带幂零元的基环上，$\delta_j$ 可以非零却不可逆，仍是可自由指定的一阶碰撞参数。

## 30.3 非约化纤维保留了哪一条线

在代数闭域上的一个几何点，若 $\delta_j\ne0$，则 $T^2=\delta_j$ 有两个不同根，得到两个点
$$
 c\pm\sqrt{\delta_j}\,\lambda,\qquad
 c=(c_1,\ldots,c_d),\quad\lambda=(\lambda_1,\ldots,\lambda_d),\quad\lambda_j=1 .
$$
若 $\delta_j=0$，则商为 $k[\varepsilon]/(\varepsilon^2)$，由 $x_i\mapsto c_i+\lambda_i\varepsilon$ 定义。对任意多项式 $f$，映射给
$$
 f(c)+\varepsilon\sum_i\lambda_i(\partial_i f)(c),
$$
因为 $\varepsilon^2=0$ 抹掉所有二阶以上项。因此这是由中心 $c$ 和一条切向直线 $k\lambda$ 决定的非约化二点；重标 $\varepsilon$ 只会改变方向向量的倍数，不改变嵌入的理想。

**推论 30.3（整个图册及非约化除子）。** Hilbert 平方在这个仿射模型中同构于
$$
 \mathbb A^d_c\times \operatorname{Tot}\bigl(\mathcal O_{\mathbb P^{d-1}}(-2)\bigr).
$$
因此整体维数为 $2d$ 且光滑；非约化点对应直线丛的零截面，固定中心 $c$ 的非约化方向形成 $\mathbb P^{d-1}$。

**证明。** 将 $\lambda$ 的不同比例按各 $\lambda_j=1$ 归一，得到射影空间的标准图。若 $v_j$ 为此图上重标好的方向向量，重叠处 $v_h=v_j/\lambda_h$。依定理，$\delta_h v_h^{\otimes2}=\delta_j v_j^{\otimes2}$，所以 $\delta_j$ 是同一个方向张量平方上的局部纤维系数。这些方向线组成 $\mathcal O(-1)$，平方即 $\mathcal O(-2)$，且中心坐标直接分离。光滑由各图是 $2d$ 维仿射空间得到；$\delta_j=0$ 的零条件在各重叠保持不变，恰给零截面。

## 习题

<div data-mb-exercise="ch30-ex01">

在 $d=2$、$x$ 为基坐标的图中，取中心 $(1,-2)$、方向 $(1,3)$、$\delta_x=4$。写出理想及两个几何点；将 $\delta_x$ 改成零时，还留下什么几何数据？

</div>

<div data-mb-exercise="ch30-ex02">

在平面 $x$ 图中，令方向为 $(1,\lambda)$ 且 $\lambda$ 是单位。写出相应 $y$ 图里的方向与平方参数，并在重叠处用代数式直接核对两个理想生成同一个理想。

</div>

<div data-mb-exercise="ch30-ex03">

三维原点处取非约化方向 $(1,2,-1)$。用值和方向导数描述哪些多项式落在理想中，再写出三个显式多项式生成元。

</div>

<div data-mb-exercise="ch30-ex04">

在 $S=k[u]$ 上固定中心 $0$ 和方向 $(1,2)$，取 $\delta_x=u$。写出在该族中的坐标环并证明它对 $S$ 平坦；说明 $u=0$ 与 $u\ne0$ 的几何纤维差别。这里不需要在 $S$ 内选择 $\sqrt u$。

</div>

<div data-mb-exercise="ch30-ex05">

现在仅为检验假设，改在特征二的域考虑 $A=k[T]/(T^2-T)$。求 $m_1,m_T$ 的迹，说明本章的无迹分解为何不能直接用于它；是否因此能断定长度二 Hilbert 概形在特征二不存在？

</div>

[本章习题解答](SOLUTIONS.md#第三十章)
