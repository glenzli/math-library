# 第四十八章　为什么计数生成树的配分函数正好控制图上高斯场的归一化常数

第四十二章已经把图高斯自由场的高度差方差与有效电阻联系起来；第四十七章则解释了消去内部顶点时的 Gaussian 积分。现在从同一个图 Laplace 行列式出发，发现它还有一个完全离散的组合意义：所有生成树的边权乘积之和。把两个模型接起来，可以用连续 Gaussian 场的边差方差计算离散随机生成树的边包含概率，并精确描述改变一条边的权重如何改变配分函数。

## 48.1　加权生成树与约化关联矩阵

取有限连通无向图 $G=(V,E)$，$n=|V|\ge2$，每条边 $e$ 的权重 $w_e>0$；允许平行边，但不考虑自环。给每条边任取一个方向，定义关联矩阵 $B\in\mathbb R^{|E|\times n}$，边的行向量在起点、终点分别取 $+1,-1$，其余为零。于是 $(Bh)_e$ 为带符号高度差。定义
$$
 W=\operatorname{diag}(w_e),\qquad L=B^{\mathsf T}WB.
$$
固定任意锚点 $o\in V$，删去 $B$ 的对应列得 $\widehat B$，删去 $L$ 的对应行列得 $\widehat L=\widehat B^{\mathsf T}W\widehat B$。由于全图连通，若 $\widehat B h=0$，将向量补入锚点值零，则每条边两端的高度都相同，故 $h=0$。所以 $\widehat B$ 列满秩，$\widehat L$ 正定。

生成树是覆盖全部顶点且连通无圈的边集，含 $n-1$ 条边。令
$$
 \tau(G)=\sum_{T\ \text{为生成树}}\prod_{e\in T}w_e,
 \qquad \mathbb P(T)=\frac1{\tau(G)}\prod_{e\in T}w_e .
 \tag{48.1}
$$
图连通确保至少有一棵生成树；因此概率法有定义。它是一个边权乘积形式的 Gibbs 法，但配置不是所有边的独立选择，而是满足全局树约束的边集。

## 48.2　Cauchy–Binet 给出矩阵树恒等式

**引理 48.1（关联矩阵的生成树子式）。** 对任何 $S\subset E$、$|S|=n-1$，$\widehat B_S$ 是从 $\widehat B$ 取这些边的行所得的方阵，则
$$
 (\det\widehat B_S)^2=
 \begin{cases}
 1,&S\text{ 为生成树},\\
 0,&\text{否则}.
 \end{cases}
 \tag{48.2}
$$

**证明。** 若 $S$ 不连通，则取一块不含锚点的连通分量，在该分量上高度为一、其余为零，得到 $\widehat B_S$ 的非零核向量，行列式为零。若 $S$ 含圈，则圈上按一致方向排列的关联行适当变号后和为零（平行边形成的长度二圈也适用），所以同样行列式为零。若 $S$ 为生成树且 $n\ge2$，树至少有两个叶顶点，可选一个不是锚点的叶子。它在约化矩阵中的列只有唯一非零项 $\pm1$，沿该列展开行列式，剩余行列式是删去该叶及其唯一边后的较小锚定树关联矩阵的行列式。归纳至 $n=1$ 的空行列式为一，得绝对值为一。证毕。

**定理 48.2（加权矩阵树公式）。** $\tau(G)=\det\widehat L$，与锚点的选择无关。

**证明。** 记 $A=W^{1/2}\widehat B$。Cauchy–Binet 公式应用于 $A^{\mathsf T}A$ 给
$$
 \det\widehat L=\sum_{S\subset E,\ |S|=n-1}(\det A_S)^2
 =\sum_{S\subset E,\ |S|=n-1}
    \left(\prod_{e\in S}w_e\right)(\det\widehat B_S)^2.
$$
代入 (48.2)，只保留生成树的项，恰是 (48.1)。由于右端与锚点无关，公式也证明所有锚定主子式相等。证毕。

这证明了加权树的配分函数，而不仅仅是未经证明地引用无权图上的数树公式。更换边权只改变各树的权重，不影响关联矩阵子式的 $0$ 或 $\pm1$ 结构。

## 48.3　锚定 Gaussian 积分与单边包含概率

在锚点处固定高度 $h_o=0$，其他高度服从 Gaussian Gibbs 密度，能量为 $\mathcal E(h)=\frac12h^{\mathsf T}\widehat Lh$，逆温度 $\beta>0$。由正定矩阵的 Gaussian 积分和定理48.2，
$$
 Z_{\rm G}(\beta,w)
 =\int_{\mathbb R^{n-1}}e^{-\beta h^{\mathsf T}\widehat Lh/2}dh
 =\left(\frac{2\pi}{\beta}\right)^{(n-1)/2}\tau(G)^{-1/2}.
 \tag{48.3}
$$
这个积分使用固定锚定坐标的 Lebesgue 测度，不能把同一常数直接移植到不同规范下的体积测度而不检查 Jacobian。其协方差为 $\beta^{-1}\widehat L^{-1}$，沿边差值可用约化关联行直接计算。

记 $b_e$ 为 $\widehat B$ 的第 $e$ 行的转置，边包含指示变量为 $I_e(T)=\mathbf1_{\{e\in T\}}$。由于 (48.1) 是有限和，关于对数边权求导得
$$
 \frac{\partial}{\partial\log w_e}\log\tau(G)=\mathbb E_{\rm T} I_e.
 \tag{48.4}
$$

**定理 48.3（边概率、有效电阻和 Gaussian 涨落）。** 对边 $e$ 的两个端点 $u,v$，
$$
 \mathbb P(e\in T)=w_e b_e^{\mathsf T}\widehat L^{-1}b_e
                 =w_e R_{\rm eff}(u,v)
                 =\beta w_e\,\mathbb E_{\rm G}(h_u-h_v)^2 .
 \tag{48.5}
$$

**证明。** $\widehat L=\sum_{f\in E}w_f b_f b_f^{\mathsf T}$，故
$\partial_{\log w_e}\widehat L=w_e b_e b_e^{\mathsf T}$。对 $\log\det\widehat L$ 求导使用 Jacobi 公式，结合 (48.4) 得
$$
 \mathbb E_{\rm T} I_e
   =\operatorname{tr}(\widehat L^{-1}w_e b_e b_e^{\mathsf T})
   = w_e b_e^{\mathsf T}\widehat L^{-1}b_e .
$$
第四十二章的单位流变分（定理42.2）给 $R_{\rm eff}(u,v)$ 等于全图 Laplace 伪逆在端点差向量上的二次型；锚定方程与零均值方程只差常数，因此在高度差上不变，等于约化形式。最后，由 Gaussian 协方差可知带符号边差 $b_e^{\mathsf T}h$ 的平方期望为 $\beta^{-1}b_e^{\mathsf T}\widehat L^{-1}b_e$。证毕。

作为一致性检查，每棵树恰有 $n-1$ 条边，所以有
$$
 \sum_{e\in E}w_e R_{\rm eff}(e)=n-1.
 \tag{48.6}
$$
这也可由矩阵迹 $\sum_e w_e b_e^{\mathsf T}\widehat L^{-1}b_e
=\operatorname{tr}(\widehat L^{-1}\widehat L)=n-1$ 直接证明，是有限图有效电阻的 Foster 恒等式。对 (48.3) 求边权对数导数，还得到 $\partial_{\log w_e}\log Z_{\rm G}=-\mathbb E_{\rm T}I_e/2$。这与在 Gaussian 积分内部求导产生的 $-\beta w_e\mathbb E_{\rm G}(h_u-h_v)^2/2$ 完全一致；求导可在正边权的一个紧邻域内由公共正定下界保证积分支配。

## 48.4　有限幅度的单边改权：不仅能算导数

设只把边 $e$ 的权重乘以 $\rho>0$，其余不变，记新图配分函数 $\tau_\rho$。在原概率法下，
$$
 \frac{\tau_\rho}{\tau}=\mathbb E_{\rm T}\rho^{I_e}
   =1+(\rho-1)p_e,\qquad p_e=\mathbb E_{\rm T}I_e.
 \tag{48.7}
$$
这也可由矩阵行列式引理得出，因为 $\widehat L_\rho=\widehat L+(\rho-1)w_e b_e b_e^{\mathsf T}$。两种证明分别使用树权重的线性性与秩一更新，结论相同。改权后的包含概率恰为
$$
 p_e(\rho)=\frac{\rho p_e}{1+(\rho-1)p_e}.
 \tag{48.8}
$$
由修改后的概率法直接计算分子只包含树中的 $e$，即可得到。若 $0<p_e<1$，新包含概率随 $\rho$ 严格增加；其对数权重导数为 $p_e(\rho)(1-p_e(\rho))$。若边是桥（删去后图不连通），则所有生成树都需要它，故 $p_e=1$，改正权不改变包含概率。反之若边不是桥，存在不含它的生成树，同时它本身作为无圈边集可延拓至一棵树，故 $0<p_e<1$。

令 $\rho=0$ 表示删边，(48.7) 仍然成立（按直接删除含此边的树解释）：若 $p_e<1$，删边后仍有正配分函数；若 $p_e=1$，树配分函数为零，相应约化 Laplace 不再正定，未额外锚定的新分量使 Gaussian 积分发散。对 $\rho>0$，
$$
 \frac{Z_{\rm G}(\beta,w_\rho)}{Z_{\rm G}(\beta,w)}
   =[1+(\rho-1)p_e]^{-1/2}.
 \tag{48.9}
$$
因此改变一个连续二次耦合的积分效应由原离散树概率精确表达。下一章将将这个一条边的恒等式推广成任意边集的包含概率与计数分布。

## 习题

<div data-mb-exercise="ch48-ex01">

**练习 48.1。** 对三角形边权 $a,b,c>0$，列出全部树，直接求 $\tau(G)$；锚定一顶点后计算 $\det\widehat L$ 并核对。

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2。** 两个顶点之间有 $m$ 条平行边，权重 $w_1,\ldots,w_m$。求生成树配分函数、任意边的包含概率及锚定 Gaussian 方差，核对 (48.5)。

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3。** 单位边权的完全图 $K_n$ 的 Laplace 为 $nI-\mathbf1\mathbf1^{\mathsf T}$。由约化矩阵特征值求 $\tau(K_n)$，再用 Foster 恒等式与边对称性求边包含概率。

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4。** 单位权四边形的某条边当前被随机生成树包含的概率是多少？将这条边的权重乘三，求新的包含概率与 Gaussian 配分函数之比。

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5。** 将全部边权同时乘 $\rho>0$，分别从树中固定边数和 Gaussian 积分的尺度变换得到两个配分函数的新旧比例，并比较每条边包含概率。

</div>
