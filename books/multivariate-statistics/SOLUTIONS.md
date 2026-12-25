# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 两列均值分别为 $2$ 和 $2$，所以 $\bar x=(2,2)^\top$，中心化点为 $(-1,2),(0,0),(1,-2)$。按定义 1.3，
$$
S=\frac12\begin{pmatrix}2&-4\\-4&8\end{pmatrix}
=\begin{pmatrix}1&-2\\-2&4\end{pmatrix}.
$$
令 $w=(1,-2)^\top$，则 $S=ww^\top$。所以 $Sw=(w^\top w)w=5w$，而与 $w$ 垂直的向量乘以 $S$ 都得到零。一组单位主方向及其特征值为
$$
u_1=\frac1{\sqrt5}\binom{1}{-2},\quad \lambda_1=5,\qquad
u_2=\frac1{\sqrt5}\binom{2}{1},\quad \lambda_2=0.
$$
按定义 1.7，第一得分依次为 $-\sqrt5,0,\sqrt5$。三个中心化点都是 $w$ 的倍数，第二得分全为零，故按 $\bar x+t_{i1}u_1$ 可精确还原每个点。若将 $u_1$ 换成反方向，三个得分同时换号，重建不变。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 均值为 $(0,2/3)^\top$，中心化后的第一列是 $-1,0,1$，第二列是 $1/3,-2/3,1/3$。两列的平方和分别为 $2$ 和 $2/3$，乘积之和为 $-1/3+1/3=0$。因此
$$
S=\begin{pmatrix}1&0\\0&1/3\end{pmatrix}.
$$
第一主方向可取 $u_1=(1,0)^\top$，第一主轴的纵坐标恒为 $2/3$。由命题 1.8，只沿这条轴作直线重建的平方误差之和是 $(3-1)\cdot(1/3)=2/3$。

取上述方向时，第一得分 $t$ 就是原点的横坐标。这三个观测都满足纵坐标等于横坐标的平方，故以 $(t,t^2)$ 重建可以精确还原它们。这不与命题 1.8 矛盾：该命题比较的是直线重建，而这里把得分还原成抛物线上的点。本例也说明，样本协方差为零并不排除一个变量由另一个变量完全确定。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 由命题 1.6 证明中的特征多项式，两个特征值的乘积等于常数项，故
$$
s_{11}s_{22}-s_{12}^2=\lambda_1\lambda_2\ge0.
$$
因 $\lambda_1\ge\lambda_2\ge0$，等号成立当且仅当 $\lambda_2=0$。

若 $\lambda_2=0$，取命题 1.6 中对应的单位方向 $u_2$。由命题 1.5，各点的 $u_2^\top x_i$ 全相等，因此各点都落在过均值、与 $u_2$ 垂直的直线上。反之，若各点落在同一直线上，取该直线的单位法向 $v$。各点的 $v^\top x_i$ 全相等，故命题 1.5 给出 $v^\top Sv=0$。由命题 1.6，最小投影方差 $\lambda_2$ 因而为零。这个论证不需要两列方差为正；全体点重合时，任取一条过该点的直线即可。

若两列方差都正且取等号，定义 1.11 中的 $r$ 为 $1$ 或 $-1$，符号与 $s_{12}$ 相同。标准化数据满足
$$
\frac1{n-1}\sum_{i=1}^n (z_{i2}-r z_{i1})^2
=1-2r^2+r^2=0.
$$
这里两列的均值都是零、方差都是 $1$、协方差为 $r$。由平方和为零，每个点都满足 $z_{i2}=r z_{i1}$。因此正号对应直线 $z_2=z_1$，负号对应直线 $z_2=-z_1$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 由定义 1.1，$\bar x'=Q\bar x+b$，故 $c_i'=Qc_i$。代入定义 1.3，
$$
S'=\frac1{n-1}\sum_{i=1}^n Qc_i c_i^\top Q^\top=QSQ^\top.
$$
取旧样本的一组单位主方向 $u_1,u_2$，令 $u_j'=Qu_j$。因为 $Q^\top Q=I_2$，新方向仍是正交单位向量，且
$$
S'u_j'=QSQ^\top Q u_j=QSu_j=\lambda_j u_j'.
$$
这就给出了按同一特征值次序排列的新主方向；即使特征值相等，也可以对旧样本选定的一组方向作这样的对应。定义 1.7 给出新得分 $(Qu_j)^\top Qc_i=u_j^\top c_i$，与旧得分相同。最佳直线是随样本一起变换的那条旧最佳直线；若原来有多条最佳直线，这样变换得到的每条仍然最佳。由命题 1.8，最小平方误差之和都是 $(n-1)\lambda_2$，没有变化。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 原均值为 $(4,7)^\top$，中心化点是 $(1,0),(-1,0),(0,3),(0,-3)$。由定义 1.3，原协方差矩阵为
$$
S=\begin{pmatrix}2/3&0\\0&6\end{pmatrix}.
$$
第二列乘以 $a$ 后，中心化点的第二坐标也乘以 $a$，故新均值为 $(4,7a)^\top$，新协方差矩阵为 $\operatorname{diag}(2/3,6a^2)$。将新坐标记为 $(p,q)$。由命题 1.6，比较两个对角元即可：
- 当 $0<a<1/3$ 时，$2/3>6a^2$，第一主轴是水平直线 $q=7a$。
- 当 $a>1/3$ 时，$6a^2>2/3$，第一主轴是竖直直线 $p=4$。
- 当 $a=1/3$ 时，两特征值相等，每条过 $(4,7a)$ 的直线都可以作为第一主轴。

对任意 $a>0$，两列方差都为正，协方差始终为零。按定义 1.11 标准化后，相关矩阵为 $I_2$。因此在标准化坐标中，每条过原点的直线都有相同的投影方差，无论 $a$ 取何值，都没有唯一的第一主轴。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** $(X,Y_1)$ 是联合高斯向量，因为它是 $(X,Y)$ 的坐标投影。只使用 $Y_1$ 时，条件块为 $2$，交叉协方差为 $1$。由定理 2.6，给定 $Y_1=y_1$ 的条件均值与方差分别为
$$
1+\frac12(y_1-2),\qquad 5-\frac12=\frac92.
$$
所以在 $y_1=3$ 处，条件均值为 $3/2$，条件方差为 $9/2$。

同时使用两项读数时，$\det C=5$，并且
$$
C^{-1}=\frac15\begin{pmatrix}3&-1\\-1&2\end{pmatrix},
\qquad BC^{-1}=\begin{pmatrix}0&1\end{pmatrix}.
$$
再用定理 2.6，给定 $Y=(y_1,y_2)^\top$ 的条件均值是 $1+(y_2+1)$，条件方差是 $5-(0,1)B^\top=2$。在 $(y_1,y_2)=(3,0)$ 处，条件均值和条件方差都是 $2$。

不使用 $Y_2$ 时，$Y_1$ 确实能提供线性预测信息。但减去 $1+(Y_2+1)$ 后，残差与 $Y_1$ 的协方差是
$$
\operatorname{Cov}(X,Y_1)-\operatorname{Cov}(Y_2,Y_1)=1-1=0.
$$
残差与 $Y_2$ 的协方差也为 $3-3=0$。由于残差与观测块联合高斯，引理 2.4 说明这两项读数都不会再改变该残差的分布。因此，已用 $Y_2$ 预测时，$Y_1$ 不必再进入预测式。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 因为二阶矩有限且 $C$ 可逆，命题 2.2 给出 $R=X-\mu_X-L(Y-\mu_Y)$，其均值为零，方差为 $S$，且 $\mathbb E[R(Y-\mu_Y)^\top]=0$。对任意 $K$，
$$
X-\mu_X-K(Y-\mu_Y)=R-(K-L)(Y-\mu_Y).
$$
平方取期望时，交叉项因上述零协方差而消失。第一项是 $\mathbb E[R^2]=S$，第二个平方项的期望是 $(K-L)C(K-L)^\top$，这就给出所求等式。按 2.4 节对协方差块的判别，$C$ 可逆时，任何非零行向量乘以 $Y$ 都有正方差。因此第二项仅在 $K=L$ 时为零，唯一最优系数是 $L$。

在给出的离散模型中，$\mu_Y=0$、$C=2/3$、$\mu_X=2/3$，而
$$
B=\mathbb E[(Y^2-2/3)Y]=\mathbb E[Y^3]-\tfrac23\mathbb E[Y]=0.
$$
所以 $L=0$，最优预测是常数 $2/3$，其均方误差为 $\operatorname{Var}(Y^2)=2/9$。另一方面，$X=Y^2$ 已经是 $Y$ 的可测函数。把 $M=Y^2$ 代入定义 2.5 的检验等式，两边相同；减去这个条件均值后，残差恒为零。因此
$$
\mathbb E[X\mid Y]=Y^2,\qquad \operatorname{Var}(X\mid Y)=0
$$
几乎处处成立。线性预测的残差 $Y^2-2/3$ 虽与 $Y$ 不相关，却随着 $Y$ 取值而改变。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** $Y=G$ 是标准正态。由于 $J$ 与 $G$ 独立，给定 $J=1$ 或 $J=-1$ 时，$X$ 分别服从 $G$ 或 $-G$ 的分布。标准正态分布关于零对称，所以这两种情形给出同一个标准正态分布，$X$ 的边际分布也是标准正态。由零均值和独立性，
$$
\operatorname{Cov}(X,Y)=\mathbb E[JG^2]=\mathbb E[J]\mathbb E[G^2]=0.
$$
但是 $X+Y=(J+1)G$ 恰有 $1/2$ 的概率等于零：$J=-1$ 时恒为零，$J=1$ 时是 $2G$，而正方差的一维正态分布有密度。这个和既不是常数，也不是有密度的正态变量，故不满足定义 2.3 的线性组合条件。

对每个 Borel 集 $H\subseteq\mathbb R$，利用 $J$ 与 $Y$ 独立，有
$$
\mathbb E[X\mathbf 1_{\{Y\in H\}}]
=\mathbb E[J]\mathbb E[Y\mathbf 1_{\{Y\in H\}}]=0.
$$
定义 2.5 给出 $\mathbb E[X\mid Y]=0$。又因为 $X^2=Y^2$，所以 $\operatorname{Var}(X\mid Y)=Y^2$ 几乎处处。若误用定理 2.6，把 $A=C=1$、$B=0$ 代入，会得到条件均值 $0$、条件方差 $1$。均值碰巧正确，方差却不同，因为 $Y^2$ 不几乎处处等于 $1$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 令 $L=BC^{-1}$，$R=X-\mu_X-L(Y-\mu_Y)$。命题 2.2 给出 $\mathbb E[R]=0$ 和 $\operatorname{Cov}(R)=S$，所以 $a^\top Sa=\mathbb E[(a^\top R)^2]$。若 $a^\top Sa=0$，则 $a^\top R=0$ 几乎处处，故
$$
a^\top X=d+b^\top Y,\qquad
b=L^\top a,\quad d=a^\top\mu_X-b^\top\mu_Y.
$$

反过来，若该仿射等式几乎处处成立，取期望确定 $d=a^\top\mu_X-b^\top\mu_Y$，然后中心化得
$$
a^\top(X-\mu_X)=b^\top(Y-\mu_Y).
$$
两边乘以 $(Y-\mu_Y)^\top$ 后取期望，得到 $a^\top B=b^\top C$。因 $C$ 可逆，$b^\top=a^\top BC^{-1}=a^\top L$，所以 $a^\top R=0$，从而 $a^\top Sa=0$。这也证明了 $b,d$ 唯一。

按 2.4 节的判别，对于任何有有限二阶矩的向量，协方差奇异等价于存在非零系数的线性组合几乎处处为常数。若 $\Sigma$ 奇异，取不全为零的 $a,c$ 使 $a^\top X+c^\top Y$ 几乎处处为常数。这里 $a$ 不能为零，否则 $C$ 的可逆性就会被破坏。因此由前一结论，$a^\top Sa=0$。由于 $S$ 是 $R$ 的协方差，且 $a\ne 0$，这说明 $S$ 奇异。反过来，若 $S$ 奇异，取非零的 $a$ 满足 $Sa=0$，则 $a^\top Sa=0$。前一结论给出 $a^\top X-b^\top Y=d$ 几乎处处成立，而其系数不全为零，故 $\Sigma$ 奇异。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 各向量都是独立标准正态向量 $(G,U,V)^\top$ 的线性变换，因此所用的拼接向量均为高斯向量，且各分量均值为零。

1. 对条件块 $(Y_1,Y_2)^\top$，由独立性和单位方差算得
   $$
   A=1,\qquad B=\begin{pmatrix}1&1\end{pmatrix},\qquad
   C=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
   $$
   例如 $\operatorname{Cov}(Y_1,Y_2)=\operatorname{Var}(G)=1$，因为其余交叉项都为零。$C$ 的行列式为 $3$，且 $BC^{-1}=(1/3,1/3)$。定理 2.6 给出
   $$
   \mathbb E[X\mid Y_1,Y_2]=\frac{Y_1+Y_2}{3},
   \qquad
   \operatorname{Var}(X\mid Y_1,Y_2)=1-\frac23=\frac13
   $$
   几乎处处成立。

2. 先把 $(X,Y_2)^\top$ 作为待预测块，把 $Y_1$ 作为条件块。条件块为 $2$，交叉协方差列为 $(1,1)^\top$。由定理 2.6，两个条件均值都是 $Y_1/2$，故
   $$
   R=X-\tfrac12 Y_1,\qquad W=Y_2-\tfrac12 Y_1.
   $$
   由命题 2.2，残差块与 $Y_1$ 的交叉协方差为零，残差块的协方差为
   $$
   \operatorname{Cov}\begin{pmatrix}R\\W\end{pmatrix}
   =\begin{pmatrix}1&1\\1&2\end{pmatrix}
     -\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}
   =\begin{pmatrix}1/2&1/2\\1/2&3/2\end{pmatrix}.
   $$
   因为残差块与 $Y_1$ 仍联合高斯，引理 2.4 给出它们的独立性。

   现在用 $W$ 预测 $R$。条件块 $\operatorname{Var}(W)=3/2$ 可逆，命题 2.2 给出新残差
   $$
   T=R-\frac{1/2}{3/2}W=R-\tfrac13 W,\qquad
   \operatorname{Var}(T)=\tfrac12-\frac{(1/2)^2}{3/2}=\tfrac13.
   $$
   $T$ 的均值为零。它与 $W$ 的协方差为零，又因 $R,W$ 各自与 $Y_1$ 的协方差为零，$T$ 与 $Y_1$ 的协方差也为零。$T$ 和整个块 $(Y_1,W)^\top$ 联合高斯，故引理 2.4 给出 $T$ 独立于这个块。由于 $W=Y_2-Y_1/2$，给定 $(Y_1,W)$ 与给定 $(Y_1,Y_2)$ 所确定的事件完全相同。最后，
   $$
   X=\tfrac12 Y_1+\tfrac13 W+T=\tfrac13(Y_1+Y_2)+T.
   $$
   按定义 2.5，独立于观测的 $T$ 的条件均值仍为零，条件二阶矩仍为 $1/3$。因此这一步得到的条件均值和条件方差都与第 1 问一致。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 均值为 $(5,0)$，中心化后三点是 $(0,-2),(0,0),(0,2)$。按定义 3.1，
$$
S=\begin{pmatrix}0&0\\0&8/3\end{pmatrix}.
$$
由命题 3.4，最大投影方差为 $8/3$，方向竖直。反之，对单位向量 $u=(a,b)^\top$，未减均值的平方平均是
$$
\frac13\bigl[(5a-2b)^2+(5a)^2+(5a+2b)^2\bigr]
=25a^2+\frac83b^2.
$$
它在 $a=\pm1,\ b=0$ 时最大，选的是水平方向。多出来的 $25a^2$ 是投影均值的平方，不是刻度的波动。

固定一条过原点的直线，按命题 3.6 证明中的勾股关系，最好的重构是正交投影。其平均平方误差等于原向量平均平方长度 $25+8/3$ 减去上述未中心化的投影平方平均，故最优直线为 $y=0$，误差为 $8/3$。允许平移时，由命题 3.6，最优直线过均值且方向竖直，即 $x=5$，三个点都能精确重构，误差为零。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 记 $e_1,\ldots,e_4$ 为标准坐标基。由命题 3.6，最优仿射子空间必须经过均值 $0$，所以只需求其线性方向空间。按命题 3.4 的取等条件：

- $k=1$ 时，阈值是 $5$，不小于 $5$ 的特征空间只有 $\mathbb R e_1$，所以它是唯一的最优直线。最小误差为 $2+2+1=5$。
- $k=2$ 时，阈值是 $2$，空间必须包含 $e_1$，且包含在 $\operatorname{span}\{e_1,e_2,e_3\}$ 中。全部最优平面为 $\operatorname{span}\{e_1,ae_2+be_3\}$，其中 $a^2+b^2=1$。最小误差为 $2+1=3$。
- $k=3$ 时，阈值仍是 $2$，但现在必须占满 $\operatorname{span}\{e_1,e_2,e_3\}$，所以最优空间唯一。最小误差为 $1$。

第三种情形虽只有一个最优空间，特征值 $2$ 对应的平面内却可任选一对正交单位向量作为其中两根主轴。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 若 $Sv=0$，由定义 3.1，
$$
0=v^\top Sv=\frac1n\sum_{i=1}^n(v^\top z_i)^2.
$$
每项都为零，所以 $v$ 垂直于 $W$。反过来，若 $v\perp W$，则 $Sv=n^{-1}\sum_i z_i(z_i^\top v)=0$。因此 $\ker S=W^\perp$，由秩与零空间维数的关系，$\operatorname{rank}S=\dim W$。这不超过 $p$；又因为 $\sum_i z_i=0$ 是这 $n$ 个向量的一条非平凡线性关系，也不超过 $n-1$。

零误差要求每个原点都在重构的仿射子空间内，因为每项平方误差都必须为零。这样的子空间包含点的均值 $\bar x$，其方向空间就必须包含每个 $z_i=x_i-\bar x$，因而包含 $W$。反过来，$\bar x+W$ 包含所有点，所以最少保留 $\dim W=\operatorname{rank}S$ 维。

令 $r=\min(p,n-1)$。取 $x_1=0$，取 $x_{j+1}=e_j$（$1\le j\le r$），其余点取 $0$。均值和所有中心化向量都在 $\operatorname{span}\{e_1,\ldots,e_r\}$ 中；反过来，每个 $e_j=z_{j+1}-z_1$ 都属于 $W$，故 $\dim W=r$。$r=0$ 时这个构造只取零向量，秩也是零。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 先说明 $S$ 将 $L$ 中的向量仍送到 $L$。令 $c=\lambda_k$，由命题 3.4，$E_{>c}\subseteq L\subseteq E_{\ge c}$。任取 $v\in L$，它在 $E_{>c}$ 上的正交分量属于 $L$，减去这一分量后，剩余向量属于 $L$ 且在特征值 $c$ 的特征空间内。前一分量经 $S$ 仍在 $E_{>c}$ 中，后一分量经 $S$ 只乘上常数 $c$，故 $Sv\in L$。

设所选的基为 $u_1,\ldots,u_k$。由定义 3.1，两个投影坐标的样本协方差为 $u_i^\top S u_j$。若所有非对角项都为零，把 $Su_j\in L$ 在这组基中展开，就只有 $u_j$ 方向的分量，即 $Su_j=(u_j^\top S u_j)u_j$。因此每个 $u_j$ 都是特征向量。反过来，若每个 $u_j$ 都是特征向量，则 $i\ne j$ 时 $u_i^\top S u_j=0$，因为基向量相互正交。

对给定的对角矩阵，由命题 3.4，最优二维空间为 $\operatorname{span}\{e_1,e_2\}$。取 $u_1=(e_1+e_2)/\sqrt{2}$、$u_2=(e_1-e_2)/\sqrt{2}$。两个方差各为 $(9+4)/2=13/2$，交叉协方差为 $(9-4)/2=5/2$，总方差仍为 $13$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 在第二坐标每个可能的取值下，第一坐标的正负取值成对且等概率，所以 $\mathbb E X_1=0$，也有 $\mathbb E(X_1X_2)=0$。第二坐标的均值为 $2\cdot(1/3)-1\cdot(2/3)=0$。于是
$$
\Sigma=\begin{pmatrix}17/3&0\\0&2\end{pmatrix},
$$
其中 $17/3=9\cdot(1/3)+4\cdot(2/3)$，$2=4\cdot(1/3)+1\cdot(2/3)$。由命题 3.8 和 3.4，总体的第一主轴方向为 $e_1$。以标准坐标基作特征基，两个中心化坐标就是 $X_1,X_2$。事件 $\{|X_1|=3\}$ 与 $\{X_2=2\}$ 各有概率 $1/3$，联合概率也是 $1/3$ 而不是 $1/9$，故这两个坐标不独立。

两次观测依次取到 $(3,2)$、$(2,-1)$ 的概率为 $(1/6)(1/3)=1/18$。这时样本均值为 $(5/2,1/2)$，两个中心化向量分别为 $(1,3)^\top/2$ 和它的相反向量。由定义 3.1，
$$
S=\frac14\begin{pmatrix}1&3\\3&9\end{pmatrix}.
$$
它沿 $(1,3)^\top$ 的特征值为 $5/2$，垂直方向的特征值为 $0$。由命题 3.4，样本第一主轴的单位方向可取 $(1,3)^\top/\sqrt{10}$，与总体方向 $e_1$ 不平行。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 三个观测的样本均值是 $\bar x=4$，所以 $S=((1-4)^2+(3-4)^2+(8-4)^2)/2=13$。两条与常量向量垂直的对比不必先减均值，读数分别是
$$
\frac{1-3}{\sqrt2}=-\frac2{\sqrt2},
\qquad
\frac{1+3-2\cdot8}{\sqrt6}=-\frac{12}{\sqrt6}.
$$
两平方和是 $2+24=26$，等于 $2S$，与式（4.2）同一尺度。对随机样本，两条对比相互独立，且每一条服从 $\mathcal N_1(0,\sigma^2)$。所以 $2S/\sigma^2\sim\chi^2_2$，并且由定理 4.2，它与 $\bar X\sim\mathcal N_1(\mu,\sigma^2/3)$ 独立。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 矩阵的首个主子式是 $9$，行列式为 $36-9=27$，故它正定。因 $(n-1)S=4S\sim W_2(4,\Sigma)$，由式（4.4）与式（4.5），
$$
\mathbb ES_{12}=-3,\qquad
\operatorname{Var}(S_{12})=\frac{9\cdot4+(-3)^2}{4}=\frac{45}{4},\qquad
\operatorname{Cov}(S_{11},S_{12})=\frac{2\cdot9\cdot(-3)}4=-\frac{27}2 .
$$
方向 $v$ 的总体方差为 $v^\top\Sigma v=9+4+2(-3)=7$，所以 $4v^\top Sv/7\sim\chi^2_4$。由四个独立标准正态平方的方差相加，$\operatorname{Var}(\chi^2_4)=4(3-1)=8$，故 $\operatorname{Var}(v^\top Sv)=(7/4)^2\cdot8=49/2$。这与先把一组数据压成单个方向、再求该方向样本方差的抽样波动完全一致。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 写
$$
X=A\begin{pmatrix}G\\H\end{pmatrix},
\qquad
A=\begin{pmatrix}1&0\\2&1\\0&3\\1&-1\end{pmatrix}.
$$
两个与每个观测都正交的向量是 $v=(-2,1,-1/3,0)^\top$ 与 $w=(-1,0,1/3,1)^\top$：直接代入知 $A^\top v=A^\top w=0$，并且它们线性独立。矩阵 $A$ 的两列线性独立（例如取第一、第三行已给出可逆二阶子矩阵），故 $\Sigma=AA^\top$ 的秩为 $2$。按式（4.3）与式（4.4），$n=2$ 时 $S$ 的秩几乎处处为 $1$，$n\ge3$ 时为 $2$。这两种秩都小于 $4$，故都不能用四维样本协方差的普通逆。这里的两个零方向是总体本身缺失的方向，不是多观察几次就能补上的噪声。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 对每组做定理 4.2 的正交分解，组散布 $(n_g-1)S_g$ 是该组 $n_g-1$ 个独立 $\mathcal N_p(0,\Sigma)$ 对比向量的外积和，且与该组均值独立。两组独立，所以合起来的全部对比向量仍相互独立，并独立于两个组均值的拼接。因此分子服从 $W_p(n_1+n_2-2,\Sigma)$，除以确定的 $n_1+n_2-2$ 后仍与两组均值独立。

记 $N=n_1+n_2$、$\bar X_\bullet=(n_1\bar X_1+n_2\bar X_2)/N$、$\Delta=\bar X_1-\bar X_2$。对第 $g$ 组，把 $X_{g,i}-\bar X_\bullet$ 拆成 $X_{g,i}-\bar X_g$ 与 $\bar X_g-\bar X_\bullet$。展开外积并在该组求和，两项交叉项为零，因为 $\sum_i(X_{g,i}-\bar X_g)=0$。余下该组的散布 $(n_g-1)S_g$ 和 $n_g(\bar X_g-\bar X_\bullet)(\bar X_g-\bar X_\bullet)^\top$。两组的均值差向量分别为 $(n_2/N)\Delta$ 与 $-(n_1/N)\Delta$，故总散布为
$$
(n_1-1)S_1+(n_2-1)S_2+\frac{n_1n_2}{N}\,\Delta\Delta^\top .
$$
组内散布舍掉了最后这项，而直接围绕所有数据的共同均值会保留它。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 两次同号时，两观测均等于各自均值，所以可能的 $(\bar X,S)$ 是 $(-1,0)$ 和 $(1,0)$，各以概率 $1/4$ 出现。两次异号时，均值为零，离差平方和为 $2$，分母 $n-1=1$，故 $(\bar X,S)=(0,2)$，概率 $1/2$。于是 $\mathbb ES=2\cdot1/2=1=\operatorname{Var}(X_1)$；同时 $\bar X S=0$ 恒成立且 $\mathbb E\bar X=0$，故交叉协方差为零。

但是
$$
\mathbb P(\bar X=0,S=2)=\tfrac12,\qquad
\mathbb P(\bar X=0)\mathbb P(S=2)=\tfrac14 .
$$
所以二者并不独立。这个样本依然满足式（4.2）的平方和代数恒等式；失效的是把正交变换后不相关的块判为独立的高斯步骤。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 写总体方差 $\sigma^2>0$。在 $\mu=\mu_0$ 下，定理 4.2 与式（4.4）给出
$$
Z=\frac{\sqrt n(\bar X-\mu_0)}{\sigma}\sim\mathcal N_1(0,1),
\qquad V=\frac{(n-1)S}{\sigma^2}\sim\chi^2_{n-1},
$$
且 $Z,V$ 独立。直接化简，
$$
\frac{\sqrt n(\bar X-\mu_0)}{\sqrt S}=\frac{Z}{\sqrt{V/(n-1)}}.
$$
右端按通常的正态与卡方构造就是 $n-1$ 自由度的 Student $t$ 随机变量；式（5.3）的 $T^2$ 是它的平方，因此服从 $F_{1,n-1}$，也与式（5.4）在 $p=1$ 的倍数 $1$ 一致。若用分母 $n$ 的矩阵 $S_{\rm av}=(n-1)S/n$，则 $n(\bar X-\mu_0)^2/S_{\rm av}$ 会变成正确 $T^2$ 的 $n/(n-1)$ 倍。直接沿用未改比例的临界值就没有同样的校准。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 原候选均值为零，所以变换后候选值为 $A\mu_0+b=(3,-1)^\top$，而 $\bar Y=A(1,1)^\top+b=(5,1)^\top$。两者之差为 $d_Y=(2,2)^\top$。样本协方差为
$$
S_Y=A\operatorname{diag}(2/3,8/3)A^\top
=\tfrac13\begin{pmatrix}10&16\\16&32\end{pmatrix},
\qquad
S_Y^{-1}=\tfrac3{64}\begin{pmatrix}32&-16\\-16&10\end{pmatrix}.
$$
逆矩阵直接相乘可核对。于是
$$
d_Y^\top S_Y^{-1}d_Y=\tfrac3{64}\cdot4(32-16-16+10)=\tfrac{15}{8},
\qquad T_Y^2=4\cdot\tfrac{15}8=\tfrac{15}2 .
$$
它等于变换前的值。若在新坐标里仍用零向量作候选，就不是换一种单位检验同一个假设了。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 矩阵 $S$ 的行列式为 $3$，故
$$
S^{-1}=\frac13\begin{pmatrix}1&-1\\-1&4\end{pmatrix},
\qquad S^{-1}\bar X=(1,-2)^\top .
$$
二次型 $\bar X^\top S^{-1}\bar X$ 等于 $4$，所以 $T^2=5\cdot4=20$，缩放值为 $\frac{5-2}{2(5-1)}\cdot20=15/2$，在原假设下用 $F_{2,3}$ 校准。按命题 5.5 的 Cauchy–Schwarz 等号条件，所有最大化方向恰为 $(1,-2)^\top$ 的非零倍数，而最大值为 $4$；例如直接代入此向量，分子为 $16$，分母为 $4$。

对 $v=(1,1)^\top$，$v^\top\bar X=1$、$v^\top S v=7$，而 $\kappa_\alpha=(8/3)f_{2,3;1-\alpha}$。因此该方向的区间是
$$
\left[\,1-\sqrt{\tfrac{56}{15}f_{2,3;1-\alpha}},\quad
1+\sqrt{\tfrac{56}{15}f_{2,3;1-\alpha}}\,\right].
$$
它是同一只置信椭球在给定方向上的区间，不是对该方向另做一次边际 $t$ 校准。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 五维观测的总体协方差正定且 $p=5$，但 $n-1=2$，故五维 $S$ 几乎处处秩为 $2$，没有普通逆。实际上对任何三个五维观测，三条中心化向量之和为零，样本散布的秩都不可能超过 $2$。

令 $A$ 为两行分别读取 $x_1$ 和 $x_3+x_5$ 的 $2\times5$ 矩阵。其行向量线性独立，故 $A^\top$ 单射。任取非零 $u\in\mathbb R^2$，有 $u^\top A\Sigma A^\top u=(A^\top u)^\top\Sigma(A^\top u)>0$，所以投影总体协方差正定。因 $A$ 是确定矩阵，投影观测仍独立同分布为 $\mathcal N_2(A\mu,A\Sigma A^\top)$。以二维样本计算式（5.3），现在 $n=3>2$，所以普通逆几乎处处存在；在相应二维均值的原假设下，$\tfrac14 T^2\sim F_{2,1}$。该检验只约束指定的两条对比。若用同一批观测临时挑选 $A$，就不能再把这些投影观测按一个预先给定的确定变换处理，独立性和原假设分布必须另外证明。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 按定义 5.1，$F_{2,1}$ 可由 $U/(2V)$ 构造。例题 5.6 给 $\mathbb P(U>x)=e^{-x/2}$；对给定 $V$，所以 $\mathbb P(U>2tV\mid V)=e^{-tV}$。写 $V=G^2$，其中 $G$ 为标准正态变量，则
$$
\mathbb P(F_{2,1}>t)
=\mathbb E[e^{-tG^2}]
=\frac1{\sqrt{2\pi}}\int_{\mathbb R} e^{-(t+1/2)g^2}\,dg
=(1+2t)^{-1/2},\qquad t\ge0 .
$$
末式用换元 $s=\sqrt{1+2t}\,g$ 和标准正态密度积分为 $1$ 得到。因为式（5.4）的缩放值为 $T^2/4$，$T^2$ 在原假设下的右尾为 $\mathbb P(T^2>x)=(1+x/2)^{-1/2}$（$x\ge0$）。令此概率等于 $\alpha$，得 $\kappa_\alpha=2(\alpha^{-2}-1)$。观测 $T^2=12$ 时，右尾概率为 $1/\sqrt7$。

</div>

<div data-mb-solution="ch05-ex06-answer" data-mb-for="ch05-ex06">

**练习 5.6 解。** 写 $\mu_0=(a,1-a,2)$ 表示支持内的候选。样本均值是 $(1/2,1/2,2)$，中心化观测都沿 $(1,-1,0)$，所以支持是由上述候选走遍的直线。将第一坐标记为 $W_i$，其样本方差为 $s_W^2=1/4$。对支持内的候选，在单位方向 $(1,-1,0)/\sqrt2$ 上，样本均值差为 $\sqrt2(1/2-a)$，方差为 $2s_W^2=1/2$，故
$$
T_E^2(a,1-a,2)=\frac{3(1/2-a)^2}{s_W^2}=12(1/2-a)^2.
$$
第一个候选的值为 $3/4$，式（5.8）的缩放系数为一，所以用 $F_{1,2}$ 比较。第二个候选只在零波动的第三坐标上改变，同一个伪逆二次型仍为 $3/4$，但由第三坐标恒等于二直接排除。反演得到
$$
\left\{(a,1-a,2):\ \left|a-\tfrac12\right|
\le \sqrt{f_{1,2;1-\alpha}/12}\right\}.
$$

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解**

两组各提供 $3,2$ 个组内自由度，因此 $\nu=5$，且
$$
S_{\rm p}=\frac15
\begin{pmatrix}8&1\\1&7\end{pmatrix},\qquad
S_{\rm p}^{-1}=\frac1{11}\begin{pmatrix}7&-1\\-1&8\end{pmatrix}.
$$
这里 $c=1/4+1/3=7/12$，$d=(2,-2)^\top$，故 $d^\top S_{\rm p}^{-1}d=68/11$，$T^2=(12/7)(68/11)=816/77$。定理 6.4 的缩放系数是 $(5-2+1)/(2\cdot5)=2/5$，得 $F$ 值 $1632/385$。所求精确右尾概率是 $\Pr(F_{2,4}\ge1632/385)$；分母自由度是 $4$，不是组内散布矩阵的自由度 $5$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解**

例 6.5 的 $d=(1,1)^\top$，所以对所给候选，$d-\delta_0=(0,2)^\top$。代入 $S_{\rm p}=\operatorname{diag}(4/3,2)$ 与 $c=5/6$，得到
$$
T^2=\frac65\frac{2^2}{2}=\frac{12}{5},\qquad
F=\frac13T^2=\frac45.
$$
自由度仍为 $(2,2)$，由右尾函数 $1/(1+t)$ 得概率 $5/9$。投影方向 $v=(1,-1)^\top$ 的区间中心是 $v^\top d=0$，且 $v^\top S_{\rm p}v=4/3+2=10/3$。故由定理 6.4，同时区间为
$$
\left[-\frac53\sqrt{\kappa_\alpha},\ \frac53\sqrt{\kappa_\alpha}\right].
$$
这个区间用的是同一个全向量置信椭球的临界值，不是为这条对比另选的一维临界值。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解**

记混合样本的总散布为 $W_{\rm all}$。由命题 6.2，$\mathbb E[\nu S_{\rm p}]=\nu\Sigma$，且 $\mathbb E[dd^\top]=c\Sigma+\delta\delta^\top$。对命题 6.3 取期望得到
$$
\mathbb E W_{\rm all}=(\nu+1)\Sigma+c^{-1}\delta\delta^\top
=(N-1)\Sigma+c^{-1}\delta\delta^\top.
$$
所以 $W_{\rm all}/(N-1)$ 在且仅在 $\delta=0$ 时无偏估计共同协方差。但即使此时，给定 $d$ 后其散布的条件期望仍为 $\nu\Sigma+c^{-1}dd^\top$，随 $d$ 而变，故它并不是定理 6.4 所需的独立随机尺子。

还可以直接看到分布不对：在 $\delta_0=0$ 时令 $w=c^{-1/2}d$、$A=\nu S_{\rm p}$。设 $u=w^\top A^{-1}w$。由于 $(A+ww^\top)A^{-1}w=(1+u)w$，误用混合散布所得统计量等于 $(N-1)u/(1+u)$，始终小于 $N-1$。原来的 Hotelling 统计量在原假设下是一个正倍数的 $F$ 变量，分布没有有限上端点。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解**

同一对中两项的方差各为 $4+1=5$，协方差是 $4-1=3$，不是零。每对的差值恰为 $D_i=X_i-Y_i=\delta+2E_i$，其方差为 $4$；各对相互独立，所以真实均值差方差为 $4/n$。若误当两份独立样本，按各方差相加会得到 $10/n$，遗漏了同对的协方差扣减。

令 $s_D^2=(n-1)^{-1}\sum_i(D_i-\bar D)^2$。在给出的正态差值模型下，应用第五章一维结论，成对统计量
$$
t=\frac{\sqrt n(\bar D-\delta_0)}{s_D}
$$
在 $\delta=\delta_0$ 时服从自由度 $n-1$ 的 $t$ 分布。自由度来自 $n$ 个差值，不是来自把两组分别中心化。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解**

命题 6.6 有 $\lambda=c^{-1}d_*^2$。在 $(3,9)$ 时 $c=4/9$，故 $\lambda=(9/4)d_*^2$；在 $(6,6)$ 时 $c=1/3$，故 $\lambda=3d_*^2$。一般在总数固定为 $12$ 时，
$$
c^{-1}=\frac{n_Xn_Y}{12}=\frac{36-(n_X-6)^2}{12}.
$$
因此在允许的整数分配中，最大值只在两组各为 $6$ 时达到。两种分配都有 $\nu=10$，故 $F$ 比值的分母自由度都是 $11-p$（要求 $p\le10$ 才满足定理的满秩条件）。分配改变的是均值差的精度，并未改变组内散布的总自由度。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解**

由例 7.4，法向量为 $\Sigma^{-1}\delta=(4/3,-2/3)^\top$，中点 $m=0$。命题 7.3 给出的偏好第 $1$ 类的条件变成
$$
\frac23(2x_1-x_2)+\log3>0.
$$
新边界为 $2x_1-x_2=-(3/2)\log3$。点 $(1,3)^\top$ 的分数差为 $\log3-2/3>0$，所以判为第 $1$ 类。这个严格不等式也可由 $\log3=\int_1^3 t^{-1}\,dt>2/3$ 验证。先验只改变仿射分数中的常数项，法向量仍由均值差和共同协方差决定。相比先验各半时的判断，这一点恰好被平移后的边界划到了另一类。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解**

两个类条件密度没有改变，只给例 7.5 的分数差再加上 $\log((1/4)/(3/4))=\log(1/3)$，得到
$$
g_1(x)-g_2(x)=\log(2/3)-\frac{3x^2}{8}<0
$$
对所有 $x$ 都成立。所以始终判为第 $2$ 类，误判且仅在真实组别为第 $1$ 类时出现，概率是 $1/4$。协方差不同使分数差含有二次项，但不保证这个二次函数有实根。在这里分数差的唯一最大值位于 $x=0$，且最大值仍为负，两个分组区域便没有实际的切换点。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解**

令 $L=\delta^\top\Sigma^{-1}(X-m)+a$，其中 $m=(\mu_1+\mu_2)/2$。两类中的方差都为
$\delta^\top\Sigma^{-1}\Sigma\Sigma^{-1}\delta=d^2$。第 $1$ 类的均值为 $a+d^2/2$，第 $2$ 类均值为 $a-d^2/2$，因为 $\mu_1-m=\delta/2$、$\mu_2-m=-\delta/2$。当 $L>0$ 判第 $1$ 类，否则判第 $2$ 类，且 $d>0$ 保证零点概率为零。所以
$$
\begin{aligned}
\Pr(\mathrm{err}\mid G=1)&=\Phi\left(-\frac d2-\frac ad\right),\\
\Pr(\mathrm{err}\mid G=2)&=\Phi\left(-\frac d2+\frac ad\right).
\end{aligned}
$$
总体误判率是 $\pi_1\Phi(-d/2-a/d)+\pi_2\Phi(-d/2+a/d)$。当先验相等，$a=0$，两类错误率相同，总体误判率就是 $\Phi(-d/2)$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解**

变换后第 $k$ 类的参数为 $\mu'_k=A\mu_k+b$ 与 $\Sigma'_k=A\Sigma_k A^\top$。对应观测距中心是 $A(x-\mu_k)$，新协方差的逆为 $(A^\top)^{-1}\Sigma_k^{-1}A^{-1}$，所以新的二次距离与原距离完全相同。另一方面
$$
\det\Sigma'_k=(\det A)^2\det\Sigma_k.
$$
因此每一类的新分数只比旧分数少 $\log|\det A|$，这个量不依赖 $k$；最大分数的组别集合不会改变，固定的并列处理也不变。若原来是共同协方差，变换后三类或多类的协方差仍共同；原来协方差不同，则其不同关系也由可逆性保留。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解**

三类各自的散布秩为 $\min(4,n_k-1)$，分别是 $1,2,2$，都小于 $4$，所以逐类协方差几乎处处不可逆。若确实共享正定的 $\Sigma$，合并散布由 $(2-1)+(3-1)+(3-1)=5$ 个独立的同协方差正态对比得到，按第四章命题 4.4 秩为 $\min(5,4)=4$，合并矩阵几乎处处可逆。

若真实协方差分别是 $\Sigma_1,\Sigma_2,\Sigma_3$，利用各组样本协方差的无偏性，合并矩阵的期望为
$$
\frac{\Sigma_1+2\Sigma_2+2\Sigma_3}{5}.
$$
这只是按组内自由度加权的混合矩阵。若原来的协方差不同，它不可能同时等于所有 $\Sigma_k$。矩阵可逆解决的是能否计算线性判别的问题，不是共同协方差假设是否正确的问题。

</div>


## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 标准差分别为三和二，普通相关为 $-3/(3\cdot2)=-1/2$。一维只能改变读数尺度和方向，所以典型相关是绝对值 $1/2$。可取 $a=1/3$、$b=-1/2$；两边方差都是一，且协方差 $(1/3)(-1/2)(-3)=1/2$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 第一侧逆平方根为 $\operatorname{diag}(1/2,1)$，第二侧为 $\operatorname{diag}(1,1/3)$，故白化矩阵 $\operatorname{diag}(1/2,1/3)$ 的两个奇异值就是这两数。正交方向 $e_1,e_2$ 对应系数分别 $(a_1,b_1)=(e_1/2,e_1)$ 和 $(a_2,b_2)=(e_2,e_2/3)$。若把第二个交叉协方差换成 $3/2$，白化矩阵变成 $I_2/2$，两奇异值并列；可以给两边同时应用任何一个二维正交基，首对向量不再只沿某个坐标方向。两个值本身仍确定。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 此处两侧无需再白化，由 (8.2)，条件均值是 $(3Y/5,0)^{\mathsf T}$，条件协方差为
$$
I_2-CC^{\mathsf T}=\operatorname{diag}(16/25,1).
$$
行列式为 $16/25$。整体方差缩小来自第一方向，第二方向没有和 $Y$ 配对，所以它的条件方差不变。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 新变量的方差是 $16,100$，交叉协方差为 $(-4)\cdot10\cdot(2/5)=-16$。所以新白化交叉矩阵是一阶矩阵 $[-16/(4\cdot10)]=[-2/5]$，本身改变了符号；唯一奇异值仍是 $2/5$。一般的不变性指奇异值列表，不指白化矩阵的每个元素，更不强迫投影方向的坐标保持原样。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 对称性给 $\mathbb EX=0,\ \mathbb EX^3=0$，而 $\mathbb E X^2=1/3,\ \mathbb E X^4=1/5$。故 $\operatorname{Var}(X)=1/3$，$\operatorname{Var}(Y)=1/5-(1/3)^2=4/45$，交叉协方差为零。事件 $|X|\le1/2$ 和 $Y\le1/4$ 完全相同，公共概率为 $1/2$，相交概率不是独立时的 $1/4$，所以二者不独立。零典型相关只排除了线性关联。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 中心化空间只有 $n-1=4$ 维，两侧各占三维。由维数公式，交叠维数至少 $3+3-4=2$，故至少两个典型相关为一。证明只用了这批矩阵的秩和中心化，条件中没有总体依赖关系；即使总体独立，只要所给列秩成立，满分仍出现。这并不能证明总体存在典型相关一。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 除以 $n=3$ 得 $\hat A=2/3,\ \hat B=8/3,\ \hat C=4/3$。普通相关是 $(4/3)/\sqrt{(2/3)(8/3)}=1$。加岭后，第一侧方差变为 $1$，第二侧变为 $3$，故岭得分为 $4/(3\sqrt3)<1$。任意非零标量系数对应的两条得分仍互相成比例，普通相关的绝对值保持一；小于一只来自 (9.2) 的额外分母惩罚。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** $\hat A=\begin{pmatrix}1&1\\1&1\end{pmatrix}$、$\hat B=1$、$\hat C=(1,1)^{\mathsf T}$。第一侧有一个零特征值，系数 $(1,-1)^{\mathsf T}$ 恰给零得分，故原 $\hat A^{-1/2}$ 不存在。$\hat C$ 沿 $\hat A$ 的特征值二方向，加入 $\lambda=1$ 后该方向的逆平方根为 $1/\sqrt3$；第二边则为 $1/\sqrt2$。于是 $M_{1,1}=(1,1)^{\mathsf T}/\sqrt6$，其唯一非零奇异值为 $1/\sqrt3$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 设最初的样本方差为 $\hat A,\hat B>0$，交叉协方差为 $\hat C$。乘 $c>0$ 后变成 $c^2\hat A,\hat B,c\hat C$，所以普通相关不变。若保持原惩罚，岭的最大值改为
$$
\frac{|c\hat C|}{\sqrt{(c^2\hat A+\lambda)(\hat B+\mu)}},
$$
通常随 $c$ 改变。若同时把第一惩罚换为 $c^2\lambda$，分母恰多出因子 $c$，便抵消分子的 $c$。这表明岭中携带坐标度量；若不改变度量，不能想当然地继承普通 CCA 的换单位不变性。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 由强大数定律，样本方差分别趋于一，样本交叉协方差趋于 $1/2$。带恒定惩罚的岭值趋于 $(1/2)/\sqrt{(1+1)(1+1)}=1/4$。命题 9.4 要求两个惩罚趋于零，才能让分母最终还原为普通总体方差；在这道题中，惩罚永远和两个方差同量级，因此极限是正则化后的总体值。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 对每个 $u$ 找一网点 $v$，则
$|u^{\mathsf T}Au|\le|v^{\mathsf T}Av|+2\delta\|A\|_{\rm op}$。
取所有单位 $u$ 的上确界并把第二项移到左边，得到
$$
\|A\|_{\rm op}\le\frac{1}{1-2\delta}\max_{v\in\mathcal N}|v^{\mathsf T}Av|.
$$
从球面上挑极大的两两距离 $>\delta$ 的点集，半径 $\delta/2$ 的各个开球不相交且包含在半径 $1+\delta/2$ 的球中。以总体积比除，点数不超过 $(1+2/\delta)^p$；极大性保证每个球面点距离某一网点不超过 $\delta$。这里缩小 $\delta$ 会使放大因子变小，却会增加需同时检查的方向。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 取 $s=\log(2/\eta)$，定理 10.2 的失败概率不超过 $\eta$。记 $m=p\log9+s$，由样本数假设有 $\sqrt{m/n}\le\epsilon/8,\ m/n\le\epsilon^2/64$，故误差右界不超过
$4\|\Sigma\|_{\rm op}(\epsilon/8+\epsilon^2/64)\le (9/16)\epsilon\|\Sigma\|_{\rm op}$。这已足以满足要求。它是由覆盖与并集界导出的充分条件，不说明较小样本必然不行；例如 $\Sigma=0$ 时样本矩阵恒等于零。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 已知零均值时，样本矩阵像空间包含在 $X_1,\ldots,X_n$ 张成的空间中，秩至多 $\min(p,n)$。换用样本均值，中心化向量满足 $\sum_i(X_i-\bar X)=0$，秩至多 $\min(p,n-1)$。因此分别在 $p>n$ 和 $p>n-1$ 时必存在单位零方向 $v$；用目标 $I_p$ 得 $\|(\widehat\Sigma-I_p)v\|_2=1$，故算子误差至少为一。分母换成 $n-1$ 不会改变秩。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 在 $\Sigma$ 的正交特征基上，若特征值为 $u\ge m$，则岭偏差的该项绝对值为
$|1/(u+\lambda)-1/u|=\lambda/[u(u+\lambda)]\le\lambda/[m(m+\lambda)]$。取最大值，再加上同一岭参数下的样本与总体逆差，得到
$$
\|(\widehat\Sigma+\lambda I)^{-1}-\Sigma^{-1}\|_{\rm op}
\le\frac{\|\widehat\Sigma-\Sigma\|_{\rm op}}{\lambda^2}
      +\frac{\lambda}{m(m+\lambda)} .
$$
第一项是取逆时的样本误差界，第二项在无限数据时也在，二者不应混淆。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 令 $Y$ 的各列是 $X_i-\mu$，并取正交矩阵 $Q$ 的第一列为 $n^{-1/2}\boldsymbol1$。$YQ$ 的每列是联合高斯向量，任意两列协方差为对应的 $Q$ 列内积乘 $\Sigma$，所以各列独立且均服从 $N_p(0,\Sigma)$。第一列为 $\sqrt n(\bar X-\mu)$。设后 $n-1$ 列为 $Z_2,\ldots,Z_n$，则
$$
\sum_i(X_i-\bar X)(X_i-\bar X)^{\mathsf T}
=Y\bigl(I-\boldsymbol1\boldsymbol1^{\mathsf T}/n\bigr)Y^{\mathsf T}
=\sum_{j=2}^n Z_jZ_j^{\mathsf T}.
$$
除以 $n-1$ 得所求分布，故第十章的界可用有效样本数 $n-1$。这里的独立性源自联合高斯，而非「任何正交变换都保独立」。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 向目标 $I_2$ 拉时，目标偏差为 $(1-1)^2+(3-1)^2=4$。样本本身的 $V=(4^2+10)/13=2$ 不因选目标而变，所以 $w_*=2/(2+4)=1/3$，风险为 $2\cdot4/(2+4)=4/3$。相比 $2I_2$，这个目标更远，理想权重从 $1/2$ 减小，而且可达风险从 $1$ 升至 $4/3$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 写 $m=\operatorname{tr}(\Sigma)/p$，则 $\Sigma-mI_p$ 的迹为零，故它与 $I_p$ 在 Frobenius 内积下正交。
$\|\tau I_p-\Sigma\|_F^2=p(\tau-m)^2+\|\Sigma-mI_p\|_F^2$，由此最小点为 $\tau=m$。若 $\Sigma=I_p$ 却取 $\tau=0$，则 $B=p$ 而 $V=p(p+1)/n$，故
$w_*=(p+1)/(n+p+1)<1$；只有改用正确目标 $I_p$ 时才可完全相信目标并得零风险。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 设 $U_1$ 为所有 $i<j$ 的 $\|X_i\|_2^2\|X_j\|_2^2$ 的平均，$U_2$ 为所有 $i<j$ 的 $(X_i^{\mathsf T}X_j)^2$ 的平均。由本章两种配对期望，$(U_1+U_2)/n$ 无偏估计 $V$。展开 $\|T-\Sigma\|_F^2$，再用 $\mathbb E\widehat\Sigma=\Sigma$，得到无偏估计
$\|T\|_F^2-2\operatorname{tr}(T\widehat\Sigma)+U_2$。不同配对通常不能当作独立。以一维标准正态为例，配对 $(1,2)$ 和 $(1,3)$ 都用到了 $X_1^2$；两者的配对乘积协方差为 $\operatorname{Var}(X_1^2)(\mathbb E X_2^2)^2=2$。无偏性只需要每个期望正确，并没有给出配对平均的方差。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 加上单位阵倍数不改变特征向量，故最小特征值为 $(1-w)a+w\tau\ge w\tau>0$，最大特征值为 $(1-w)b+w\tau$。它们的商对 $w$ 的导数为
$$
\frac{\tau(a-b)}{[(1-w)a+w\tau]^2},
$$
在 $0<w<1$ 非正，且 $a<b$ 时严格负。若 $a=b$，收缩前后都是球形，谱条件数恒为 $1$；若 $a=0<b$，$w=0$ 的样本矩阵不可逆，但任意 $w>0$ 后条件数都有限。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 两个验证分数之差为 $(3-v)^2-(1-v)^2=8-4v$。所以 $v<2$ 时选 $1$，$v>2$ 时选 $3$，$v=2$ 时相同。验证样本独立且 $\mathbb E_{\rm v}v=1.5$，差的条件期望为 $8-4(1.5)=2$，对照真实平方误差也有 $(3-1.5)^2-(1-1.5)^2=2$。但对有限个高斯验证样本，其平方平均仍可能超过 $2$，单次验证会排出相反名次；这一事实不影响分数差的期望等式。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 扰动后的对角元素为 $4-e,2+e$。当 $e=0.9$，它们为 $3.1,2.9$，首轴仍是 $e_1$，投影距离为零。当 $e=1.1$，它们为 $2.9,3.1$，首轴是 $e_2$，距离为 $1$。两种误差都小于总体间隔 $\delta=2$，中间 $e=1$ 时却恰好并列，任一方向都能取为首轴。这是估计前后两个特征值分别移动，总间隔可能缩小到原间隔减去两倍误差的例子。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 第一个方向不变，第二个方向在补空间中的长度是 $\sin\theta$。故算子距离为 $\sin\theta$、Frobenius 距离平方为 $2\sin^2\theta$。原保留方差为 $5+4$，新保留方差为 $5+4\cos^2\theta+\sin^2\theta$，重构损失为 $3\sin^2\theta$。由于 $\delta=4-1=3$ 且 $c=\sin^2\theta$，下界总取等。上界为 $4c$，只有 $\theta=0$ 时也取等。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 估计最优性给 $L\le\operatorname{tr}(E(\widehat P-P))$，于是 $L\le\|E\|_F\sqrt{2c}$。又 $L\ge\delta c$，若 $c>0$，除去 $\sqrt c$ 得 $\sqrt c\le\sqrt2\|E\|_F/\delta$；带回即得 $2\|E\|_F^2/\delta$。若 $c=0$，$L=0$，无须相除。秩一时 $\|E\|_F=\|E\|_{\rm op}$，本题常数 $2$ 比章中的 $4k$ 更小。一般满秩误差会贡献许多 Frobenius 项，因此不能单凭系数 $2$ 和 $4k$ 决定哪个界好。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 在 $E_+$ 下首轴为 $e_1$，在 $E_-$ 下为 $e_2$，夹角 $\pi/2$，算子投影距离 $1$。但两种情形的前两轴空间都恰是 $\operatorname{span}(e_1,e_2)$，距离 $0$。$k=1$ 时原间隔是 $9-9=0$，原来就不存在唯一的首轴；$k=2$ 时截断间隔为 $9-3=6$，并列只在保留空间内部，不会造成空间不唯一。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 取 $s=\log40$，令 $u=(2\log9+\log40)/n$。第十章的定理给失败概率至多 $2e^{-s}=0.05$，并在好事件上给 $\epsilon\le16(\sqrt u+u)$。要让 $\epsilon/(2-\epsilon)\le1/4$，只需 $\epsilon\le2/5$。若 $u\le 1/6400$，则 $16(\sqrt u+u)\le32\sqrt u\le2/5$，并满足定理 12.2 的小间隔条件。因而 $n\ge\lceil6400(2\log9+\log40)\rceil$ 足够，例如 $52000$ 次。这里给的是用粗网界认证的充分样本量，不是任何算法估计主轴所必需的样本量。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解答。** 若 $k=1$，两项分别为 $9\cdot4/(9-4)^2=36/25$ 和 $9\cdot1/(9-1)^2=9/64$。第一条轴往第二条轴倾斜的坐标比往第三条轴倾斜的坐标波动大。若 $k=2$，跨块项为第一条对第三条的 $9/64$ 和第二条对第三条的 $4/(4-1)^2=4/9$。两种截断中保留块内部的误差坐标并不完全一样，不能用同一张方差表。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解答。** 两个特征值为 $\lambda_\pm=(5\pm\sqrt{9+4e^2})/2$，最大特征值的投影为 $(\widehat A-\lambda_-I)/(\lambda_+-\lambda_-)$，这个式子在两条特征轴上分别取 $1$ 和 $0$。因此 $(\widehat P-P)_{21}=e/\sqrt{9+4e^2}=e/3+O(e^3)$，引理给的一阶项正是 $e/3$。对角差为 $\pm(1-3/\sqrt{9+4e^2})/2$，第一项取负，第二项取正。这两项都是 $O(e^2)$，并且除以 $e^2$ 后分别趋向 $-1/9$ 和 $1/9$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解答。** 两坐标均值为零，平方期望分别为 $8/2=4$ 和 $2/2=1$，同次观测的坐标积恒为零，故 $\Sigma=\operatorname{diag}(4,1)$。样本协方差的跨块元素是 $-n\bar X_1\bar X_2/(n-1)$，两样本均值都为 $O_{\Pr}(n^{-1/2})$，乘积为 $O_{\Pr}(n^{-1})$。其他样本元素的整体误差为 $O_{\Pr}(n^{-1/2})$，所以引理 13.1 的余项也为 $O_{\Pr}(n^{-1})$，两项同时乘 $\sqrt n$ 都趋于零。若照抄高斯公式，则误报 $4/(4-1)^2=4/9$。这两种总体协方差一样，但单次外积的方差不同。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解答。** 第三坐标与前两个坐标分别给 $3\cdot1/(3-1)^2=3/4$；第四坐标为零方差，高斯样本投影到该方向恒等于均值，中心化后就恒为零，因而相应两个跨块项都没有随机误差。定理 13.2 给极限 $2(3/4)(G_1^2+G_2^2)=(3/2)\chi^2_2$。在前两根轴组成的平面内换基，只会旋转两个独立同方差的正态坐标，不改平方和。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解答。** 第一次 $\widehat v=4/9$，代入得半径 $\arcsin(1.96\cdot2/30)\approx7.51^\circ$。第二次 $\widehat v=4\cdot3.5/0.5^2=56$，正弦尺度的半径 $1.96\sqrt{56/100}$ 大于 $1$，截断后为 $\pi/2$，即报告所有无向直线。小间隔放大了方向不确定性；这个例子还说明，置信区域公式即使给得出来，也可能对眼前样本没有约束。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**14.1** 直接求 $\det K=8$，余子式给 $\Sigma_{13}=1/8$，所以两端站点边际相关不为零。给定站点 $2$ 后，端点的条件精度是对角矩阵 $\operatorname{diag}(2,2)$，条件协方差也是对角的，非对角元为零。另给定站点 $3$ 时，前两站的偏相关为 $-K_{12}/\sqrt{K_{11}K_{22}}=1/\sqrt 6$。这是与端点条件相关不同的一对。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**14.2** 前两个顺序主子式是 $1,1$，全行列式为 $1-1/4-1/4=1/2$，故严格正定。边际协方差为零且方差都为一，故边际相关为零。给定 $X_3$ 后，减去列向量 $(1/2,1/2)^\top$ 和其转置的外积，条件协方差矩阵变为 $\bigl(\begin{smallmatrix}3/4&-1/4\\-1/4&3/4\end{smallmatrix}\bigr)$。条件相关是 $-1/3$，可见从同一读数扣除预测后，原本零相关的误差反而相关。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**14.3** $K$ 实对称且正对角严格占优，因而正定。只留 $X_1$ 未知时，条件方差 $1/K_{11}=1/4$，条件平均为 $-(K_{12}x_2+K_{13}x_3)/K_{11}=-x_2/2+x_3/4$，条件分布是具有这些参数的一元正态。$K_{23}=0$，所以给定 $X_1$ 的二维条件高斯密度可因式分解，$X_2,X_3$ 条件独立。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**14.4** 设 $D=\operatorname{diag}(a_i)$，则 $\Sigma_Y=D\Sigma_XD$，$K_Y=D^{-1}K_XD^{-1}$；平移不改变协方差。每个元素变为 $K_{ij}/(a_i a_j)$，零的位置不变。全偏相关的分母变为原来的 $1/|a_i a_j|$，故带上因子 $\operatorname{sgn}(a_i a_j)$：正比例换单位没有影响，两变量中只有一个反号时相关反号，两者都反号时不变。其他坐标的非零单位变换也不影响这对相关。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**14.5** 完整矩阵正对角严格占优，故可定义严格非退化高斯。给定中心值 $x_1$ 后，三叶条件精度为 $2I_3$，条件均值向量是 $(x_1/2,x_1/2,x_1/2)$；三片叶条件独立。求中心的边际方差时，以叶块做 Schur 补，得到边际精度 $4-3/2=5/2$，所以 $\operatorname{Var}(X_1)=2/5$。两片叶的条件协方差为零，边际协方差却为 $\operatorname{Cov}(X_1/2,X_1/2)=(2/5)/4=1/10$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1** 沿路径依次乘，$\rho_{13}=(1/2)(-2/5)=-1/5$，$\rho_{24}=(-2/5)(3/4)=-3/10$，$\rho_{14}=(1/2)(-2/5)(3/4)=-3/20$。各边因子为 $1-1/4=3/4$、$1-4/25=21/25$、$1-9/16=7/16$，各节点方差的积为一，所以 $\det\Sigma=(3/4)(21/25)(7/16)=441/1600$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2** 两条边从节点 $2$ 指向 $1,3$，斜率为 $b_1=3/9=1/3,b_3=(-3/2)/9=-1/6$。条件方差 $\tau_1^2=4-3^2/9=3$、$\tau_3^2=1-(3/2)^2/9=3/4$。两个误差独立，所以 $\Sigma_{13}=b_1b_3v_2=-1/2$。在精度二次型中，$(x_1-b_1x_2)^2/\tau_1^2$ 贡献 $K_{12}=-b_1/\tau_1^2=-1/9$；另一平方贡献 $K_{23}=-b_3/\tau_3^2=2/9$；没有 $x_1x_3$ 项，故 $K_{13}=0$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3** 每份观测的第一、三坐标相等，样本二阶矩阵有零方向 $(1,0,-1)$，不可逆。节点的样本方差都为 $1/2$，而两条边的样本协方差都为零，故各边二元块为 $(1/2)I_2$，严格正定。两条拟合回归的斜率均为零，路径乘积补出的非边协方差也为零，故唯一拟合为 $\widehat\Sigma=(1/2)I_3$。它并没有强制拟合非边样本协方差 $s_{13}=1/2$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4** 已知均值零时，对数似然除常数外是 $\frac n2(\log\det K-\operatorname{tr}(KS))$。两个样本的差只在 $S_{13},S_{31}$，而模型内的 $K_{13}=K_{31}=0$，因此所有候选 $K$ 的对数似然完全相同。两条拟合边的相关都为 $1/2$，各节点方差为 $1$，所以 $\widehat\Sigma_{13}=1/4$，不是任一个输入非边值。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5** 取根方差 $\tau_1^2=1$，边斜率 $b_2=2$，条件方差 $t=\tau_2^2>0$。对应协方差为 $\bigl(\begin{smallmatrix}1&2\\2&4+t\end{smallmatrix}\bigr)$，行列式 $t>0$。两份观测的边回归残差都为零，边似然是 $(2\pi t)^{-1}$，根的似然是正常的固定正数，故 $t\downarrow0$ 时似然趋于无穷。失败条件是边的样本二元块奇异，回归残差均方 $q=0$，不能使用正的极大似然方差 $t=q$。

</div>

## 第十六章　几台仪表一起波动，能否找出同一个看不见的原因

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1** $\ell_1^2=(1\cdot2)/2=1$，取正根得 $\ell_1=1$。用锚行得 $\ell_2=1,\ell_3=2$，剩余非对角元也满足 $\ell_2\ell_3=2$。扣掉对角上的载荷平方，特有方差为 $(4-1,3-1,5-4)=(3,2,1)$，全为正。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2** 对任意 $0.4<t<1$，取载荷 $(t,0.4/t,0)$ 与特有方差 $(1-t^2,1-(0.4/t)^2,2)$。这些方差都严格为正，非对角项只有第一个和第二个载荷的乘积 $0.4$，故产生同一张协方差表。改变正的 $t$ 会改变第一项的绝对大小，不是同时换号能够做到的。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3** 矩阵可写成 $1.1 I-0.1\mathbf1\mathbf1^{\mathsf T}$，在 $\mathbf1$ 方向特征值为 $0.7$，在正交补为 $1.1$，所以正定。任意四点乘积都是 $0.01$；但任意非零三点组的公式 (16.1) 会给 $\ell_i^2=(-0.1)(-0.1)/(-0.1)=-0.1$，没有实数解。正定性与四点等式都不足以取代平方的符号检查。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4** 顺序主子式分别为 $1$、$1-0.6^2=0.64$、$1+2(0.6)^2(0.1)-2(0.6)^2-(0.1)^2=0.342$，全正，故矩阵正定。公式给 $\ell_1^2=0.6^2/0.1=18/5$，取正根 $\ell_1=3\sqrt{10}/5$，其余两项均为 $1/\sqrt{10}$。载荷乘积虽然重现了非对角元，但 $\psi_1=1-18/5=-13/5<0$ 是不合法的误差方差；换全体载荷的符号也不会改变这个问题。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5** 每行右乘 $O$ 把 $(a,b)$ 变为 $(b,-a)$，所以新行是 $(0,-1),(2,0),(1,-1)$。各行内积在正交变换下不变，共同协方差同为
$$
\begin{pmatrix}1&0&1\\0&4&2\\1&2&2\end{pmatrix}.
$$
写成矩阵即 $(\Lambda O)(\Lambda O)^{\mathsf T}=\Lambda OO^{\mathsf T}\Lambda^{\mathsf T}=\Lambda\Lambda^{\mathsf T}$。

</div>

## 第十七章　因子没有测到，怎样在拟合中把它的波动算进去

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1** $1+\Lambda^{\mathsf T}\Psi^{-1}\Lambda=1+1+4/2=4$，所以条件方差 $V=1/4$。$\Lambda^{\mathsf T}\Psi^{-1}y=1\cdot2+(2/2)(-1)=1$，得到 $m=1/4$，条件二阶矩为 $V+m^2=1/4+1/16=5/16$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2** 只保留首行时，$V_o=(1+1^2/1)^{-1}=1/2$，$m_o=(1/2)\cdot2=1$。遗漏的第二个读数等于 $2F$ 加独立的方差二误差，所以条件均值为二，条件方差为 $4V_o+2=4$。若只代入因子均值，则会误把第二个读数的条件方差当成二。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3** E 步得 $V=1/2$，两个因子条件均值为 $1/2,-1/2$，二阶矩均为 $3/4$。所以 $\sum_i y_i m_i=1$、$\sum_i S_i=3/2$，新载荷 $2/3$。每个观测的期望平方剩余为 $1-2(2/3)(1/2)+(2/3)^2(3/4)=2/3$，故新误差方差 $2/3$。观测方差由二变成 $4/9+2/3=10/9$。这两条观测的平均平方是一，而方差为 $s$ 的零均值高斯对数似然（略常数）为 $-\log s-1/s$，在 $s>1$ 时严格随 $s$ 下降。因此从二走到 $10/9$ 使似然严格提高。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4** 该行读数全零，故 $\sum_i y_{ij}m_i=0$，剩余平方和变为 $\lambda_j^{\mathsf T}(\sum_i S_i)\lambda_j$。正定性使零向量是唯一最优载荷，且 $R_j=0$。再优化 $\psi_j$ 时只剩 $-\tfrac n2\log\psi_j$，当 $\psi_j\downarrow0$ 时无界增大；所以在严格正的参数区域没有取得极大的误差方差。把 $\psi_j$ 改成零也不是原模型中的一步可行更新。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5** 新精度矩阵是 $I+O^{\mathsf T}\Lambda^{\mathsf T}\Psi^{-1}\Lambda O=O^{\mathsf T}V^{-1}O$，所以 $V'=O^{\mathsf T}VO$。由条件均值公式，$m'=V'O^{\mathsf T}\Lambda^{\mathsf T}\Psi^{-1}y=O^{\mathsf T}m$。于是 $(\Lambda O)m'=\Lambda OO^{\mathsf T}m=\Lambda m$。变化的是因子坐标表，不是观测尺度上所预测的共同信号。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 解答。** 总数 $N=14$，组数 $g=3$，所以 $\nu=11,q=2$。由 (18.2)，三个独立因子参数分别为 $(11/2,1),(5,1),(9/2,1)$。$H$ 是秩至多二的三阶矩阵，在原假设下几乎必为秩二，故不正定；然而 $\nu\ge p$ 使 $E$ 正定，$E+H$ 也正定，行列式比和 Beta 推导都有效。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解答。** $p=1$ 时只有一个因子，$\Lambda\sim\operatorname{Beta}(\nu/2,q/2)$。由独立卡方比写成 $\Lambda=U/(U+V)$，$U\sim\chi^2_\nu,V\sim\chi^2_q$，可见 $\frac{\nu}{q}(1/\Lambda-1)= (V/q)/(U/\nu)\sim F_{q,\nu}$，就是组间均方除以组内均方。该变换随 $\Lambda$ 减小而增大，所以用 $\Lambda$ 的低尾或 $F$ 的高尾拒绝，结果一致。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 解答。** 三组均值为 $(0,0),(1,1),(2,0)$，总体样本均值为 $(1,1/3)$。第一组残差沿第一坐标给平方和 $2$，其余两个组残差沿第二坐标各给 $2$，故 $E=\operatorname{diag}(2,4)$。三组均值偏移是 $(-1,-1/3),(0,2/3),(1,-1/3)$，分别乘组大小二计算外积和，交叉项相消，$H=\operatorname{diag}(4,4/3)$。$E+H=\operatorname{diag}(6,16/3)$，故 $\Lambda=8/32=1/4$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 解答。** 共同平移既不改变组内残差，也不改变组均值相对总均值的偏移。若响应按行右乘可逆矩阵 $B$，散布改为 $B^\mathsf T E B$、$B^\mathsf T H B$。分子和分母的行列式各乘 $(\det B)^2$，故比值不变。这也说明白化是计算分布的方便坐标，而非给检验偷偷选了另一把量尺。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 解答。** $\nu=7-3=4$，所以五响应的 $E$ 只有四个独立的高斯残差方向，几乎必为秩四。总中心化投影有 $N-1=6$ 个行方向，其对应的 $6\times5$ 高斯矩阵即使有均值漂移也对全体矩阵空间有密度，因此几乎必列满秩，$E+H$ 秩五。形式上行列式分子为零、分母正，给恒为零的退化比值，不是 (18.2) 的分布；后者要求每一 Beta 第一参数为正，等价于 $\nu\ge p$。似然比较中自由组均值模型的满维正定协方差也不能按本章公式拟合。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** $E^{-1/2}HE^{-1/2}=\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)$，根为 $2,0$。取白化方向 $(1,1)^\mathsf T/\sqrt2$，原 $E$ 量尺的方向是 $v=(1/2,1/4)^\mathsf T$，并有 $v^\mathsf TEv=1$。四种摘要依次为 $\Lambda=1/3$、Pillai $2/3$、Hotelling–Lawley $2$、Roy $2$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解答。** 第一试验的 Wilks 比为 $1/16$、Pillai 为 $3/2$，第二试验相应为 $1/7,6/7$；因 Wilks 小和 Pillai 大分别意味着摘要更极端，这两种摘要都将第一份排前。Hotelling–Lawley 都是 $6$，打平。Roy 分别为 $3,6$，偏向第二份。这里只是观测摘要的排序；若样本量、组数和响应维数不同，零分布也变化，即使这些量都固定也要对所选统计量在其自身的零分布上求尾概率。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** 此时 $\nu-p+1=9$，由 (19.3)，$\Lambda\sim\operatorname{Beta}(9/2,3/2)$，且 $\frac93(1-\Lambda)/\Lambda\sim F_{3,9}$。观测 $\Lambda=1/4$ 时 $(1-\Lambda)/\Lambda=3$，换到 $F$ 刻度为 $9$；求显著性时比较 $F_{3,9}$ 的上尾。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** 特征根由 $\det(H-\lambda E)=0$ 给出（因 $E$ 正定，等价于白化矩阵的特征方程）。换坐标后 $\det(H'-\lambda E')=(\det B)^2\det(H-\lambda E)$，故根与重数不变。若旧方向满足 $Hv=\lambda Ev$，令 $v'=B^{-1}v$，则 $H'v'=B^\mathsf T Hv=\lambda B^\mathsf T Ev=\lambda E'v'$，且 $v'^\mathsf T E'v'=v^\mathsf T Ev$，保留方向归一化。对每条变换后的记录，$Y'v'=YBv'=Yv$，故实际投影同一个数。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解答。** 响应一维时，$E,H$ 都只是非负数（$E>0$），唯一根为 $\lambda=H/E$。Wilks 等于 $(1+\lambda)^{-1}$ 严格递减，Pillai 等于 $\lambda/(1+\lambda)$ 递增，Hotelling–Lawley 与 Roy 都等于 $\lambda$，所以向拒绝端排序完全相同。与第十八章的一维方差分析一致，$F=(H/q)/(E/\nu)=(\nu/q)\lambda$，在原假设下服从 $F_{q,\nu}$。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** 估计均值后 $m=10$，$\lambda_1(C)\sim\operatorname{Beta}(3/2,7/2)$，而 $(7/3)\lambda_1/(1-\lambda_1)\sim F_{3,7}$。已知均值为零、数据不再扣样本均值时有 $m=11$，于是分别是 $\operatorname{Beta}(3/2,4)$ 和 $(8/3)\lambda_1/(1-\lambda_1)\sim F_{3,8}$。预测的三个方向不变，只多一个残差自由度。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** $m=7$，$p+q-m=2$，所以有两个根等于一，另有 $q-p=1$ 个根等于零；剩余两个根在 $(0,1)$。因此 $\Lambda_{\mathrm{CCA}}=0$。这里 $m-p=3<q=5$，$B$ 奇异，低尾统计量没有 (20.3) 的非退化零分布，不能用该式得出显著相关。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** $m-p=9$，参数依次为 $(9/2,3/2)$ 和 $(4,3/2)$，均值乘积 $(9/12)(8/11)=6/11$。交换后 $p=2,q=3,m-p=10$，三个因子参数为 $(5,1),(9/2,1),(4,1)$，均值乘积 $(10/12)(9/11)(8/10)=6/11$。两个矩阵表达的非零典型相关根相同，多写的零根给 (20.2) 乘一，故整个分布也相同。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 给 $X$ 右乘可逆矩阵不改变其列空间，因此 $P_X$ 不变。若给 $Y$ 右乘可逆矩阵 $L$，则 $B,S$ 分别变成 $L^\mathsf TBL,L^\mathsf TSL$，行列式比中的共同因子 $\det(L)^2$ 消去。这个不变性只允许改变坐标；条件在 $X$ 的列空间后，非高斯的 $Y$ 不一定左正交不变，投影和残差也不一定独立，不能凭坐标不变性直接推出精确零分布。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 固定维数时 $\operatorname{tr}(mC)\Rightarrow\chi^2_{pq}$，所以该极限本身的均值为 $pq$、方差为 $2pq$。若 $p+q>m$，有确定的一根，$-\log(1-\lambda_j)$ 在该根上发散，原展开失去基础。若维数与样本同比增长，即使没有根为一，也不能从固定维数的大数律推出 $S/m$ 在算子范数下趋于单位阵，或 $C$ 的范数为 $O_{\mathbb P}(m^{-1})$，因而必须重新分析整个谱和对数的累积误差。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** $W_{11}=r_{11}^2,\ W_{12}=r_{11}r_{12},\ W_{22}=r_{12}^2+r_{22}^2$。用顺序 $(r_{11},r_{12},r_{22})$ 求导，Jacobian 矩阵下三角、对角元 $2r_{11},r_{11},2r_{22}$，故绝对行列式 $4r_{11}^2r_{22}$，等于 $2^q\prod_jr_{jj}^{q-j+1}$ 在 $q=2$ 时的值。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** $q=1$ 时两个密度指数是 $a=p/2-1,\ b=\nu/2-1$，所以 $\lambda_1\sim\operatorname{Beta}(p/2,\nu/2)$。一维下 $A\sim\chi^2_p,B\sim\chi^2_\nu$ 独立，同尺度的两个 Gamma 之比 $A/(A+B)$ 也给这个 Beta 分布。由变量变换 $u\mapsto1-u$，$\Lambda_{\mathrm{CCA}}$ 的参数交换为 $(\nu/2,p/2)$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 令 $v=\lambda_2$、$g=\lambda_1-\lambda_2$，Jacobian 为一，支撑为 $0<g<1,\ 0<v<1-g$。所以间隙密度是 $\int_0^{1-g}6g\,dv=6g(1-g)$，积分给 $\Pr(G\le\varepsilon)=3\varepsilon^2-2\varepsilon^3$。小间隙概率是 $\varepsilon^2$ 级，不是 $\varepsilon$ 级；额外的一幂来自有序密度里的根差因子。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** $p=\nu$ 时，$A,B$ 独立同分布，交换它们不改变 $S$，并把 $S^{-1/2}AS^{-1/2}$ 变成 $S^{-1/2}BS^{-1/2}=I-C$。因此降序根 $(\lambda_1,\ldots,\lambda_q)$ 与 $(1-\lambda_q,\ldots,1-\lambda_1)$ 同分布。对迹取期望，$\mathbb E\operatorname{tr}(C)=q-\mathbb E\operatorname{tr}(C)$，所以等于 $q/2$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 指数为 $a=(4-2-1)/2=1/2$、$b=(2-2-1)/2=-1/2$。较大根固定在内部时，根差与其余因子都有正的有限极限，较小根靠近零的幂次是 $\lambda_2^{1/2}$。较小根固定时，靠近一的主要奇性是 $(1-\lambda_1)^{-1/2}$，在该端点可积。对应残差的 $B$ 只有 $\nu=2=q$ 个自由度，刚好能几乎必然正定；$A$ 还有更多行。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

条件第二均值是 $-1+(2/4)(5-1)=1$，条件第二方差是 $3-2^2/4=2$。整行条件均值为 $(5,1)^\top$，条件二阶矩为
$$
\begin{pmatrix}25&5\\5&1\end{pmatrix}
+\begin{pmatrix}0&0\\0&2\end{pmatrix}
=\begin{pmatrix}25&5\\5&3\end{pmatrix}.
$$
用补后的一行 $(5,1)$ 直接算外积，只会给右下元一，漏掉二的条件方差。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

旧模型两坐标独立，补后的条件均值为 $(2,0)^\top,(0,4)^\top$，条件协方差分别为 $\operatorname{diag}(0,1)$ 与 $\operatorname{diag}(1,0)$。新均值为 $(1,2)^\top$，两个中心偏差正负相反，给同一个外积 $\left(\begin{smallmatrix}1&-2\\-2&4\end{smallmatrix}\right)$。加平均条件协方差 $I/2$，得到
$$
\Sigma_{\rm new}=\begin{pmatrix}3/2&-2\\-2&9/2\end{pmatrix}.
$$
首对角元正、行列式 $11/4>0$，所以正定。但观察似然只见两个单列边际，更新中负的非对角元来自填补后的中心差，不能证明原总体的非对角为负或非零。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

均值是 $(1,1)^\top$，$S=(2/3)\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)$，秩一；对 $(1,1)^\top$ 的单位方向特征值 $4/3$，垂直方向为零。保留均值，在这两个正交方向分别设协方差特征值 $4/3$ 与 $\epsilon>0$。则 $\operatorname{tr}(\Sigma_\epsilon^{-1}S)=1$ 不变，$|\Sigma_\epsilon|=(4/3)\epsilon\to0$，所以观测对数似然里的 $-(3/2)\log|\Sigma_\epsilon|$ 无界增大。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

两个模式都看见第一坐标，其概率分别是 $a(X_1)$ 与 $1-a(X_1)$，都只依赖本模式实际读取的坐标，所以能从各自的积分中提出。基准正态第一坐标正、负各占一半；完整且为正的概率是 $(1/2)(3/4)=3/8$，完整的总概率是 $(1/2)(3/4)+(1/2)(1/4)=1/2$，故完整行中为正的概率是 $3/4$。可忽略似然中的模式因子不等于完整行没有筛选偏差。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

设第二均值从 $m$ 改为 $m+d$。旧条件下每个缺失的第二坐标为 $N(m,1)$，因此 $Q$ 的变化为 $-nd^2/2$，因为条件平方残差均值从一增到 $1+d^2$。每一行新旧条件正态的 KL 为 $d^2/2$，总和正好抵消，观测似然不变。但 EM 极大化的是 $Q$，最优取 $d=0$；观察不到该方向并不意味着迭代能替它选择一个数据支持的值。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

$ab=3/10$，$(1-a^2)(1-b^2)=(16/25)(3/4)=12/25$，故
$$
3/10-2\sqrt3/5<r_{13}<3/10+2\sqrt3/5.
$$
端点的 Schur 补行列式为零，所以不能算入正定范围。这个区间里的 $r_{13}$ 不出现在任何被观察的二维边际协方差中，因此变化不改观测似然。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

完整行的对数密度含 $-\frac12\log(1-\rho^2)-(x_1^2-2\rho x_1x_2+x_2^2)/[2(1-\rho^2)]$，在零处的导数是 $x_1x_2$。在 $\rho=0$ 两独立标准正态使该得分均值为零、方差为一。只观察第一坐标时，边际 $N(0,1)$ 不依赖 $\rho$，得分为零。因模式与数据独立，每行的期望观测信息（得分平方均值）是 $r\cdot1+(1-r)\cdot0=r$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

迭代为 $\mu_{\rm new}=(9+7\mu_{\rm old})/10$。初值零得到 $\mu_1=0.9,\mu_2=1.53$；固定点方程给 $\mu_*=3$。减去固定点得到 $\mu_{\rm new}-3=0.7(\mu_{\rm old}-3)$，故每轮的误差比例是 $7/10$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

若 $I_{\rm obs}v=0$，(23.1) 给 $I_{\rm mis}v=I_{\rm com}v$，于是 $I_{\rm com}^{-1}I_{\rm mis}v=v$，这条方向的导数特征值为一。上一章第五题在第二均值方向的完整负 Hessian 为 $n$，旧参数下缺失的条件得分是 $X_2-m$，方差为一，总缺失信息也为 $n$；故观察信息为零，迭代对这个参数直接是恒等映射。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

此时中心为 $ab=0.81$、半宽为 $\sqrt{0.19^2}=0.19$，正定区间是 $(0.62,1)$。填零不正定，可以填 $0.81$，也可以填如 $0.75$ 的其他区间内部值。所有这些不同的正定矩阵给出一模一样的两种可见二元边际；求解精度提高也无法凭空获得第三成对相关的资料。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

若 $W_{12}=w$，对偶目标为 $\log(1-w^2)$，故选择区间 $[s-\lambda,s+\lambda]$ 中最靠近零的点。它等于 $\operatorname{sign}(s)(|s|-\lambda)_+$，因 $|s|\le1$ 且 $\lambda>0$，其绝对值严格小于一（$x_+=\max(x,0)$）。逆矩阵的非对角项为 $-w/(1-w^2)$，非零时符号与 $s$ 相反。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

此时 $s=1$，上一题给 $w=3/4$，所以 $\widehat\Theta$ 的对角为 $16/7$、非对角为 $-12/7$。若 $\lambda=0$，可令 $\Theta$ 在零空间方向 $(1,-1)$ 上的本征值趋于无穷、另一方向固定为一。$\operatorname{tr}(S\Theta)$ 不变但 $-\log\det\Theta\to-\infty$，因此不存在有限最优解。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

$S$ 的二阶顺序主子式为 $0.75$，行列式为 $0.4896$；$W$ 的对应值为 $0.84$ 和 $0.6992$。两者首个顺序主子式都是一，故均正定。逆矩阵的非对角符号依次来自余子式 $0.08(0.4)-0.4<0$、$0.4(0.4)-0.08>0$、$0.4(0.08)-0.4<0$，对应 $12,13,23$。恰有 $W-S$ 在这些位置分别是 $-0.1,+0.1,-0.1$，故满足 (24.3)，是最优对偶。阈值图是三点路径，精度图是三角形，两图都只有一个连通分量，边集却不同。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

取 $\Theta$ 为对角矩阵，除第 $i$ 个对角为 $r$ 外其他均为一。所有非对角惩罚为零，迹中 $S_{ii}r=0$，故目标等于常数减 $\log r$，当 $r\to\infty$ 时无下界。如果还惩罚对角线，沿这条路径会额外增加 $\lambda r$，这个无下界论证就不成立。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

阈值图在严格不等式下没有边，故全为单点块。此时 $\widehat W=\operatorname{diag}(S)$，精度对角元为 $1/S_{ii}$，其余为零。等号 $|S_{ij}|=\lambda$ 只意味着跨块的次梯度达到端点，仍满足零条目的条件，而不会迫使非零。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

$\lambda=0.02$，故 $e=2(2)(0.02)=0.08$。真边绝对值严格大于 $2e=0.16$ 时必恢复，且符号正确。阈值后 $\|T-\Omega\|_{\mathrm{op}}\le2(3)(0.08)=0.48$，小于假定的最小特征值下界 $0.6$，所以 $T$ 必正定。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

约束给第 $j$ 项 $c_j$ 位于 $[1-\lambda,1+\lambda]$，其余项均可取零。因此 $\lambda<1$ 时解是 $(1-\lambda)e_j$，且零的其余分量使总绝对和最小。若 $\lambda\ge1$，零向量可行并使目标等于零，是唯一目标为零的点。即使 $S$ 本来可逆，受惩罚的反解也不等于直接求逆。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

恰好等于 $e$ 时删除，才能由 $|\Omega_{ij}|=0$ 推出不留假边。若真值为 $0.09$、估计为 $0.04$，差恰为 $e$，会被删除；若真值为 $0.11$，估计至少是 $0.06>e$，必保留且符号为正。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

对称化选非对角的 $2$，所得特征值为 $3,-1$，不是正定。这证明「取较小绝对值再镜像」本身不保证正定；它没有证明给定的 $C$ 真是某份数据的 CLIME 最优解，也没有违反正文带误差条件的正定性保证。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

$x=\log(4n^6)=O(\log n)$，故 $\delta=O(\sqrt{(\log n)/n})$，而 $e=2M^2\delta$ 仍是同阶。在显式概率至少 $1-n^{-2}$ 的事件上，谱误差为 $O(n^{-3/10}\sqrt{\log n})\to0$。若总体精度最小特征值由某个正常数统一下界，这个误差迟早小于该常数，所以阈值估计正定的概率趋一。

</div>


## 第二十六章

[返回本章](26_weak_pca_direction_and_local_gap.md)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

$R=2\lambda(Z_1^2+Z_2^2)^{1/2}$，故 $t\ge0$ 时 $\Pr(R\le t)=1-\exp[-t^2/(8\lambda^2)]$，期望为 $2\lambda\sqrt{\pi/2}=\lambda\sqrt{2\pi}$。标准二维高斯用极坐标写，角度均匀且与半径独立，故双角和无向轴都与间隔极限独立。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

更接近第一轴当且仅当 $|\cos\widehat\theta_N|>|\sin\widehat\theta_N|$，也就是 $\cos2\widehat\theta_N>0$。极限的分母正，故概率趋于 $\Pr(D>0)=\Phi(\kappa/(2\lambda))$；当 $\kappa=2\lambda$ 为 $\Phi(1)$。正概率的错误不会因增加样本而自动消失，因为真实间隔同时缩小。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

由样本协方差一致趋于 $\lambda I_2$，$\widehat\lambda\to_p\lambda$。极限是 $R^2/(4\lambda^2)=(Z_1+\kappa/(2\lambda))^2+Z_2^2$，自由度二、非中心参数 $\kappa^2/(4\lambda^2)$，$\kappa=0$ 时为中心卡方。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

下界为 $(1-\sqrt{1-e^{-1}})/2$。两个真投影 $P_1,P_2$ 的 Frobenius 距离为 $\sqrt2$。若估计距正确投影不到 $1/2$，由三角不等式，它距另一个至少 $\sqrt2-1/2>1/2$，选最近投影必定正确。这个事件在两个模型的概率若均趋一，就与等权下界冲突。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

两对角差为 $\delta_N+O_p(N^{-1/2})=\delta_N(1+o_p(1))$，而 $\sqrt N S_{12}\Rightarrow N(0,\lambda^2)$。因此双角的余弦趋一，靠近零的角度记法成立，而且 $\widehat\theta_N=S_{12}/(S_{11}-S_{22})+o_p((\sqrt N\delta_N)^{-1})$，由小角下 $\tan(2\theta)\sim2\theta$ 可知。乘 $\sqrt N\delta_N$ 后趋于 $N(0,\lambda^2)$。不是只要间隔缩小就必失去一致性，关键是它是否比采样误差大。

</div>

## 第二十七章

[返回本章](27_gaussian_spectral_cluster_splitting_test.md)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

跨块分母 $2-1=1$，$K$ 两坐标独立、方差 $2\cdot1=2$。整个投影一阶项包含同一块的上下复制，故平方范数极限为 $2\|K\|^2\overset d=4\chi_2^2$。簇中心方差为 $2\lambda^2/r=4$，迹零对称二阶块维数 $2(2+1)/2-1=2$，即裂分检验自由度。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$A_{11}=0$，两根的一阶变化都为零。外部间隔为二，故 $K=(3/2,0)$，投影的一阶变化在位置 $(3,1),(1,3)$ 为 $3/2$，其余为零。横跨到较低方向的扰动首先转动整个平面，但两条平面内的强度各自到二阶才受到影响。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

自由度为 $3\cdot4/2-1=5$。$A_{11}$ 已迹零，范数平方 $2a^2$，故非中心参数 $a^2/\lambda^2$。加上任何共同强度漂移，就是给块加常数单位阵，迹零投影将它完全删去，不会改变非中心参数。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

任一对称二乘二块 $H$ 的两个根中心是 $(H_{11}+H_{22})/2$，间隔是 $\sqrt{(H_{11}-H_{22})^2+4H_{12}^2}$。在极限块中两对角噪声独立同方差，所以其和与差协方差零，因是联合高斯而独立；非对角噪声与两者均独立。确定的 $A_{11}$ 各项只改均值，不改这个独立性。中心与间隔于是分别为独立坐标的函数。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

样本协方差依概率趋于固定的真实协方差，故各有序根也一致。前 $r$ 根不同意味着 $\sum_{i\le r}(\widehat\lambda_i-\bar\lambda_N)^2$ 趋于严格正常数，而 $\bar\lambda_N$ 的极限有限且正，所以 $T_N$ 随 $N$ 发散，最终越过任何固定卡方临界值。局部替代的裂分本身同时按 $N^{-1/2}$ 缩小，它的平方和只有 $N^{-1}$ 尺度，统计量才具有非退化极限。两者比较的是不同的参数序列。

</div>


## 第二十八章

[返回本章](28_one_factor_identification_and_tetrad_constraints.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** $\ell_1^2=6\cdot8/12=4$，取 $\ell_1=2$ 后 $\ell_2=3,\ell_3=4$。交叉乘积 $3\cdot4=12$ 也对得上，三项误差分别是 $5-4=1,10-9=1,17-16=1$。全为正，故可以用一个因子加三项互不相关的误差精确实现。因子的总体符号改反也给同一协方差。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** $c_{12}\ne0$ 使 $\ell_1,\ell_2$ 非零，$c_{23}\ne0$ 又使 $\ell_3$ 非零，因而 $c_{13}=\ell_1\ell_3$ 必非零，矛盾。不管对角线怎样改，都不能修复非对角结构。若前三项形成合法的活跃三角形，另一个孤点 $i$ 与第一项交叉协方差为零，故 $0=c_{1i}=\ell_1\ell_i$ 迫使 $\ell_i=0$，其方差全部归入专属误差。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 对任何向量 $x$，非对角交叉项绝对值至多 $\sum_{i<j}|c_{ij}|(x_i^2+x_j^2)=(2/5)\sum_i x_i^2$，故 $x^\top\Sigma x\ge(3/5)\|x\|^2$，正定。但 $c_{12}c_{13}/c_{23}=-1/5<0$，不能成为实载荷的平方。三项没有任何四个相异索引可用，不能指望靠积差找出这个不相容；三角形符号本来就是单独的条件。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 写 $\ell_1=u>0$，由交叉项必得 $\ell_2=-1/(2u)$。两误差方差分别为 $1-u^2$ 与 $1-1/(4u^2)$，均非负当且仅当 $u\in[1/2,1]$。区间上每个 $u$ 都给一个合法分解，正负的相对方向已知，但幅度非唯一，不是改一下整体符号能解决的问题。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 后三项子块不变且正定，Schur 补为 $v-(3/5)^2\cdot3/(3/2)=v-18/25$，故正定当且仅当 $v>18/25$。非对角锚点不变，仍只能取 $\ell_1=6/5$ 或整体变号。后三项的误差方差各为 $3/4$，而第一项需要 $v-36/25\ge0$，故合法因子分解要求 $v\ge36/25$。这里 $18/25<v<36/25$ 的区间中正定性和全部积差都通过，却不能得到非负的第一项专属误差。

</div>

## 第二十九章

[返回本章](29_tetrad_covariance_wald_and_local_alternatives.md)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 非锚项只剩 $24,34$。按式 (29.1) 去掉公共非零因子，
$$
g_{24}=c_{24}-c_{14}c_{23}/c_{13},\qquad
g_{34}=c_{34}-c_{14}c_{23}/c_{12}.
$$
预测值为 $.3\cdot .2/.5=.12$ 和 $.3\cdot .2/.4=.15$。一般共 $p(p-3)/2$ 项，$p=5$ 有五项，$p=6$ 有九项。每项单独读取一个非锚坐标，故不存在因选择过多相同关系而人为凑大的自由度。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** 方差为 $\Sigma_{11}\Sigma_{22}+\Sigma_{12}^2$，交叉协方差为 $\Sigma_{11}\Sigma_{23}+\Sigma_{13}\Sigma_{12}$。独立且标准化时所有交叉项为零，第一方差为一；两个估计共享第一项观测这一事实，在这个特殊总体下没有留下极限协方差。因联合极限正态，零协方差还给这两个极限量独立，但不等于任意有限 $n$ 的两个样本协方差已独立。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 以边 $(12,13,14,23,24,34)$ 排列，两个残差的梯度在全相等点为 $a=(0,1,-1,-1,1,0)$、$b=(1,0,-1,-1,0,1)$。记关联矩阵 $B$ 的每列在相应的两个端点放一。由式 (29.2)，相同边、共享一端的不同边、互不相交的边的协方差分别是 $1+\rho^2,\rho+\rho^2,2\rho^2$。因此
$$
\Omega=(1-\rho)^2I+(\rho-\rho^2)B^\top B+2\rho^2\mathbf1\mathbf1^\top .
$$
$a,b$ 的每个端点权重和、总权重和均为零，后两项无贡献。所以所求矩阵是 $(1-\rho)^2\begin{pmatrix}4&2\\2&4\end{pmatrix}$，$\rho=1/4$ 时为 $\begin{pmatrix}9/4&9/8\\9/8&9/4\end{pmatrix}$。两个积差明显不独立。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 只有非锚项 $c_{24}$ 被改变，故极限均值漂移为 $(\delta,0)$。上一题的 $V$ 有逆矩阵第一对角元 $16/27$，所以 $\Lambda=16\delta^2/27$。若只改第一项方差，非对角向量 $\delta$ 为零；采样协方差的极限仍为基准 $V_0$，故 $\Lambda=0$。可见不同协方差方向的局部检测能力不一样。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 锚点远离零且平方根取正时，式 (28.2) 是连续映射；样本协方差一致，故未约束的 $\hat\psi_1\xrightarrow{p}\psi_1>0$，取负概率趋零。若 $\psi_1=0$，正的极限方差给 $\sqrt n\hat\psi_1\Rightarrow N(0,v)$、$v>0$，而零不是极限原子，故 $\Pr(\hat\psi_1<0)\to1/2$。这个结论来自未约束的代入估计；若强制将负值截零，恰有约一半的极限质量会堆到零点，不能再报原来的正态误差条。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

剩余正交坐标数为 $m=n-q-1=15$，Student 自由度为 $m-1=14$，而 $r^2$ 在零假设下服从 $\operatorname{Beta}(1/2,7)$。截距消耗一维，从夹角变成 Student 统计再消耗一维，不能把自由度取成 $n-q$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

零假设时 $r^2\sim\operatorname{Beta}(1/2,1/2)$，正负等可能，故 $r$ 在 $(-1,1)$ 内有密度 $1/(\pi\sqrt{1-r^2})$，在区间外密度为零。直接积分得 $\mathbb P(|r|>1/2)=(2/\pi)(\arcsin(1)-\arcsin(1/2))=2/3$。两维中的随机方向往往会产生幅度很大的样本夹角余弦，所以这里的样本相关不能按大样本近零的直觉解释。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

控制变量每列平移都只加上截距列的倍数，非零比例换单位则保持同一列空间。因此残差投影 $M$ 不变。若 $X'=aX+b\mathbf1$、$Y'=cY+d\mathbf1$，由 $M\mathbf1=0$，得到 $MX'=aMX,MY'=cMY$。内积分子乘 $ac$，长度乘积乘 $|ac|$，故 $r'=\operatorname{sign}(ac)r$。绝对值不变，一列反向时符号翻转，两列同反向时不变。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

（30.3）的分母严格为正，所以给定 $V$ 后，$T>0$ 当且仅当 $G>-\rho\sqrt V/\sqrt{1-\rho^2}$。因此
$$
 \mathbb P(T>0)=\mathbb E\Phi\left(\frac{\rho\sqrt V}{\sqrt{1-\rho^2}}\right).
$$
在 $\rho>0$、$V>0$ 时，括号内严格为正，标准正态分布函数严格大于 $1/2$。而 $V>0$ 几乎处处，故取期望也严格大于 $1/2$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

观测为零时，（30.4）简化为 $F_\rho(0)=\mathbb E\Phi(-\rho\sqrt V/\sqrt{1-\rho^2})$。由 $\Phi(-x)=1-\Phi(x)$，有 $F_{-\rho}(0)=1-F_\rho(0)$。若 $\rho_L$ 满足 $F_{\rho_L}(0)=1-\alpha/2$，则 $F_{-\rho_L}(0)=\alpha/2$。根的唯一性给 $\rho_U=-\rho_L$，所以区间关于零对称。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

$m=3$ 时相关平方为 $\operatorname{Beta}(1/2,1)$，故 $H_3(u)=u$（$0\le u\le1$），也即有符号相关均匀于 $[-1,1]$。星形图为森林，四边独立，所求为 $0.8^4=0.4096$。共享同一中心方向不会改变这一结论，因为条件于任意中心方向时，每片叶子仍为独立均匀球面抽样。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

任意两条不同边组成森林，故期望乘积均为零（各自均值为零且独立）。命题 31.3 给出三条的乘积期望为 $1/m^2=1/25$。若它们三个相互独立，乘积期望就应为零；这与 $1/25$ 矛盾，所以只是两两独立而不是共同独立。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

由（31.5），$B_2\sim\operatorname{Beta}(3/2,1/2)$、$B_3\sim\operatorname{Beta}(1,1)$。两者独立，均值分别为 $3/4,1/2$，二阶矩分别为 $5/8,1/3$（利用 Beta 变量的 $\mathbb EB^2=a(a+1)/((a+b)(a+b+1))$）。因此 $\mathbb E\det R=3/8$，$\mathbb E(\det R)^2=5/24$，方差为 $5/24-9/64=13/192$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

每条平方期望为 $1/m$，三条的乘积期望为 $1/m^2$（31.3），所以
$$
 \mathbb E\det R_3=1-3/m+2/m^2=(m-1)(m-2)/m^2.
$$
当 $m=2$ 时，三方向必然线性相关，故 Gram 行列式恒为零。这与计算均值为零、且行列式非负也完全一致。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

$p=2$ 时 $\det R=1-r_{12}^2$。任意下尾阈值 $c\in(0,1)$ 所对应的拒绝事件 $\det R<c$ 与 $|r_{12}|>\sqrt{1-c}$ 完全相同。事实上（31.5）正是（30.2）中相关平方的补量分布。若 $p>m$，Gram 矩阵的秩永不超过 $m$，在零假设与替代假设下行列式都恒为零；不存在按行列式大小区分两种情形的原下尾检验。

</div>


## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

$W=\sigma^2 Q$，$Q\sim\chi_\nu^2$，因此 $\mathbb EW^{-1}=\sigma^{-2}/(\nu-2)$ 当且仅当 $\nu>2$。$\nu\le2$ 时逆卡方一阶矩发散。在（32.5）中 $p=1$，分母 $\nu-p-1=\nu-2$，和直接计算完全一致。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

$d=\nu-p+1=7$，故（32.3）给精确区间 $[0.2\chi^2_{7,0.025},0.2\chi^2_{7,0.975}]$。无偏修正因子 $\nu-p-1=5$，无偏点估计为 $5(0.2)=1$，方向必须事先确定而非样本后挑选。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

$S=W/15$，$q_u=u^\top I_pu=1$。逆的均值为 $\nu/(\nu-p-1)=15/4$。无偏估计为 $4u^\top W^{-1}u$，其方差由（32.6）为 $2/(\nu-p-3)=2/2=1$。样本逆的期望大于真值一，且无偏校正并未意味着误差一定很小。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

$\nu=p+2\ge p$，故散布几乎必然正定，逆可定义。$d=\nu-p+1=3>2$，方向均值存在，且无偏修正因子 $\nu-p-1=1$。但 $d=3\le4$，逆卡方二阶矩发散，所以每个非零固定方向的无偏估计方差仍为无穷大。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

$\Sigma^{-1}=\operatorname{diag}(1,1/4)$，故 $q_u=1+4/4=2$。$p=2,\nu=8$ 给 $d=7$，方向逆二次型与 $2/Q$ 同分布。均值 $2/(7-2)=2/5$，方差为 $4[1/(5\cdot3)-1/25]=8/75$。无偏修正因子五，方差乘二十五，得 $8/3$；也等于（32.6）的 $2q_u^2/(\nu-p-3)=8/3$。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

$\operatorname{tr}\hat\Sigma=2+1/2=5/2$，行列式一，故损失 $5/2-0-2=1/2$。交换两位置时乘积的特征值变为 $(1/2,2)$，本例恰只是交换特征值，所以损失仍为 $1/2$。这并非普遍性质：例如真实 $I_2$、估计 $2I_2$ 时损失为 $2-2\log2$，反向的值为 $-1+2\log2$，不同。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

$a_1=8,a_2=6,a_3=4$，最佳三角矩阵为 $\operatorname{diag}(1/8,1/6,1/4)$，最佳标量为 $1/6$。按（33.5）风险改进量
$$
 3\log6-\log(8\cdot6\cdot4)=\log(216/192)=\log(9/8)>0 .
$$
它是在所有正定总体上的同一风险差。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

$p=1$ 给唯一 $a_1=\nu$，三角 $D_*=1/\nu$，规则 $LD_*L^\top=W/\nu$ 与最优标量完全相同。风险差 $\log\nu-\log\nu=0$。单维不存在列间不同的三角能量，增加三角系数等同于调整同一个标量，因而没有额外改进空间。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

按原排序 $D_*=\operatorname{diag}(1/6,1/4)$，$L=\operatorname{diag}(\sqrt6,2)$，故 $\hat\Sigma=I_2$，损失零。交换后散布 $\operatorname{diag}(4,6)$，同一三角规则产生 $\operatorname{diag}(4/6,6/4)$，变回原坐标为 $\operatorname{diag}(3/2,2/3)$；其行列式一，损失 $3/2+2/3-2=1/6$。两估计平均为 $\operatorname{diag}(5/4,5/6)$，损失 $1/12-\log(25/24)$，约 $0.0425$，小于两损失平均 $1/12$，符合严格凸性。该平均规则并不必然比每一种单独置换在每份样本上都好，因为原规则在此样本恰等于真实总体。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

$\nu-p-1=9-4-1=4$，精度目标最优为 $4W^{-1}$。将样本协方差 $W/9$ 直接求逆得 $9W^{-1}$，故最优规则是它的 $4/9$ 倍。若改为 $\nu=5,p=4$，逆散布仍几乎必然可定义，但 $d=\nu-p+1=2$，其方向一阶矩发散；按命题 33.8，迹项期望无穷，对数行列式项可积，故任何正标量下熵损失风险均无穷。

</div>


## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

以中间变量为分隔组，$K=1,U=a=2/3,V=b=1/2$，由（34.3），非相邻相关 $c=ab=1/3$。条件方差为 $D_0=1-a^2=5/9$ 与 $E_0=1-b^2=3/4$，故最大行列式 $(5/9)(3/4)=5/12$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

剩余跨块协方差为 $C=c-ab=c-1/4$，两个条件方差都为 $3/4$。由命题 34.1，合法条件 $|c-1/4|<3/4$。故正定区间为 $-1/2<c<1$，端点使条件 Schur 补奇异，不能纳入正定范围。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

补全 $C_0^*=UK^{-1}V=-1/2$；$D_0=D-U^2/K=2-1/2=3/2$，$E_0=E-V^2/K=3-1/2=5/2$。最大行列式由（34.4）为 $2(3/2)(5/2)=15/2$。负的跨块协方差来自两部分对共享变量的相关方向相反。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

两个局部协方差为 $\left(\begin{smallmatrix}1&a\\a&1\end{smallmatrix}\right)$、$\left(\begin{smallmatrix}1&b\\b&1\end{smallmatrix}\right)$，其逆分别为 $\frac1{1-a^2}\left(\begin{smallmatrix}1&-a\\-a&1\end{smallmatrix}\right)$ 及使用 $b$ 的相应形式。共同变量二的精度为一。嵌入并用（34.6）相加减，得到

$$
 K_{11}=\frac1{1-a^2},\quad
 K_{22}=\frac1{1-a^2}+\frac1{1-b^2}-1,\quad
 K_{33}=\frac1{1-b^2},
$$
$$
 K_{12}=-\frac a{1-a^2},\quad
 K_{23}=-\frac b{1-b^2},\quad K_{13}=0 .
$$

剩余元素由对称性确定。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

整体补全写成 $\left(\begin{smallmatrix}\Sigma_A&C\\C^\top&\Sigma_B\end{smallmatrix}\right)$，其行列式等于 $\det\Sigma_A\,\det\Sigma_B\,\det(I-W^\top W)$，其中 $W=\Sigma_A^{-1/2}C\Sigma_B^{-1/2}$。正定要求 $I-W^\top W>0$，故最后一项不超过一，等于一当且仅当 $W=0$。因此唯一最大值由 $C=0$ 达到，为 $\det\Sigma_A\det\Sigma_B$，形成两独立高斯块。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

由例题 35.3，三个非相邻协方差分别为 $\Sigma_{13}=(1/2)(1/3)=1/6$、$\Sigma_{24}=(1/3)(1/4)=1/12$、$\Sigma_{14}=(1/2)(1/3)(1/4)=1/24$。行列式 $(1-1/4)(1-1/9)(1-1/16)=(3/4)(8/9)(15/16)=5/8$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

将 $\{1,2,3\}$ 作为首团，第二团与旧变量交集为 $S=\{2,3\}$，包含在首团内，故运行交集成立。最大补全行列式为 $\det\Sigma_{123}\det\Sigma_{234}/\det\Sigma_{23}$，精度为

$$
 K^*=[\Sigma_{123}^{-1}]^\uparrow+
     [\Sigma_{234}^{-1}]^\uparrow-
     [\Sigma_{23}^{-1}]^\uparrow.
$$

图中唯一缺少的变量对 $1,4$ 在所有嵌入项均未共同出现，故相应精度为零。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

所有团均为单顶点，所有分隔集合均为空。若各边缘样本方差 $S_{ii}>0$，由（35.4）得 $\widehat K=\operatorname{diag}(1/S_{11},\ldots,1/S_{dd})$，逆为 $\widehat\Sigma=\operatorname{diag}(S_{11},\ldots,S_{dd})$。跨变量协方差全部为零，模型对应独立高斯变量。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

全局散布矩阵为四个七维向量的外积和，秩至多四，故事实上必奇异。然而每个团维数至多三，局部观测四个独立的非退化高斯向量，其前相应维数个样本列成的方阵几乎必然非奇异，因此局部样本散布列满秩、子矩阵正定。图中团数有限，所有局部正定事件可同时成立概率一，从而可用定理 35.4 构造正定最大似然估计。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

对任意保持图零模式的对称扰动 $H$，方向导数为 $(n/2)\operatorname{tr}((K^{-1}-S)H)$。自由位置均匹配，受限位置则 $H$ 为零，所以导数为零。参数空间是正定锥与图零线性子空间的交集，故凸；而 $\log\det K-\operatorname{tr}(SK)$ 沿任意非零对称方向的二阶导严格负。因此可行驻点是全局严格最大值，并是唯一最优解。此结论本身不需要图可分解；可分解条件在定理 35.4 中用来构造这样一个驻点。

</div>

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$\partial_jg_j=-a/r^2+2a x_j^2/r^4$。对 $j$ 求和，第一项得 $-ap/r^2$，第二项因 $\sum_jx_j^2=r^2$ 得 $2a/r^2$。正是分母随坐标变化带出的第二项，把 $p$ 改成了 $p-2$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$a_*=\sigma^2(p-2)=6$，不改动的风险是 $p\sigma^2=10$。若 $V\sim\chi^2_5$，对 Gamma 密度积分得 $\mathbb EV^{-1}=\Gamma(5/2-1)/(2\Gamma(5/2))=1/3$。因 $\|X\|^2=2V$ 同分布，有 $\mathbb E\|X\|^{-2}=1/6$，故（36.2）的改变量是 $-36/6=-6$，风险为 4。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

令 $r=\|x\|$。当 $r$ 小到 $r^2+r\|\theta\|\le a/2$，三角不等式给 $\|\delta_a(x)-\theta\|\ge a/r-r-\|\theta\|\ge a/(2r)$。正态密度在该小圆内有严格正下界，所以二阶损失积分至少是正常数乘 $\int_0^\varepsilon r^{-2}r\,dr=\infty$。正部估计在 $r^2<a$ 上恒等于零，原点附近不再出现逆半径项，这个下界便不成立。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

在 $r^2=1$，用（36.3）的内侧式得到 $1-4=-3$。在 $r^2=4$，外侧式得到 $4+(2^2-2(2)(4-2))/4=3$。$\widehat R$ 无偏只规定它的抽样平均等于真正风险，不要求每次观测的读数非负。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

令 $x=0,h=y$，立即得到 $\delta(y)=y+\delta(0)$，所以这个类只允许加固定向量 $b$。其风险为 $p\sigma^2+\|b\|^2$，最小点 $b=0$。缩减估计偏重参照点零，其改变量 $-ax/\|x\|^2$ 不是常向量，因此不属于这个平移等变的类，不与此结论冲突。

</div>

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

令 $\mathbf1=(1,1,1,1)^\top$，$\bar x$ 为四个坐标的平均，$Z=X-\bar x\mathbf1$。此时 $d=3$、$a_*=\sigma^2$，估计为 $\bar x\mathbf1+(1-\sigma^2/\|Z\|^2)Z$，在 $Z=0$ 时第二项置零。$Z$ 各坐标和为零，所以估计前后坐标均值保持 $\bar x$。若 $p=3$，剩余法向只有 $d=2$，适用维数条件失败；原始非零缩减尤其会出现上一章的奇点发散。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

$d=9$，$c_*=7/(1+2/8)=28/5$。真均值落在目标内时，式（37.4）给风险 $10-7(8/10)=22/5$，直接用 $X$ 的风险是 $10$。这里的最优指这个原始缩减族内；正部改进可另行做。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

将 $c=d-2$ 代入（37.3）括号，得到 $(d-2)^2(2/\nu-1)$。其他因子都正，所以 $\nu>2$ 时严格改进，$\nu=2$ 时持平，$0<\nu<2$ 时严格变差。无偏方差读数并不能免去它的二阶矩。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

$U=\tfrac14\sum_{j=1}^4\|Y_j-\bar Y\|^2$，$\nu=5(4-1)=15$，$V=U/15$。因为样本编号空间里有三条正交残差方向，而每一方向内有五个独立正态坐标，平方和共有十五个标准正态平方。式（37.3）之前的矩公式给 $\mathbb EV^2/\sigma^4=1+2/15=17/15$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

将 $cV(X)/\|X\|^2=c/p$ 化掉，实际估计就是 $(1-c/p)X$（在零点取同样的值）。其风险为 $(1-c/p)^2p\sigma^2+(c/p)^2\|\theta\|^2$；前一项来自方差，后一项来自固定比例缩减的偏差。只要 $c>0$，第二项随 $\|\theta\|$ 变大而无界，故不可能对所有 $\theta$ 改进常数风险 $p\sigma^2$。这种用法既让 $V$ 与 $X$ 有依赖，也没有全参数无偏性。

</div>


## 第三十八章　组成、对数比值与距离

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

闭合不改变任一对数比值。因此未闭合的两个向量取对数差，在忽略公共平移后，可记为 $(\log2,0,0)$。均值为 $(\log2)/3$，去均值平方和为 $2(\log2)^2/3$。只保留第 2、3 项时，两者都归一为 $(3/8,5/8)$，距离为零。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

第一个坐标是 $\log(x_1/x_2)/\sqrt2$，第二个是 $\log(x_1x_2/x_3^2)/\sqrt6$。在给出的两例，前一坐标依次为 $\sqrt2\log2,-\sqrt2\log2$，后一坐标都为 0，所以距离是 $2\sqrt2\log2$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

两个对数比值坐标正好互为相反数，坐标中心是零，闭合回到 $(1/3,1/3,1/3)$。原始两组成都是将总量为 7 的向量闭合，直接在比例空间取算术平均得 $(5/14,5/14,2/7)$，不等于组成中心；二者使用的平方距离不同。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

将 $S$ 内的 $u_i-\bar u$ 分解为 $u_i-\bar u_S$ 加上 $\bar u_S-\bar u$，交叉项和为零。故差值为
$$
 |S|(\bar u_S-\bar u)^2+\sum_{i\notin S}(u_i-\bar u)^2 .
$$
取 $x=\mathcal C(2,1/2,1)$、$y=(1/3,1/3,1/3)$ 及 $S=\{1,2\}$。扣除一个不影响差值的公共平移后，$u=(\log2,-\log2,0)$，两个均值都为零，且第 3 项等于其均值；差值恰为零而距离非零。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

忽略共同平移后，对数差为 $(\log\varepsilon,0,0)$。按（38.2）去平均，结果为 $d_A(x_\varepsilon,y)=\sqrt{2/3}\,|\log\varepsilon|$。任意小的正 $\varepsilon$ 都仍可用对数比值描述，但当其趋于零时，距离趋于无穷，不是靠近某个有限的边界比值点。

</div>

## 第三十九章　逻辑正态密度与计数噪声

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$z=\log[x/(1-x)]/\sqrt2$，所以 $0<x<1$ 上密度是
$$
 \frac{\varphi_{0,\sigma^2}(\log[x/(1-x)]/\sqrt2)}{\sqrt2\,x(1-x)}.
$$
把 $Z$ 换成 $-Z$ 不改变分布，却把闭合构成的第一项换成 $1-X_1$。两者期望相等且合计为 1，故 $\mathbb EX_1=1/2$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

两项加性比值的导数矩阵为 $\operatorname{diag}(2,3)+6\mathbf1\mathbf1^\top$，即对角 8、9，两个非对角元均为 6，行列式 $8\cdot9-6^2=36$。从等距坐标到加性坐标的绝对行列式为 $\sqrt3$，所以从 $(x_1,x_2)$ 到等距坐标的绝对雅可比为 $36/\sqrt3=12\sqrt3$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

三个坐标各为 $(\sqrt2a,0)^\top$，平均为零，$S_n=\operatorname{diag}(4/3,0)$。令 $\Sigma_\varepsilon=\operatorname{diag}(4/3,\varepsilon)$，则迹项等于 1，而 $\log\det\Sigma_\varepsilon=\log(4/3)+\log\varepsilon\to-\infty$。因此似然沿这列正定协方差无界增大，即使样本数已经达到维数所要求的最低值。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

$p_i=1/d$ 时 $\operatorname{diag}(1/p_i)=dI_d$，乘上 $H^\top$、$H$ 得 $dI_{d-1}$。极限协方差在正交换基下不变，所以任一单位方向的极限方差都为 $d$，且任意两个相互正交的比值对比的极限高斯噪声不相关（因而独立）。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

待压缩的对角矩阵是 $\operatorname{diag}(2,3,6)$。两个方差分别为 $(2+3)/2=5/2$ 与 $(2+3+4\cdot6)/6=29/6$，交叉项为 $(2-3)/\sqrt{12}=-1/\sqrt{12}$。矩阵对称，且交叉项非零，所以这两个坐标的高斯极限不独立。正交基消除了坐标表示的线性约束，没有消除不均匀计数导致的误差相关。

</div>


## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

$S$ 是 $Y$ 的函数，所以由塔式性质，$\mathbb E[X\mid S]=\mathbb E[\mathbb E[X\mid Y]\mid S]=\mathbb E[B\mathbb E[U\mid Y]\mid S]=B\mathbb E[U\mid S]$。也可用 $V$ 独立于 $(U,Y)$ 从而独立于 $S$，且 $\mathbb E V=0$ 直接得到。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

标准正态密度 $\varphi$ 满足 $\varphi'(u)=-u\varphi(u)$，故 $\int_0^\infty u\varphi(u)\,du=\varphi(0)=1/\sqrt{2\pi}$。除以正半轴的概率 $1/2$ 得 $\sqrt{2/\pi}$，负半轴由对称性取负值。两片中心为 $\pm b\sqrt{2/\pi}$，分别占一半，故 $M_S=(2/\pi)bb^\top$，非零特征值 $2/\pi$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

对任一有界 $h$，$u h(u^2)\varphi(u)$ 为奇函数，积分为零，故 $\mathbb E[U\mid U^2]=0$。于是整个逆回归向量恒零。但 $Y$ 是 $U$ 的函数且非退化；若它还与 $U$ 独立，事件 $\{Y\le1\}$ 将与自身独立，概率只能为零或一，和正态平方的概率矛盾。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

片中心 $m_1,m_2,m_3$ 满足 $p_1m_1+p_2m_2+p_3m_3=\mathbb E X=0$，其中三个 $p_j>0$，故它们的张成空间至多二维。$M_S=\sum_jp_jm_jm_j^\top$ 的值域包含于这个张成空间，最多有两个非零方向，无法仅由三片恢复四维关联空间。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

由细化关系，$\mathbb E[\mathbb E[X\mid T]\mid S]=\mathbb E[X\mid S]$。对随机向量 $\mathbb E[X\mid T]$ 作总协方差分解，得 $M_T-M_S=\mathbb E[\operatorname{Cov}(\mathbb E[X\mid T]\mid S)]\succeq0$。等号当且仅当 $\mathbb E[X\mid T]=\mathbb E[X\mid S]$ 几乎处处：若其差的平均条件方差迹为零，向量平方范数的期望为零；反向直接成立。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

给定任一符号，$U^2$ 的条件均值仍是 1，因为平方与符号独立。条件均值的平方为 $2/\pi$，所以条件方差是 $1-2/\pi$。差 $H(Y)=2/\pi$ 为常数，SAVE 为 $(2/\pi)^2bb^\top$；上一章的逆回归矩阵为 $(2/\pi)bb^\top$。两个强度不同，但此例选中同一方向。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

$H(Y)=1-Y$，所以未平方的期望因 $\mathbb E Y=1$ 而为零。平方的期望是 $\operatorname{Var}(U^2)=\mathbb E U^4-(\mathbb E U^2)^2=3-1=2$。乘上秩一投影 $bb^\top$ 后，仅 $b$ 方向有非零特征值 2。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

$\mathbb E[U\mid Y]=(U_1,0)^\top$，故在两方向坐标下 $M=\operatorname{diag}(1,0)$。条件协方差为 $\operatorname{diag}(0,U_2^2)$，第一方向已被 $Y$ 直接知道，第二方向只知道平方。于是 $\mathbb E[H(Y)^2]=\operatorname{diag}(1,2)$。SIR 漏掉了第二方向，但 SAVE 在此例找回了它。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

$Y=2\cos^2\Theta=1+\cos(2\Theta)$，均匀角度给 $\mathbb EY=1$、$\mathbb E(\cos^2(2\Theta))=1/2$，所以 $\operatorname{Var}Y=1/2$。第 41.2 节的条件矩阵差平方为 $(1-Y)^2I_2$，取均值后两个特征值均为 $1/2$，不是只有真正用到的第一方向为正。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

$t\varphi(t)$ 在 $0<t<1$ 上严格递增，在 $t>1$ 上严格递减到零，因此存在唯一所需的 $b>1$。两个组都保持符号对称，给定 $Y$ 的 $U$ 均值为零。又有
$\mathbb E[(U^2-1)\mathbf1\{a<|U|<b\}]=2\int_a^b(u^2-1)\varphi(u)\,du=2[a\varphi(a)-b\varphi(b)]=0$，
其中原函数是 $-u\varphi(u)$。无条件总体期望也为零，故另一个组的对应积分同样为零。两个条件方差都为 1，两个矩因而都是零。事件本身是 $U$ 的非平凡函数，概率在零与一之间，故 $Y$ 与 $U$ 并不独立。这说明即便是在高斯特征下，前两阶条件矩合用也可能漏掉响应。

</div>


## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

两种批内距离都为零，跨批距离恒为 $\|a-b\|$，故 $\mathcal E=2\|a-b\|$。在一维，两个分布函数恰在两个原子之间相差绝对值 1，所以 (42.2) 的积分也是 $2|a-b|$；若 $a=b$，区间长为零。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

从左到右 $F-G$ 依次为 $-1/4,1/4,-1/4,1/4$，外部为零。总区间长 $2\sqrt2$，故 $\mathcal E=2(1/16)(2\sqrt2)=\sqrt2/4$。对称性给零均值；$P$ 的二阶矩是 $1$，$Q$ 的二阶矩为 $(1/4)2+(1/4)2=1$，方差均为 1。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

平移在距离差里消去，旋转不改范数，乘 $a$ 将每个距离乘 $|a|$。所以能量距离同乘 $|a|$。反例取 $B=\operatorname{diag}(2,1)$，并分别用 $\delta_0$ 对比 $\delta_{(1,0)}$ 或 $\delta_{(0,1)}$；原距离均为 2，变换后分别为 4 和 2，不能共用一个因子。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

跨批四个距离为 $0,2,2,0$，均值 1。每个批内全对的平均也是 1，插件统计量为 $2-1-1=0$。去除各批内两个对角值后，两个批内平均都变成 2，故无偏统计量给 $2-2-2=-2$；它不是两个经验分布的能量。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

取正、负权重各自的总量 $a$（相等）。若 $a=0$，所有权重为零。否则归一化得两个概率分布 $P=\sum_{w_j>0}w_j\delta_{z_j}/a$、$Q=\sum_{w_j<0}(-w_j)\delta_{z_j}/a$。题中的和按符号展开就是 $-a^2\mathcal E(P,Q)\le0$。等号要求 $P=Q$，即在每个不同的位置将重复点的权重相加后都为零；不要求每条记录的原始权重单独为零。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

$9A$ 的三行依次为 $(-10,2,8),(2,-4,2),(8,2,-10)$；$9B$ 的三行依次为 $(-2,4,-2),(4,-8,4),(-2,4,-2)$。对应项乘积的总和为 72，所以 $T_3=72/(81\cdot9)=8/81$。$\bar X=0$，而 $XY$ 三项依次为 $-1,0,1$，平均为零；协方差为零并不等于独立。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

$J\mathbf1=0$ 且 $\mathbf1^{\mathsf T}J=0$，所以 $A\mathbf1=\mathbf1^{\mathsf T}A=0$，$B$ 同理。将两列分别乘常数时，各自的距离矩阵乘 $|c_1|,|c_2|$，中心化线性不影响这个比例，故 $T_n$ 乘 $|c_1c_2|$。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

$X,Y$ 独立且两个观测对独立，使 $(X,X')$ 与 $(Y,Y')$ 独立。固定 $X$ 的条件下，$a(X,X')$ 期望为零，故无条件也为零；$b$ 同理。乘积期望因独立分解为零。

在实值有限支撑情形，设 $I_u(x)=\mathbf1_{\{x\le u\}}$。距离展开为 $\int[I_u(x)+I_u(x')-2I_u(x)I_u(x')]\,du$。双重中心化消去只依赖一个端点的项，留下 $a(x,x')=-2\int[I_u(x)-F_X(u)][I_u(x')-F_X(u)]\,du$，$b$ 同理。求乘积期望时，副本独立使二重积分内变为 $4(\mathbb E[(I_u(X)-F_X(u))(I_v(Y)-F_Y(v))])^2$，即所求的联合分布函数差平方；被积函数在有限矩形外为零，交换积分与期望合法。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

令 $Y$ 的零分别处于左、中、右，按重新排列的 $B$ 与同一个 $A$ 做内积，给 $20/81,8/81,20/81$。原始配对的值为最小，所有 6 个置换都不小于它，保守 $p=1$。若零放左边达到最大，零放左或右的共 4 个带标签置换达到最大，故保守 $p=4/6=2/3$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

观测恒满足 $Y_1=X_2,Y_2=X_1$。当 $U\ne V$ 时，交换两个 $Y$ 会使它们变成 $Y_1=X_1,Y_2=X_2$，与原条件分布不同。因此即使每行内配对是独立的，跨行联系也能破坏给定 $X$ 列后的置换不变性；具体检验是否有效要另行证明。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

置 $S_i=(V_i-m_i)/\sigma_i$，则 $X-EX=A\operatorname{diag}(\sigma_i)S$。混合矩阵换成 $A'=A\operatorname{diag}(\sigma_i)$，且 $EX=Am+b$。只用中心协方差白化即可，不必先知道各个 $\sigma_i$。白化后若找到了 $o_i$，乘回 $\Sigma^{1/2}$ 得到 $A'e_i$ 的方向，和原混合矩阵第 $i$ 列方向相同。标准化前的分量尺度不能只靠独立轴恢复；正负和顺序同样无法仅凭模型消除。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

对角第 $i$ 项为 $\sum_{k\ne i}w_k^2+w_i^2ES_i^4=\|w\|^2+(2+\kappa_i)w_i^2$，其他混合项含有中心独立单例而为零。非对角 $(i,j)$ 项只有展开 $(w^\top S)^2$ 的两个 $w_iw_j S_iS_j$ 项贡献，合为 $2w_iw_j$。因此整个矩阵是 $\|w\|^2I+2ww^\top+\operatorname{diag}(\kappa_iw_i^2)$。乘以 $O,O^\top$，再减去定义中的两项得到（44.1）。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

三个对应值是 $-2,-8,-18$，分别唯一确定三条轴的无向直线。第二次改为 $-2,-2,-18$；最后一条轴仍唯一，但单看这一矩阵只能恢复前两条轴张成的二维特征子空间，无法区分该子空间内的两个坐标。其他收缩可以消除这个偶然重根。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

$EA^2=EB^2=1$，但独立性更强。$P(A=0)=P(S_1=-S_2)=4/9+2/36=1/2$，对称性也有 $P(B=0)=1/2$。两者同为零意味着两个源都为零，概率 $4/9\ne1/4$，所以不独立。每个源四阶矩为 $9/3=3$，同源第四累积量为零，混合第四累积量也为零。多线性使任意旋转后仍全部为零。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

把（44.1）在 $u=e_j$ 上求和。对每一 $i$，加权因子的和 $\sum_j(o_i^\top e_j)^2=\|o_i\|^2=1$，因而矩阵为 $O\operatorname{diag}(\kappa_i)O^\top$。峰度两两不同时，直接对该矩阵做特征分解即得独立轴。两个非零峰度相等时，这个矩阵只提供一个二维空间；若总体至多一个零峰度，定理 44.1 则保证用一条独立高斯方向的收缩，几乎必然一并分开这些相等峰度的方向。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

求 $\det(T+E-\lambda I)=\lambda^2-g\lambda-b^2=0$，得 $\lambda_\pm=(g\pm\sqrt{g^2+4b^2})/2$。把旋转后的非对角元设为零，最小无向角为 $\theta=\tfrac12\arctan(2|b|/g)$。因此小扰动时 $\sin\theta\sim |b|/g$；矩阵误差是 $|b|$，故（45.2）在 $|b|<g/2$ 时给 $|b|/(g-|b|)$，具有相同的一阶尺度。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

$p=4$ 有六对，故上界不超过 $12\sqrt{t/(2\pi)}$。令其等于 $1/10$，得到 $t=2\pi/(120)^2=\pi/7200$，任意更小正数亦可。这只利用了对密度的上界和并集界，真实概率可以远低于 $1/10$，不表示对应分位点就在该值。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

取容许算子范数误差 $\eta=t/4$，此时 $\eta<t/2$ 且 $\eta/(t-\eta)=1/3$。由（45.3）使 $16K/(nt^2)\le\alpha$ 即可，例如 $n\ge\lceil16K/(\alpha t^2)\rceil$ 且 $n\ge1$。这一充分预算假定已知总体白化，而且方向不是根据本批噪声选出的。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

选第二个方向。真实谱隙至少 $0.42-2(0.03)=0.36$，所以由（45.2）得到 $\sin\theta_i\le0.03/(0.36-0.03)=1/11$。记候选真实最佳为 $\Delta_*$，其估计值至少 $\Delta_*-2\eta$，选择的估计值不小于此，再减 $2\eta$ 约束所选真实谱隙，得到差距至多 $4\eta=0.12$。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

对独立新观测，条件于拟合得到的方向，$S_i=o_i^\top Z$ 且 $E ZZ^\top=I_p$。于是选正负 $s\in\{-1,1\}$ 后的误差为 $\|\widehat o_i-so_i\|^2=2-2s\,\widehat o_i^\top o_i$，选择符号得所求。再用 $1-|c|\le1-c^2$ 和（45.2），均方误差不超过 $2\eta^2/(\Delta-\eta)^2$。方向未必能自带原标签，计算时是在匹配好的分量对上比较。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

$QQ^\top=I$，故 $\Sigma=\operatorname{diag}(4,9)$、$W=\operatorname{diag}(1/2,1/3)$、$O=Q$。白化滞后矩是一半乘第一列的外积：
$$
C_h=\frac1{50}\begin{pmatrix}9&12\\12&16\end{pmatrix}.
$$
解混为 $Q^\top W=\begin{pmatrix}3/10&4/15\\-2/5&1/5\end{pmatrix}$，它与 $A$ 的积是单位阵。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

三值按同乘四写成 $b_1,b_1+b_2,b_2$。第一与第二碰撞对应 $b_2=0$，第二与第三对应 $b_1=0$，第一与第三对应 $b_1=b_2$。相同权重落在最后一条线上，第一与第三还不能区分。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

一般参数 $c\in(-1,1)$ 的平稳递推创新独立于过去，故 $\mathbb E[S_{t+h}S_t]=c\,\mathbb E[S_{t+h-1}S_t]$ 对 $h\ge1$ 成立，从单位方差递推得 $c^h$，双边记为 $c^{|h|}$。两源在滞后 $2$ 都为 $a^2$，无法分开；滞后 $1$ 是 $a$ 与 $-a$，可以分开。两源的单时刻高斯分布却完全相同。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

乘积相减为 $\left(\begin{smallmatrix}0&1/8\\-1/8&0\end{smallmatrix}\right)$。若为精确总体矩，这不符合本章模型。若只为样本矩，则估计误差也会使原本对易的矩阵出现非零交换子；没有误差界不能由一个非零数排除总体模型。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

对任意时刻 $s,t$，两条源的跨时协方差矩阵为 $g(t-s)I_2$，对任一正交 $R$ 同时左乘 $R$、右乘 $R^\top$ 后不变。任意有限时刻的联合高斯分布由中心与这些块矩阵决定，且跨源块为零，故旋转后完整过程仍同律、两源仍独立。观测表示可同时改成 $AR^\top(RS_t)$，所以即便拿到完整观测过程的分布也无从挑出原轴；选定滞后恰好相同只说明这部分矩不足。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

在真轴坐标里，旋转后每个非对角元大小为 $|\rho_1(h)-\rho_2(h)|\,|\sin\theta\cos\theta|$，对称矩阵有两个这样的元。平方求和得 $2\|r_1-r_2\|^2\sin^2\theta\cos^2\theta=\tfrac12\|r_1-r_2\|^2\sin^2(2\theta)$。给定轮廓的平方距离为 $1/4$，且 $\sin^2(\pi/4)=1/2$，故残差 $1/16$。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

$d=2(0.02)+0.01=0.05<0.2=\delta/2$，所以列匹配唯一，角平方和至多 $2(0.05)^2/(0.4)^2=1/32$，Frobenius 误差至多 $2(0.05)/0.4=1/4$。角误差是锐角正弦的平方，并非角度本身平方。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

$B=\operatorname{diag}(10/11,10/9)$，所以 $BC_hB=\operatorname{diag}(50/121,25/81)$。矩阵仍在同一套轴上，但白化将两条轴上的尺度分别乘 $10/11$ 和 $10/9$；只控制正交方向不足以消除整个解混矩阵的尺度误差。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

失败概率至多 $10/(10^7\cdot0.01^2)+20/(10^7\cdot0.02^2)=0.015$，所以概率至少 $0.985$ 时两界一起成立。此时 $\varepsilon_*\le0.04+0.04\sqrt2$，故 $2\varepsilon_*\le0.08+0.08\sqrt2<0.25=\delta/2$。代入定理给误差至多 $0.32+0.33\sqrt2<0.787$。这是保守上界，不是样本估计值的实际误差。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

写 $[A,B]=AB-BA$、$\widehat C_i=C_i+E_i$。样本交换子是 $[C_i,E_j]+[E_i,C_j]+[E_i,E_j]$。其中第一、第二项分别至多 $2e_j,2e_i$，第三项至多 $2e_ie_j$，因为 $\|E_i\|_{\rm op}\le\|E_i\|_F$ 且乘法范数可用算子范数乘 Frobenius 范数控制。这个不等式是逐结果成立的，没有独立性要求。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

两个括号的误差方差都是 $2a^2$，故 $V=4a^4$，其平方根为 $2a^2$。当 $a\to0$ 时方差趋零，表明固定非零因子的正态尺度在逐渐接近对角模型时需要额外分析，不能把相应的中心化方差直接设成正的常数。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

第一组误差方差为 $0^2\cdot1+2^2\cdot4=16$，第二组为 $1^2\cdot3+0^2\cdot2=3$，故 $V=48>0$。改为 $\lambda=(2,0,0,1)$ 后，第二组载荷 $\lambda_2,\lambda_3$ 均为零，第二括号恒零，所以 $V=0$，平方根尺度退化。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

写 $U_\pm=(G_1\pm G_2)/\sqrt2$、$V_\pm=(G_3\pm G_4)/\sqrt2$，这四个仍为独立标准正态。所求差为 $(U_+^2+V_-^2)/2-(U_-^2+V_+^2)/2$，前、后两项独立且均为自由度二卡方的一半，也即单位指数。设它们为 $A,B$，则 $A-B$ 在 $x\ge0$ 的密度为 $\int_0^\infty e^{-(x+y)}e^{-y}dy=\tfrac12e^{-x}$，在 $x<0$ 因对称性为 $\tfrac12e^{x}$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

标准化阈值 $q=-\log(0.05)=\log20$。$\sqrt{1\cdot4\cdot9\cdot16}=24$，所以未经标准化的 $|T(S)|$ 阈值为 $24\log20/n$。它给完全对角高斯总体下一条积差的渐近错误概率 $5\%$，而不是全因子模型的通用水平。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

定理48.2给 $nT(S)=O_{\mathbb P}(1)$，因为正的分母为常数且极限分布是紧的。于是 $\sqrt n\,T(S)=n^{-1/2}[nT(S)]\to0$（依概率），极限为点质量。提取其非零的随机波动需要保留二次项并使用 $n$ 尺度。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

此时四个 $\mu_j=c^2$，所以 $\eta=2c^4$、$\operatorname{Var}(W)=2+4c^4$。当 $c=1$，特征函数为 $(1+s^2)^{-1}\exp[-2s^2/(1+s^2)]$。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

四个使用的平移量 $\mu_{12},\mu_{34},\mu_{13},\mu_{24}$ 均为零，故 $\eta=0$，临界积差极限依然为单位 Laplace 分布。非零交叉协方差位于第14项，该项没有进入这一积差直接使用的四项；第14项的总体变化也趋零，在中心化高斯极限的协方差中没有留下固定非零项。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

乘积的均值分别为 $\mu_1\mu_2$ 与 $\mu_3\mu_4$，所以 $\mathbb E W=\mu_1\mu_2-\mu_3\mu_4$。两乘积独立、各自方差为一加上两个平移量的平方和，故 $\operatorname{Var}(W)=2+\sum_j\mu_j^2$。正交变换给非中心量 $\eta_+=[(\mu_1+\mu_2)^2+(\mu_3-\mu_4)^2]/2$、$\eta_-=[(\mu_1-\mu_2)^2+(\mu_3+\mu_4)^2]/2$，差为 $2(\mu_1\mu_2-\mu_3\mu_4)$，因此恰在积差平移为零时两非中心量相同。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

两变量和的密度为 $\tfrac14\int_{\mathbb R}\exp(-|y|-|x-y|)\,dy$。当 $x\ge0$，分别在 $y<0,0\le y\le x,y>x$ 积分，得到 $\tfrac14(x+1)e^{-x}$；由对称性一般密度为 $\tfrac14(|x|+1)e^{-|x|}$。故双侧尾为
$$
\tfrac12\int_q^\infty (x+1)e^{-x}\,dx=(q+2)e^{-q}/2> e^{-q}.
$$
随机个数表示中增加独立的非零 Laplace 噪声，会把中心区的部分概率移到尾部。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

新 $\mu_j$ 乘 $c^2$，故新参数为 $\eta_c=c^4\eta$，方差为 $2(1+c^4\eta)$。原 $\eta>0$，所以 $c\to\infty$ 使其趋无穷，按第49.3节的特征函数极限，除以该标准差后趋单位正态。该推断是在已经固定 $a$、完成 $n\to\infty$ 的极限族内进行，不能无条件交换 $n\to\infty$ 与 $c\to\infty$；若原实验中直接令 $a=a_n\to\infty$，需另外控制协方差及分布近似误差。

</div>
