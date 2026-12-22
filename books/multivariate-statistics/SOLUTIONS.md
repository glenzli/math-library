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
