# 第一百零五章　主成分分析与最优平方投影

主成分分析研究有限数据集在给定维数的仿射子空间上的最小总平方投影误差。中心化后，经验协方差矩阵的谱决定最优方向及最小误差。本章由投影误差的迹表示证明最优性和谱隙唯一性判据，并给出从数据 Gram 矩阵的非零特征方向构造协方差特征向量的方法。

## 105.1 经验协方差与平方投影误差

固定 $n\ge1$ 个数据向量 $x_1,\ldots,x_n\in\mathbb R^m$（$m\ge1$），令
$$
\bar x=\frac1n\sum_{i=1}^n x_i,\qquad y_i=x_i-\bar x,\qquad
Y=(y_1\ \cdots\ y_n)\in\mathbb R^{m\times n}.
$$
定义经验协方差矩阵
$$
C=\frac1nYY^\top
=\frac1n\sum_{i=1}^n y_i y_i^\top.
$$
这是对称正半定矩阵。本章经验协方差采用 $1/n$ 的归一化因子；若改成 $1/(n-1)$（$n>1$），仅对所有协方差特征值作同一比例的缩放，不改变特征方向。

若 $U\subseteq\mathbb R^m$ 为 $k$ 维线性子空间，$0\le k\le m$，记到该子空间的欧氏正交投影为 $P_U$。以 $\bar x+P_Uy_i$ 作为原始数据 $x_i$ 的投影近似，相应总平方误差为
$$
\mathcal E(U)=\sum_{i=1}^n\|y_i-P_U y_i\|_2^2.
$$
由正交投影的勾股恒等式，$\mathcal E(U)$ 等于中心化数据总平方范数减去投影后的平方范数之和。又由 $P_U^\top=P_U=P_U^2$ 与迹的循环性质，$\|P_Uy_i\|^2=y_i^\top P_Uy_i=\operatorname{tr}(P_Uy_i y_i^\top)$，对数据索引求和即可得到：
$$
\begin{aligned}
\mathcal E(U)
&=\sum_i\|y_i\|^2-\sum_i\|P_U y_i\|^2\\
&=n\operatorname{tr}C-n\operatorname{tr}(P_U C).
\end{aligned}
\tag{105.1}
$$
因此最小误差等价于在所有秩为 $k$ 的正交投影矩阵中最大化 $\operatorname{tr}(P_U C)$。

## 105.2 主成分子空间的最优性与唯一性

令经验协方差矩阵的特征值按非增次序排列为
$$
\lambda_1\ge\lambda_2\ge\cdots\ge\lambda_m\ge0,
$$
并取对应的实正交归一特征基 $u_1,\ldots,u_m$。

**定理 105.1（主成分投影的最优性）。** 对 $0\le k\le m$，最小总平方投影误差为
$$
\min_{\dim U=k}\mathcal E(U)=n\sum_{j=k+1}^m\lambda_j.
\tag{105.2}
$$
可取由前 $k$ 个特征向量张成的空间 $U_*=\operatorname{span}(u_1,\ldots,u_k)$ 为最优子空间。

**证明。** 对任意 $k$ 维正交投影 $P=P_U$，令 $w_j=u_j^\top P u_j=\|Pu_j\|^2$。每个 $w_j\in[0,1]$，且由迹的基不变性，$\sum_jw_j=\operatorname{tr}P=k$。于是
$$
\operatorname{tr}(PC)=\sum_{j=1}^m\lambda_jw_j.
$$
若 $1\le k<m$，注意
$$
\sum_{j\le k}(1-w_j)=\sum_{j>k}w_j.
$$
故
$$
\begin{aligned}
\sum_{j=1}^k\lambda_j-\operatorname{tr}(PC)
&=\sum_{j\le k}\lambda_j(1-w_j)-\sum_{j>k}\lambda_jw_j\\
&\ge(\lambda_k-\lambda_{k+1})\sum_{j>k}w_j\ge0.
\end{aligned}
$$
取 $P=P_{U_*}$ 时，前 $k$ 个 $w_j$ 均为一、其余均为零，故达到等号。若 $k=0$ 或 $m$，唯一可能的子空间分别为零空间或整个空间，公式也成立。代入 (105.1) 得 (105.2)。$\square$

称由相应数目的最大特征值对应的特征向量张成的最优子空间为 $k$ 维主成分子空间，坐标值 $u_j^\top y_i$ 称为对应方向上数据的主成分得分。

**命题 105.2（唯一性与谱隙）。** 若 $1\le k<m$ 且 $\lambda_k>\lambda_{k+1}$，则最优子空间唯一，为 $U_*$。

**证明。** 若某个 $P_U$ 同样达到最优，由定理证明中的估计知 $\sum_{j>k}w_j=0$，因此所有 $j>k$ 有 $w_j=0$。又 $\sum_jw_j=k$ 且 $w_j\le1$，推出前 $k$ 个 $w_j=1$。对正交投影，$\|Pu_j\|^2=1=\|u_j\|^2$ 蕴含 $u_j=Pu_j\in U$。所以 $U$ 包含 $u_1,\ldots,u_k$，且两者均为 $k$ 维，$U=U_*$。$\square$

对 $1\le k<m$，若 $\lambda_k=\lambda_{k+1}$，则将 $U_*$ 中的 $u_k$ 替换为 $u_{k+1}$，所得不同的 $k$ 维子空间保留相同的特征值和，故同样最优。因此此范围内最优方向空间唯一当且仅当分界谱隙严格为正。更具体地，令 $\tau=\lambda_k$；利用 $\sum_{j\le k}(1-w_j)=\sum_{j>k}w_j$，迹的损失正好等于 $\sum_{j\le k}(\lambda_j-\tau)(1-w_j)+\sum_{j>k}(\tau-\lambda_j)w_j$。各项非负，故达到最优当且仅当包含所有特征值严格大于 $\tau$ 的特征方向，并与所有特征值严格小于 $\tau$ 的特征方向正交。其余所需维数可在 $\tau$ 的特征空间内选取。例如 $C$ 为单位矩阵时，任意同维子空间均最优。

## 105.3 仿射最小二乘与质心

在 $\mathbb R^m$ 中，任一方向空间为 $U$ 的 $k$ 维仿射子空间可以写为 $a+U$。点到该仿射子空间的距离平方为
$$
\operatorname{dist}(x_i,a+U)^2
=\|(I-P_U)(x_i-a)\|^2.
$$
把 $x_i-a=y_i+(\bar x-a)$ 代入并求和。由于 $\sum_i y_i=0$，交叉项的总和为零，所以
$$
\sum_i\operatorname{dist}(x_i,a+U)^2
=\mathcal E(U)+n\|(I-P_U)(\bar x-a)\|^2.
\tag{105.3}
$$
固定方向 $U$ 时，第二项的最小值为零，当且仅当 $\bar x-a\in U$，即该仿射子空间包含质心。因此对固定方向而言，最优仿射子空间必须经过质心；再由定理 105.1 确定最优方向。中心化由仿射最小二乘问题导出。

![固定水平拟合方向的两条平行线。数据点为(0,2)、(2,0)、(4,1)，质心为(2,1)；经过质心的直线总平方误差为2，平移一单位后的总平方误差为5。](assets/pca-fixed-affine-direction.svg)

图 105.1　固定仿射方向时的最优平移。图中固定水平方向，三个数据点的质心为 (2,1)；经过质心的直线的残差平方和为 2，偏置一单位的平行直线的残差平方和为 5。差值 3 对应式 (105.3) 的额外平移误差项。图仅比较同方向的平行直线。

## 105.4 数据 Gram 矩阵与主成分谱

若维数 $m$ 较大而数据个数 $n$ 较小，可先求较小的 $n$ 阶矩阵
$$
G=\frac1nY^\top Y.
$$
该矩阵为中心化数据 Gram 矩阵乘以 $1/n$。

**命题 105.3（协方差矩阵与数据 Gram 矩阵的非零谱）。** $C$ 与 $G$ 具有相同的非零特征值及重数。若 $Gv=\lambda v$、$\|v\|=1$、$\lambda>0$，则
$$
u=\frac{Yv}{\sqrt{n\lambda}}
\tag{105.4}
$$
是 $C$ 的对应单位特征向量。反过来，若 $Cu=\lambda u$、$\|u\|=1$、$\lambda>0$，则 $v=Y^\top u/\sqrt{n\lambda}$ 是 $G$ 的对应单位特征向量。

**证明。** 利用 $CY=YG$，得 $C(Yv)=\lambda Yv$。又 $\|Yv\|^2=n v^\top Gv=n\lambda>0$，故 (105.4) 给出单位特征向量。反向结论由 $GY^\top=Y^\top C$ 及相同的范数计算得到。对固定 $\lambda>0$，这两个映射互逆：例如将 $u=Yv/\sqrt{n\lambda}$ 代回反向公式得到 $Y^\top Yv/(n\lambda)=v$，故两特征空间维数相同。由于 $C,G$ 都实对称，它们对应此非零特征值的代数重数也相同。$\square$

协方差矩阵与数据 Gram 矩阵的非零谱一致，但两者阶数可能不同，故零特征值的重数一般不同。数据中心化还保证 $Y\mathbf1=0$，所以 $G$ 始终有一个常数核方向。

## 习题

<div data-mb-exercise="ch105-ex01">

**105.1** 对四个平面点 $(2,0),(-2,0),(0,1),(0,-1)$，求质心、经验协方差及最佳一维主成分方向，并计算最小总平方投影误差。

</div>

<div data-mb-exercise="ch105-ex02">

**105.2** 对正方形的四个顶点 $(0,0),(2,0),(0,2),(2,2)$，计算中心化协方差，证明任意一维方向都达到相同的最优误差，并求误差值。

</div>

<div data-mb-exercise="ch105-ex03">

**105.3** 设已中心化的数据列矩阵为 $Y=\begin{pmatrix}1&-1&0\\0&1&-1\end{pmatrix}$。求协方差的特征值、最佳一维主成分及其残差平方和，判断方向空间是否唯一。

</div>

<div data-mb-exercise="ch105-ex04">

**105.4** 对一维中心化数据 $Y=(-1,0,1)$，计算协方差矩阵和数据 Gram 矩阵，求 Gram 矩阵非零特征向量，并应用 (105.4) 核验相应主成分。

</div>

<div data-mb-exercise="ch105-ex05">

**105.5** 对两个点 $(0,1),(2,1)$，先固定水平直线方向，求最佳仿射直线的位置和误差。再选择同方向但不经过质心的直线 $y=0$，核对 (105.3) 给出的额外平方误差。

</div>
