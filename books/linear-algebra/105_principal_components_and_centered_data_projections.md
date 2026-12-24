# 第一百零五章　主成分与中心化数据的最优投影

给定一批高维向量，若只能保留有限个共同方向，怎样选取一个低维子空间以减少整体投影误差？如果各个方向任意选取，每个向量的单独投影当然很容易计算，但最优子空间必须考虑全部点的几何结构。将点集中心化之后，协方差矩阵的谱恰好提供了答案。本章从投影误差的迹表示推导主成分的最优性，并区分最优子空间何时唯一、如何通过较小的 Gram 矩阵计算同样的正谱方向。

## 105.1 中心化数据与残差目标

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
这是对称正半定矩阵。本章用 $1/n$ 的平均因子来定义经验平方误差；若改成 $1/(n-1)$（$n>1$），只会整体缩放协方差的特征值，不改变特征方向。

若 $U\subseteq\mathbb R^m$ 为 $k$ 维线性子空间，$0\le k\le m$，记其欧氏正交投影为 $P_U$。我们希望用 $\bar x+P_Uy_i$ 近似原始数据 $x_i$，对应总误差
$$
\mathcal E(U)=\sum_{i=1}^n\|y_i-P_U y_i\|_2^2.
$$
根据正交投影的勾股等式，$\mathcal E(U)$ 等于总平方离散量减去保留能量：
$$
\begin{aligned}
\mathcal E(U)
&=\sum_i\|y_i\|^2-\sum_i\|P_U y_i\|^2\\
&=n\operatorname{tr}C-n\operatorname{tr}(P_U C).
\end{aligned}
\tag{105.1}
$$
因此最小误差等价于在所有 $k$ 维正交投影中最大化 $\operatorname{tr}(P_U C)$。

## 105.2 主成分的最优性

令经验协方差矩阵的特征值按非增次序排列为
$$
\lambda_1\ge\lambda_2\ge\cdots\ge\lambda_m\ge0,
$$
并取对应的实正交归一特征基 $u_1,\ldots,u_m$。

**定理 105.1。** 对 $0\le k\le m$，最小总平方投影误差为
$$
\min_{\dim U=k}\mathcal E(U)=n\sum_{j=k+1}^m\lambda_j.
\tag{105.2}
$$
可取前 $k$ 个最高特征值的特征方向所张成的空间 $U_*=\operatorname{span}(u_1,\ldots,u_k)$。

**证明。** 对任意 $k$ 维正交投影 $P=P_U$，令 $w_j=u_j^\top P u_j=\|Pu_j\|^2$。每个 $w_j\in[0,1]$，且由于迹在正交基下不变，$\sum_jw_j=\operatorname{tr}P=k$。于是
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
取 $P=P_{U_*}$ 时，前 $k$ 个 $w_j$ 恰为一而其余为零，所以达到等号。若 $k=0$ 或 $m$，唯一可能的子空间分别为零空间或整个空间，公式也成立。最后代入 (105.1) 得 (105.2)。$\square$

将这样由最高特征值方向组成的最优子空间称为 $k$ 维主成分子空间，坐标值 $u_j^\top y_i$ 称为对应方向上数据的主成分得分。

**命题 105.2（唯一性与谱隙）。** 若 $1\le k<m$ 且 $\lambda_k>\lambda_{k+1}$，则最优子空间唯一，为 $U_*$。

**证明。** 若某个 $P_U$ 同样达到最优，从定理证明中的估计知 $\sum_{j>k}w_j=0$，因此所有 $j>k$ 有 $w_j=0$。又 $\sum_jw_j=k$ 且 $w_j\le1$，推出前 $k$ 个 $w_j=1$。对正交投影，$\|Pu_j\|^2=1=\|u_j\|^2$ 意味着 $u_j=Pu_j\in U$。所以 $U$ 包含 $u_1,\ldots,u_k$，而两者同为 $k$ 维，$U=U_*$。$\square$

若分界处特征值相等，则主成分子空间可能不唯一，不能把某一组由计算程序输出的特征向量当成唯一答案。例如 $C$ 为单位矩阵时，所有同维子空间保留的能量相同。

## 105.3 若允许选择任意仿射子空间

在 $\mathbb R^m$ 中，任意方向空间为 $U$ 的 $k$ 维仿射子空间可以写为 $a+U$。到该仿射子空间的点距平方为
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
固定方向 $U$ 时，第二项最小值为零，恰当于 $\bar x-a\in U$，即该仿射子空间包含质心。因此任意方向下都应使最优仿射子空间穿过质心，然后按定理 105.1 优化方向。由此中心化不是任意的习惯步骤，而是从仿射拟合问题自然推导得到。

## 105.4 通过数据 Gram 矩阵计算主成分

若维数 $m$ 较大而数据个数 $n$ 较小，另一种做法是先研究较小的 $n$ 阶矩阵
$$
G=\frac1nY^\top Y.
$$
它是中心化数据的 Gram 矩阵乘以比例 $1/n$。

**命题 105.3。** $C$ 与 $G$ 具有相同的非零特征值及重数。若 $Gv=\lambda v$、$\|v\|=1$、$\lambda>0$，则
$$
u=\frac{Yv}{\sqrt{n\lambda}}
\tag{105.4}
$$
是 $C$ 的对应单位特征向量。反过来，若 $Cu=\lambda u$、$\|u\|=1$、$\lambda>0$，则 $v=Y^\top u/\sqrt{n\lambda}$ 是 $G$ 的对应单位特征向量。

**证明。** 利用 $CY=YG$，得 $C(Yv)=\lambda Yv$。又 $\|Yv\|^2=n v^\top Gv=n\lambda>0$，所以 (105.4) 给单位特征向量。在反向使用 $GY^\top=Y^\top C$ 和同样的范数计算即可。对固定 $\lambda>0$，这两个映射互逆：例如将 $u=Yv/\sqrt{n\lambda}$ 再送回得到 $Y^\top Yv/(n\lambda)=v$，故两特征空间维数相同。由于 $C,G$ 都实对称，它们在这一个非零特征值上的代数重数也相同。$\square$

这既能连接协方差谱与 Gram 谱，又提醒我们两种矩阵大小不同，因此零特征值的重数一般并不相同。数据中心化还保证 $Y\mathbf1=0$，所以 $G$ 始终有一个常数核方向。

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
