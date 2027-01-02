# 第九十八章　归一化 Laplacian 与可逆随机游走

归一化 Laplacian 由普通图 Laplacian 按顶点加权度数作对角合同变换得到。它是对称半正定矩阵，并与随机游走的转移矩阵通过对角相似变换相联系。本章证明归一化 Laplacian 的谱界与二分图判据，并建立可逆懒惰游走在加权范数下的谱收敛估计。

## 98.1 归一化方式及谱区间

仍考虑有限无向图，边权为严格正实数，顶点数 $n\ge2$，无自环。假定没有孤立顶点，使每个加权度数 $d_i>0$。记对称加权邻接矩阵为 $W$，其中 $W_{ij}$ 为连接不同顶点 $i,j$ 的边权之和，$W_{ii}=0$。顶点度数矩阵定义为
$$
D_v=\operatorname{diag}(d_1,\ldots,d_n),\qquad
d_i=\sum_{j=1}^n W_{ij}.
$$
该矩阵与第九十四章记作 $D$ 的边权对角矩阵不同。普通 Laplacian 为 $L=D_v-W$，定义归一化 Laplacian
$$
\mathcal L=D_v^{-1/2}LD_v^{-1/2}
=I-D_v^{-1/2}WD_v^{-1/2}.
\tag{98.1}
$$
对 $x\in\mathbb R^n$ 令 $p=D_v^{-1/2}x$，则
$$
x^\top\mathcal L x=\sum_{e:u\to v}w_e(p_u-p_v)^2\ge0.
\tag{98.2}
$$
此外 $\|x\|^2=p^\top D_vp=\sum_i d_i p_i^2$，所以
$$
\begin{aligned}
x^\top(2I-\mathcal L)x
&=2\sum_i d_i p_i^2-\sum_{e:u\to v}w_e(p_u-p_v)^2\\
&=\sum_{e:u\to v}w_e(p_u+p_v)^2\ge0.
\end{aligned}
\tag{98.3}
$$
因此 $\mathcal L$ 对称且 $0\preceq\mathcal L\preceq2I$，所有特征值都属于 $[0,2]$。

零空间条件为 $p$ 在每个连通分支上恒定（由 (98.2)），所以 $\mathcal L$ 的零特征值重数等于连通分支数。若图连通，其零特征向量可取 $D_v^{1/2}\mathbf1$，该向量不一定为常数向量。

## 98.2 谱上端点与二分图

本节进一步假定图连通。

**命题 98.1。** $2$ 是 $\mathcal L$ 的特征值，当且仅当图是二分图。

**证明。** 若 $2$ 为特征值，取非零特征向量 $x$，则 $x^\top(2I-\mathcal L)x=0$。由 (98.3)、边权正性及 $p=D_v^{-1/2}x$，每条边都满足
$$
p_u+p_v=0.
$$
因为图连通且 $p$ 不为零，由任一非零坐标沿路径应用该等式，知所有坐标的绝对值相同且非零，并且每条边的两个端点符号相反。因此正坐标顶点与负坐标顶点构成二分划分。

反之，若图为连通二分图，在两个二分顶点集上分别令 $p=1,-1$，则每条边的端点和为零。令 $x=D_v^{1/2}p$，由 (98.3) 有 $x^\top(2I-\mathcal L)x=0$。因 $2I-\mathcal L$ 正半定，二次型为零蕴含 $x$ 属于其核（可由正交谱分解验证），所以 $\mathcal L x=2x$。$\square$

若图不连通但各顶点度数为正，存在一个二分连通分支即足以使整个矩阵具有特征值 $2$；故对整个图使用上述判据需保留连通性假设。

## 98.3 边权随机游走的可逆性

定义按行归一化的转移矩阵
$$
P=D_v^{-1}W.
$$
其元素非负，每行和为一，故其元素表示从顶点 $i$ 迁移到顶点 $j$ 的转移概率 $P_{ij}$。它对列函数 $f$ 的作用是
$$
(Pf)_i=\sum_jP_{ij}f_j.
$$
矩阵 $P$ 一般并不对称，但
$$
D_v^{1/2}P D_v^{-1/2}
=D_v^{-1/2}WD_v^{-1/2}=I-\mathcal L.
\tag{98.4}
$$
等式右端对称，故 $P$ 可相似对角化，所有特征值为 $1-\theta_j$，其中 $0=\theta_1\le\theta_2\le\cdots\le\theta_n\le2$ 是 $\mathcal L$ 的谱。特别地，在连通图中 $\theta_2>0$。

定义度数归一化的概率权重
$$
\pi_i=\frac{d_i}{\sum_jd_j}.
$$
对任意 $i,j$，
$$
\pi_i P_{ij}=\frac{W_{ij}}{\sum_k d_k}
=\pi_jP_{ji}.
\tag{98.5}
$$
该条件称为详细平衡，表示平稳权重下两方向的概率流相等。对 $i$ 求和，利用 $P$ 的行和为一，得 $\pi^\top P=\pi^\top$，因此 $\pi$ 是平稳分布。详细平衡也使 $P$ 在加权内积
$$
\langle f,g\rangle_\pi=\sum_i\pi_i f_i g_i
$$
下自伴，因为由 (98.5) 交换求和下标可得 $\langle f,Pg\rangle_\pi=\langle Pf,g\rangle_\pi$。在连通情形，特征值 $1$ 的重数一，故任何平稳概率向量均为 $\pi$。

## 98.4 懒惰游走的谱收敛

由于 $P$ 的最小特征值可能为 $-1$，反复应用 $P$ 未必收敛。例如二分图的转移矩阵具有这一特征值。为消除这种周期性，定义懒惰转移矩阵
$$
\widetilde P=(I+P)/2.
$$
它仍为行随机矩阵，且保持同一平稳分布与详细平衡，对应的特征值为 $1-\theta_j/2\in[0,1]$。

**定理 98.2。** 若图连通，记 $\bar f_\pi=\sum_i\pi_i f_i$，则对每个实列函数 $f$ 和整数 $t\ge0$，
$$
\left\|\widetilde P^t f-\bar f_\pi\mathbf1\right\|_\pi
\le (1-\theta_2/2)^t\left\|f-\bar f_\pi\mathbf1\right\|_\pi,
\tag{98.6}
$$
其中 $\|g\|_\pi^2=\sum_i\pi_i g_i^2$，若底数为零、$t=0$ 将右侧幂解释为 $1$。

**证明。** 在加权内积下，$\mathbf1$ 的范数为一，且是 $\widetilde P$ 的特征值 $1$ 的单位特征向量。由详细平衡和正定加权内积下的谱定理，可取一组正交归一特征基 $(\mathbf1,v_2,\ldots,v_n)$。把 $f$ 展开为 $\bar f_\pi\mathbf1+\sum_{j=2}^n a_jv_j$。由于谱值 $1-\theta_j/2$ 非负且不超过 $1-\theta_2/2$，
$$
\left\|\widetilde P^t f-\bar f_\pi\mathbf1\right\|_\pi^2
=\sum_{j=2}^n a_j^2(1-\theta_j/2)^{2t}
\le(1-\theta_2/2)^{2t}\sum_{j=2}^n a_j^2.
$$
求和项即右式中的初始误差范数平方，故开方即得结论。连通性蕴含 $\theta_2>0$，所以当 $t\to\infty$ 时该上界趋于零。$\square$

上述估计适用于列函数迭代的 $\pi$ 加权范数。逐点误差与分布的总变差属于不同度量，需另行建立相应的范数估计。

## 习题

<div data-mb-exercise="ch98-ex01">

**98.1** 对三顶点无权路径 $1-2-3$，写出顶点度数矩阵和归一化 Laplacian，求三个特征值，验证 $2$ 的出现符合二分图条件。

</div>

<div data-mb-exercise="ch98-ex02">

**98.2** 对无权三角形，计算归一化 Laplacian 的全部特征值，并说明为何其谱中不含 $2$。比较它和普通 Laplacian 的代数连通度。

</div>

<div data-mb-exercise="ch98-ex03">

**98.3** 对三顶点无权路径，写出转移矩阵 $P$ 和平稳权重 $\pi$，逐一验证相邻顶点间的详细平衡，并核对 $\pi^\top P=\pi^\top$。

</div>

<div data-mb-exercise="ch98-ex04">

**98.4** 对三顶点无权路径的懒惰转移矩阵 $\widetilde P$，求全部特征值。取 $f=(1,0,-1)^\top$，计算 $\widetilde P^t f$ 并检验 (98.6) 是否达到等号。

</div>

<div data-mb-exercise="ch98-ex05">

**98.5** 考虑两顶点间只有一条正权边的图，求普通转移矩阵和懒惰转移矩阵。解释普通游走为什么未必收敛，而任何初始实列函数经一次懒惰转移后已经成为平衡常数。

</div>
