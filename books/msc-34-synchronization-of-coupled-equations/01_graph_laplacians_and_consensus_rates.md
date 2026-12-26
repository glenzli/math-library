# 第一章　图 Laplace 量与共识速率

假设三个节点依次连成一条路径，每个节点都把与邻居的差用来调整自己的读数。两条边作用相同，整体的平均值不会变，但不同方向的分歧可能缩小得很快，也可能拖得很久。将每条边的差平方后按权相加，可以找到读数变化时真正损耗的量。再用图矩阵的特征值分辨这些模式，就能算出最慢的速度，并知道断开哪类联系会留下不能消掉的差。

## 1.1 将每条边的平方差加起来

取 $N\ge2$ 个节点，权重 $w_{ij}=w_{ji}\ge0$，且 $w_{ii}=0$。当 $w_{ij}>0$，就在 $i,j$ 之间画一条边。若任意两节点可经正权边相连，则称图连通。定义图 Laplace 矩阵 $\mathcal L$ 对 $z\in\mathbb R^N$ 的作用为

$$
(\mathcal L z)_i=\sum_{j=1}^N w_{ij}(z_i-z_j).
$$

记 $\mathbf 1=(1,\ldots,1)^{\mathsf T}$，用 $\bar z=N^{-1}\sum_i z_i$ 表示算术平均。$\mathcal L$ 对称且 $\mathcal L\mathbf 1=0$。对每个 $z$，将求和中 $(i,j)$ 与 $(j,i)$ 配对，得到

$$
z^{\mathsf T}\mathcal L z
=\sum_{1\le i<j\le N}w_{ij}(z_i-z_j)^2.
\tag{1.1}
$$

若 $z_i$ 在每个连通分支上恒定，$\mathcal L z=0$。反过来，若 $\mathcal L z=0$，式 (1.1) 要求每条正权边的两端值相等，沿路径便知 $z$ 在每个连通分支上恒定。特别地，连通时 $\ker\mathcal L=\operatorname{span}\{\mathbf 1\}$。

<a id="synchronization-graph-laplacian-gap"></a>

**命题 1.1（连通图的谱隙控制分歧）。** 对连通图，将 $\mathcal L$ 的特征值递增编号为 $0=\lambda_1<\lambda_2\le\cdots\le\lambda_N$。则

$$
z^{\mathsf T}\mathcal L z
\ge \lambda_2\sum_{i=1}^N(z_i-\bar z)^2.
\tag{1.2}
$$

常数 $\lambda_2$ 最优。若每个 $z_i$ 是 $\mathbb R^d$ 中的向量，则仍有

$$
\sum_{i<j}w_{ij}|z_i-z_j|^2
\ge\lambda_2\sum_i|z_i-\bar z|^2,\qquad
\bar z=N^{-1}\sum_i z_i .
$$

**证明。** 将 $z$ 分解为 $\bar z\mathbf1$ 和与 $\mathbf1$ 正交的余项。实对称矩阵的正交特征基在后一空间中只含特征值 $\lambda_2,\ldots,\lambda_N$，故可逐项比较二次型与范数平方。取 $\lambda_2$ 的单位特征向量即可取等。对 $\mathbb R^d$ 值数据，在每个坐标分别使用标量式，再相加，得到矢量式。$\square$

## 1.2 平均留下，分歧按特征模态消失

给定耦合强度 $\kappa>0$，令节点状态满足线性共识方程

$$
\dot z_i(t)=\kappa\sum_j w_{ij}(z_j(t)-z_i(t)),\qquad
z_i(0)=z_i^0 .
\tag{1.3}
$$

右端是有限维线性映射，因此所有初值都给出唯一的整体解。标量问题写成 $\dot z=-\kappa\mathcal L z$，向量问题则对每个坐标都使用同一个矩阵。

<a id="synchronization-linear-sharp-consensus"></a>

**定理 1.2（精确的共识速率）。** 若图连通，则平均 $\bar z(t)=\bar z(0)$，且对每个 $t\ge0$，

$$
\left(\sum_i|z_i(t)-\bar z(0)|^2\right)^{1/2}
\le e^{-\kappa\lambda_2t}
\left(\sum_i|z_i^0-\bar z(0)|^2\right)^{1/2}.
\tag{1.4}
$$

指数 $\kappa\lambda_2$ 对所有初值的统一估计最优。若图不连通，每个分支只趋于该分支自己的初始平均。

**证明。** 两个节点的耦合项在求和时互相抵消，所以平均恒定。设初始分歧在正交特征基上写成 $\sum_{j=2}^N c_j v_j$。按 (1.3) 各模态独立满足 $\dot c_j(t)=-\kappa\lambda_j c_j(t)$，于是解的分歧为 $\sum_{j=2}^N c_j e^{-\kappa\lambda_jt}v_j$，取平方和得 (1.4)。若初值只含 $\lambda_2$ 的特征向量，则每个时刻都取等。对向量状态，逐坐标把平方估计相加。断图时，不同分支的方程互相独立，对每个至少含两点的分支应用连通结论，孤立点则保持初值。$\square$

也可以直接观察分歧能量。令 $E(t)=\tfrac12\sum_i|z_i(t)-\bar z(0)|^2$，微分后由 (1.1) 得

$$
E'(t)=-\kappa\sum_{i<j}w_{ij}|z_i(t)-z_j(t)|^2.
$$

结合 (1.2) 得 $E'\le-2\kappa\lambda_2 E$。这个论证不会逐个解开全部模态，却适合下一章在每个节点都加入非线性。

例如两个节点以权重 $w>0$ 相连，则 $\lambda_2=2w$。初值为 $a,b$ 时，平均始终是 $(a+b)/2$，其差恰为 $(a-b)e^{-2\kappa wt}$。边权越大，同样的分歧缩小所需的时间越短。

## 习题

<div data-mb-exercise="soc-01-three-path">

**1.1** 对三节点路径 $1-2-3$，令两个边权均为一。写出 $\mathcal L$ 的三个特征值与各一个对应特征向量。以初值 $(1,0,-1)^{\mathsf T}$ 求解 (1.3)。

</div>

<div data-mb-exercise="soc-01-complete-graph">

**1.2** 对 $N$ 节点完全图，设各边权均为 $w>0$。写出每个节点相对于平均值的微分方程，从而求解并确认 $\lambda_2$。

</div>

<div data-mb-exercise="soc-01-disconnected">

**1.3** 三节点图中仅有边 $(1,2)$，权重为一。若初值为 $(3,1,-1)^{\mathsf T}$，求各节点随时间的状态与最终极限，说明为何全图平均没有决定极限。

</div>

<div data-mb-exercise="soc-01-adding-edges">

**1.4** 证明在连通图上增加某些边的权重时，$\lambda_2$ 不会降低。对三节点单位权完全图，仅把边 $(1,2)$ 的权重加一，证明 $\lambda_2$ 可以保持原值。

</div>

<div data-mb-exercise="soc-01-pairwise-decay">

**1.5** 将 (1.4) 转化成任意节点对之间的距离界，证明可以取统一因子 $\sqrt2$。用两个节点说明该因子对这个分歧范数是精确的。

</div>
