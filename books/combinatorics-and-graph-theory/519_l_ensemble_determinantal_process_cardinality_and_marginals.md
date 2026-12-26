# 第五百一十九章　一般行列式系综的配分与随机基数：一个半正定矩阵如何规定全部子集概率？

前两章介绍的投影行列式过程总是选择固定数量的元素，因为核的特征值只有零和一。但是在不少组合问题中，集合的大小也需要由分布自己决定：例如在若干可能元素中挑选一个既有代表性又不过于冗余的子集，并不事先指定恰好挑选多少项。此时可以将每个子集的行列式直接用来定义权重，再用一个完整矩阵的行列式归一化。这个构造称为行列式过程的 L 系综。本章从实对称半正定矩阵开始，证明其配分函数、包含概率核、成对协方差以及集合大小的精确分布。特别地，原集合中的元素并不是独立被选中，但整个集合的大小却具有一个独立 Bernoulli 和的分布描述，这个看似矛盾的事实来源于谱变量与元素变量之间的区别。

## 519.1 半正定主子式定义完整概率分布

设有限底集 $E=[d]$，其中 $d\ge1$，给定实对称半正定矩阵 $L\in\mathbb R^{d\times d}$。对任意子集 $S\subseteq E$，记 $L_S$ 为相应主子矩阵，约定 $\det L_\varnothing=1$。因为主子矩阵仍半正定，所有主子式都非负，可定义随机集合 $X$ 的概率

$$
 \Pr(X=S)=\frac{\det L_S}{Z},\qquad
 Z=\sum_{S\subseteq E}\det L_S.
 \tag{519.1}
$$

包含空集那一项就保证 $Z\ge1$。由第 517 章采用的主子式展开，把其中的全部变量取为 1，得到

$$
 Z=\det(I_d+L).
 \tag{519.2}
$$

由于 $L$ 半正定，$I_d+L$ 正定，行列式严格为正。因此不必枚举 $2^d$ 个集合就能归一化整份概率分布。

称式（519.1）为 $L$ 系综（L-ensemble）。这里的矩阵符号 $L$ 与此前在线学习的累计损失记号无关。如果 $L$ 是某个实向量列组 $u_1,\ldots,u_d$ 的 Gram 矩阵，即 $L_{ij}=\langle u_i,u_j\rangle$，那么 $\det L_S$ 就是选出的向量组的体积平方；若所选向量线性相关，权重为零。对角值体现单个向量的长度平方，而非对角值的相关性会改变共同选择的体积。

一般 L 系综允许随机基数，包括空集。第 517 章的固定秩投影分布不是直接将某个有限 $L$ 代入这一式就得到的，因为任何有限半正定 $L$ 都给空集正概率。我们下面将得到更一般的包含概率核，可以同时描述这两种类型。

## 519.2 从 L 系综到包含概率核

设 $D_z=\operatorname{diag}(z_1,\ldots,z_d)$。应用主子式展开可得随机集合的生成函数

$$
 \mathbb E\prod_{i\in X}(1+z_i)
 =\frac{\det(I_d+(I_d+D_z)L)}{\det(I_d+L)}.
 \tag{519.3}
$$

因为展开分子后，集合 $S$ 的主子式项恰为 $\det L_S\prod_{i\in S}(1+z_i)$。将分子矩阵写成 $I_d+L+D_z L$，右乘 $(I_d+L)^{-1}$，并利用行列式的乘法性，得到

$$
 \mathbb E\prod_{i\in X}(1+z_i)
 =\det(I_d+D_z K),\qquad
 K=L(I_d+L)^{-1}.
 \tag{519.4}
$$

**定理 519.1（L 系综的边际核）**　对于任意 $A\subseteq E$，

$$
 \Pr(A\subseteq X)=\det K_A,\qquad K=L(I_d+L)^{-1}.
 \tag{519.5}
$$

**证明**　式（519.3）至（519.4）给多项式恒等式。左端展开后，单项式 $\prod_{i\in A}z_i$ 的系数恰好是包含事件 $A\subseteq X$ 的概率；右端由主子式展开，其系数为 $\det K_A$。比较相同系数即得结论。

若 $L=U\operatorname{diag}(\lambda_1,\ldots,\lambda_d)U^{\mathsf T}$ 为正交谱分解，其中 $\lambda_j\ge0$ 且 $U^{\mathsf T}U=I_d$，那么

$$
 K=U\operatorname{diag}(\theta_1,\ldots,\theta_d)U^{\mathsf T},
 \qquad\theta_j=\frac{\lambda_j}{1+\lambda_j}\in[0,1).
 \tag{519.6}
$$

因此 $K$ 对称，且 $K$ 与 $I_d-K$ 都半正定，这说明其主子式和对角值的概率解释与谱性质一致。通常 $K$ 不再是投影：只要某 $\lambda_j>0$，相应的 $\theta_j$ 就严格介于 0 与 1 之间，因而 $K^2\ne K$。反过来，若某对称 $K$ 的全部特征值都位于 $[0,1)$，则 $L=K(I-K)^{-1}$ 是半正定矩阵，且能还原此 $K$。若有特征值等于 1，则这个逆变换不再能作为有限 L 系综直接定义，但对应的行列式随机集仍可用下一章的谱混合构造。

## 519.3 包含概率与成对协方差

令 $I_i=\mathbf1_{\{i\in X\}}$。取 $A$ 为单点及双点，和固定投影情形一样有

$$
 \mathbb E I_i=K_{ii},\qquad
 \Pr(i,j\in X)=K_{ii}K_{jj}-K_{ij}^2\quad(i\ne j).
$$

因此 $\operatorname{Cov}(I_i,I_j)=-K_{ij}^2\le0$，这不需要 $K$ 幂等。若 $L$ 是对角矩阵，则 $K$ 也是对角矩阵，此时（519.1）的完整集合概率分别按元素因子分解，确实是相互独立的 Bernoulli 包含变量：

$$
 \Pr(X=S)=\prod_{i\in S}\frac{\lambda_i}{1+\lambda_i}
          \prod_{i\notin S}\frac1{1+\lambda_i}.
$$

但非对角时通常不是这样。对个别边际作独立抽取，即便它们的期望总数正确，也会错误地计算成对包含概率，更不会自动保留所有主子式包含概率。

例如取

$$
 L=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$

其特征值为 1 与 3，四个子集的行列式权重依次为空集 1、两个单点各为 2、双点为 3，所以 $Z=8$。由 $K=I-(I+L)^{-1}$ 得

$$
 K=\frac18\begin{pmatrix}5&1\\1&5\end{pmatrix}.
$$

两个元素各自的边际均为 $5/8$，但一起被选中的概率为 $3/8$，低于独立选取时的 $25/64$，协方差为 $-1/64$。完全知道边际仍不足以独立抽样恢复正确的集合。

## 519.4 随机集合大小的生成函数

将式（519.3）中所有 $z_i$ 统一取为 $z-1$，即可得到随机变量 $|X|$ 的概率生成函数：

$$
 \begin{aligned}
 \mathbb E z^{|X|}
 &=\frac{\det(I_d+zL)}{\det(I_d+L)}
 =\prod_{j=1}^d\frac{1+z\lambda_j}{1+\lambda_j}\\
 &=\prod_{j=1}^d((1-\theta_j)+\theta_j z).
 \end{aligned}
 \tag{519.7}
$$

最后一积恰是相互独立的 Bernoulli 随机变量 $B_j\sim\operatorname{Ber}(\theta_j)$ 的和的概率生成函数。两个非负整数值随机变量若概率生成多项式相同，则各幂系数相同，所以有分布恒等式

$$
 |X|\overset{d}{=}\sum_{j=1}^d B_j.
 \tag{519.8}
$$

这里的独立变量对应 L 或 K 的谱方向索引，而不是原底集元素编号。虽然这些索引数目同为 $d$，但可以经正交变换混合，不能将式（519.8）解释为 $X$ 的原坐标独立包含。第 520 章将补充这组谱变量如何成为完整集合采样算法的一部分。

由式（519.8）可得随机基数的期望和方差

$$
 \mathbb E|X|=\sum_j\theta_j=\operatorname{tr}K,\qquad
 \operatorname{Var}|X|=\sum_j\theta_j(1-\theta_j)
 =\operatorname{tr}(K-K^2).
 \tag{519.9}
$$

方差式也可由前节成对协方差检查：$\sum_i K_{ii}(1-K_{ii})-2\sum_{i<j}K_{ij}^2=\operatorname{tr}K-\operatorname{tr}K^2$。例如固定大小的投影核满足 $K^2=K$，方差恰为零，而一般 L 系综通常具有正的大小方差。因为 $\theta_j\in[0,1)$，在至少一个正特征值时，相应 Bernoulli 方差严格正；所以非零有限 L 系综不可能总选择一个固定的非零大小。

## 519.5 缩放与固定大小配分

乘正因子 $\tau>0$ 得 $L'=\tau L$。由于 $\det(\tau L)_S=\tau^{|S|}\det L_S$，增大 $\tau$ 会单调增大谱包含参数 $\tau\lambda_j/(1+\tau\lambda_j)$，从而单调增大期望选中数量。若至少有一个 $\lambda_j>0$，则

$$
 \mathbb E_{\tau}|X|=\sum_j\frac{\tau\lambda_j}{1+\tau\lambda_j}
$$

关于 $\tau$ 连续严格增加，当 $\tau$ 从零变到无穷大时，该值从 0 趋向 $L$ 的秩。但在有限 $\tau$ 下，这只调节期望大小，不能保证每次抽样的大小恰等于预期。

由式（519.7）还可读出固定大小 $k$ 的权重和：

$$
 Z_k=\sum_{|S|=k}\det L_S
 =[z^k]\det(I+zL)=e_k(\lambda_1,\ldots,\lambda_d).
 \tag{519.10}
$$

若 $0\le k\le\operatorname{rank}L$，这一基本对称多项式严格为正；超过秩时全体相应主子式为零，不存在以给定行列式为权重的该大小分布。条件于 $|X|=k$，概率变为 $\Pr(X=S\mid |X|=k)=\det L_S/Z_k$（$|S|=k$）。本章只证明了这层分布的归一化与基数规律，下一章将给出不用反复拒绝其它大小结果的精确谱采样。

## 519.6 习题

<div data-mb-exercise="ch519-ex01">

令 $L=\operatorname{diag}(1,2,0)$。计算 $Z$、边际核 $K$、空集概率和随机集合大小的期望、方差。

</div>

<div data-mb-exercise="ch519-ex02">

对于本章矩阵 $L=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，直接从四种集合概率计算随机大小的期望与方差，并用两个谱参数核对答案。

</div>

<div data-mb-exercise="ch519-ex03">

证明若 $L$ 的特征值是 $(0,2,3)$，则至多两个元素会被选中，且恰选两个元素的概率为 $1/2$。

</div>

<div data-mb-exercise="ch519-ex04">

令 $L$ 的两个正特征值均为 1，其余特征值为零。求缩放 $\tau>0$ 使期望集合大小恰为 1，并计算此时集合大小的方差。是否每次都恰选一个元素？

</div>

<div data-mb-exercise="ch519-ex05">

给定 $K=\operatorname{diag}(1/2,3/4,0)$，计算能产生该核的半正定矩阵 $L$，并求空集概率与恰选两个元素的概率。

</div>
