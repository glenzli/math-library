# 第三章　四面体 POVM、可行概率与协方差

三轴测量把独立副本分给三个不同方向，每个方向只记录正负两个结果。另一种做法是给所有副本同一种四结果测量。四个结果的概率之和为一，留下三个自由度。若四个测量效应在 Bloch 球上沿正四面体分布，就可以用这三个自由度恢复整个态。

本章先构造四面体测量，再直接在四个概率的空间里求出物理可行条件。最后把频数当成多项抽样，计算对应的 Bloch 向量协方差，并用很少的虚构样本检验频数反演可能离开物理可行域的情形。

## 3.1 四个效应与信息完备性

有限结果 POVM 由一组正半定算符 $E_i$ 构成，满足 $\sum_i E_i=I$。在态 $\rho$ 上，结果 $i$ 的概率为 $\operatorname{Tr}(\rho E_i)$。当这些概率能唯一恢复任意态时，称该测量信息完备。取四个单位向量
$$
v_1=\frac{(1,1,1)}{\sqrt3},\quad
v_2=\frac{(1,-1,-1)}{\sqrt3},\quad
v_3=\frac{(-1,1,-1)}{\sqrt3},\quad
v_4=\frac{(-1,-1,1)}{\sqrt3}.
$$
它们满足
$$
\sum_i v_i=0,\qquad
v_i\cdot v_j=-1/3\ \ (i\ne j),\qquad
\sum_i v_i v_i^{\mathsf T}=\tfrac43 I_3 .
$$
最后的矩阵恒等式可逐元素核对。每一列对角元素是四个 $1/3$ 相加，任意两个不同坐标的符号乘积有两个为正、两个为负。

**命题 3.1（四面体逆映射）。** $E_i=(I+v_i\cdot\sigma)/4$ 给出一个信息完备的单量子位 POVM。若 $p_i$ 是它的结果概率，则
$$
p_i=\tfrac14(1+v_i\cdot r),\qquad
r=3\sum_i p_i v_i.
$$

**证明。** $v_i\cdot\sigma$ 的特征值为 $\pm1$，所以每个 $E_i$ 的特征值是 $0,1/2$，且 $\sum_iE_i=I$ 由 $\sum_i v_i=0$ 得到。取迹给出正向公式。将它乘以 $v_i$ 后求和，得 $\sum_i p_i v_i=\tfrac14(\sum_i v_i+\sum_i v_i v_i^{\mathsf T}r)=r/3$，故逆映射确实恢复 $r$。$\square$

这个测量只用四个结果。少于四个时，在总概率为一的约束下独立实坐标不超过二。Born 映射关于 $r$ 是仿射的，因而该映射在三维 Bloch 球上会有一个非零核方向，无法做到信息完备。

## 3.2 概率单纯形里的物理球

**命题 3.2（可行概率的二次条件）。** 对实向量 $p=(p_1,p_2,p_3,p_4)$，若 $\sum_i p_i=1$，则 $p$ 来自某个单量子位态的四面体 POVM，当且仅当
$$
\sum_i p_i^2\le\frac13 .
$$
此时每个 $p_i$ 自动属于 $[0,1/2]$，取等号 $\sum_i p_i^2=1/3$ 恰对应纯态。

**证明。** 令 $r=3\sum_i p_i v_i$，由四面体内积，$v_i\cdot r=3p_i-\sum_{j\ne i}p_j=4p_i-1$。因此这一步在线性代数上反演了任意归一向量。又有
$$
|r|^2=9\sum_{i,j}p_i p_j(v_i\cdot v_j)=12\sum_i p_i^2-3.
$$
第一章给 $|r|\le1$ 当且仅当 $\rho(r)$ 为物理态，因此等价于该平方和不等式。此时正向概率 $p_i=(1+v_i\cdot r)/4$ 自动在 $[0,1/2]$，并且 $|r|=1$ 恰是纯态。$\square$

例如 $p=(1/2,1/6,1/6,1/6)$ 对应 $r=v_1$。而 $p=(1/2,1/2,0,0)$ 虽非负、和为一，平方和为 $1/2>1/3$，不能由任何态产生。将判据改写为 $\sum_i(p_i-1/4)^2\le1/12$，可见物理可行域是在总和为一的三维仿射空间中，以均匀分布为中心的球。

## 3.3 多项抽样与 Bloch 向量协方差

用同一个四面体测量作用在 $N\ge1$ 个独立同态副本上，设结果标签为 $X_1,\ldots,X_N$。记 $\widehat p_i=N_i/N$ 为观察到的频率，其中 $N_i$ 为标签 $i$ 出现次数。线性估计可以写为
$$
\widehat r=3\sum_i\widehat p_i v_i=\frac3N\sum_{k=1}^N v_{X_k}.
$$
由于 $\mathbb E[v_{X_k}]=\sum_i p_i v_i=r/3$，它是无偏的。独立性给
$$
\operatorname{Cov}(\widehat r)
=\frac{1}{N}\left(9\sum_i p_i v_i v_i^{\mathsf T}-rr^{\mathsf T}\right),
\qquad
\mathbb E\|\widehat r-r\|^2=\frac{9-|r|^2}{N}.
$$
后一式取了协方差的迹，使用了 $|v_i|^2=1$。在完全混态 $r=0$ 处，每个标签概率为 $1/4$，故协方差是 $3I_3/N$。这与三轴估计可在相同总样本数下直接比较。

例如一份虚构数据给 $N=12$、频数 $(6,2,2,2)$。观察频率恰为 $(1/2,1/6,1/6,1/6)$，反演得到球面上的 $v_1$；这只说明该样本与一个纯态的概率表相容。若只测两次，无论两个标签相同还是不同，观察频率最多只有两个非零分量，平方和至少 $1/2$。因而此时线性重构一定落在球外，即使真实概率表在物理球内部。

## 练习

<div data-mb-exercise="qubit-tetra-inverse-probabilities">

**练习 3.1.** 给定四面体结果概率 $(3/8,3/8,1/8,1/8)$。求 Bloch 向量及密度矩阵，检查是否为物理态以及是否为纯态。

</div>

<div data-mb-exercise="qubit-tetra-probability-boundary">

**练习 3.2.** 仅使用 $\sum_i p_i=1$ 与 $\sum_i p_i^2\le1/3$，证明 $0\le p_i\le1/2$。若固定某个坐标恰为 $0$ 或 $1/2$，分别求其余三个坐标，及所对应的 Bloch 向量。

</div>

<div data-mb-exercise="qubit-tetra-three-draws-physical-probability">

**练习 3.3.** 对完全混态，用四面体 POVM 独立测量三次。求频数反演得到物理态的概率，并说明这些物理反演结果是否都是纯态。

</div>

<div data-mb-exercise="qubit-tetra-pure-vertex-covariance">

**练习 3.4.** 若真实态为 $r=v_1$，用 $N$ 次独立四面体测量做线性反演。求 $\operatorname{Cov}(\widehat r)$，以及沿 $v_1$ 和任一单位垂直方向的方差。

</div>

<div data-mb-exercise="qubit-tetra-equal-budget-raw-risk">

**练习 3.5.** 令总样本数 $N$ 为三的倍数。对同一个 $r$，比较所有 $N$ 个样本用于四面体 POVM 与平均分给三个坐标轴时，两个未经投影的线性估计的欧氏均方误差。何时相等？

</div>
