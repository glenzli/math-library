# 第一百零六章　正交 Procrustes 问题与刚性最小二乘对齐

正交 Procrustes 问题要求在两组给定对应关系的数据之间，求使总平方对齐误差最小的正交变换。允许附加平移时，得到相应的刚性对齐问题。利用交叉矩阵的奇异值分解可构造最优解，并比较一般正交约束与定向保持约束的最优值。

## 106.1 正交对齐与迹最大化

设 $X,Y\in\mathbb R^{m\times n}$，$m,n\ge1$，第 $i$ 列分别为第 $i$ 对数据向量。正交 Procrustes 问题是
$$
\min_{Q^\top Q=I_m}\|QX-Y\|_F^2.
\tag{106.1}
$$
Frobenius 范数 $\|M\|_F^2=\operatorname{tr}(M^\top M)$ 为矩阵全部元素的平方和。利用 $Q^\top Q=I_m$，展开
$$
\begin{aligned}
\|QX-Y\|_F^2
&=\|X\|_F^2+\|Y\|_F^2-2\operatorname{tr}(X^\top Q^\top Y)\\
&=\|X\|_F^2+\|Y\|_F^2-2\operatorname{tr}(Q^\top M),
\end{aligned}
\tag{106.2}
$$
其中 $M=YX^\top\in\mathbb R^{m\times m}$。前两项与 $Q$ 无关，故该最小化问题等价于最大化 $\operatorname{tr}(Q^\top M)$。

## 106.2 最优正交矩阵的奇异值分解构造

**定理 106.1（正交 Procrustes 问题的最优解）。** 设交叉矩阵 $M=YX^\top$ 有奇异值分解
$$
M=U\Sigma V^\top,\qquad
\Sigma=\operatorname{diag}(\sigma_1,\ldots,\sigma_m),\quad
\sigma_1\ge\cdots\ge\sigma_m\ge0.
$$
则 (106.1) 存在最优解 $Q_*=UV^\top$，最小平方误差为
$$
\|X\|_F^2+\|Y\|_F^2-2\sum_{i=1}^m\sigma_i.
\tag{106.3}
$$

**证明。** 任取正交矩阵 $Q$，令 $R=U^\top QV$，该矩阵为正交矩阵。由迹的循环性质，
$$
\operatorname{tr}(Q^\top M)
=\operatorname{tr}(R^\top\Sigma)
=\sum_{i=1}^m\sigma_i R_{ii}.
$$
由于 $R$ 的各列均为单位向量，每个对角元素 $R_{ii}\le1$，且 $\sigma_i\ge0$，故该和不超过 $\sum_i\sigma_i$。取 $R=I$（即 $Q=UV^\top$）时达到上界。将最大迹值代入 (106.2) 即得结果。$\square$

若 $M$ 满秩，则所有 $\sigma_i>0$。达到上界要求所有 $R_{ii}=1$；单位列向量的对角坐标为一时，其余坐标均为零。所以 $R=I$，最优解唯一。在一般正交约束下，设 $r=\operatorname{rank}M$。由迹上界的等号条件，正奇异值对应的前 $r$ 个对角元必须为一，因此正交矩阵 $R$ 的前 $r$ 列恰为相应标准基向量；正交性使其余列位于这些方向的正交补内。于是全部最优矩阵为 $Q=U\operatorname{diag}(I_r,R_0)V^\top$，其中 $R_0\in O(m-r)$ 任取（零维块按空矩阵处理）。若 $r<m$，该补空间至少一维，取恒等与翻转一个补方向的两种 $R_0$ 得不同最优解，故一般正交约束下最优解不唯一。

## 106.3 定向保持约束与最优值修正

定向保持的正交对齐要求 $Q\in SO(m)$，即 $\det Q=1$。由于 $U,V$ 仍为实正交矩阵，定义
$$
\delta=\det(UV^\top)\in\{-1,1\},\qquad
J_\delta=\operatorname{diag}(1,\ldots,1,\delta).
$$

**定理 106.2（旋转约束的修正）。** 在约束 $\det Q=1$ 下，可以取
$$
Q_*=U J_\delta V^\top.
$$
相应的最大迹值为
$$
\sum_{i=1}^m \sigma_i-(1-\delta)\sigma_m,
\tag{106.4}
$$
即 $\delta=1$ 时最大迹值不变；当 $\delta=-1$ 时最大迹值减少 $2\sigma_m$。

**证明。** 若 $R=U^\top QV$，则 $\det R=\delta$。当 $\delta=1$ 时取 $R=I$ 即可。再考虑 $\delta=-1$。任意实正交矩阵 $R$ 的复特征值绝对值为一，非实特征值成共轭对出现，其每对特征值的乘积为一；实特征值只能是 $1$ 或 $-1$。由 $\det R=-1$，至少有一个特征值 $-1$。其余特征值的实部均不超过一，所以
$$
\operatorname{tr}R\le m-2.
$$
各对角元满足 $R_{ii}\le1$，故
$$
\begin{aligned}
\sum_i\sigma_i-\operatorname{tr}(R^\top\Sigma)
&=\sum_i\sigma_i(1-R_{ii})\\
&\ge\sigma_m\sum_i(1-R_{ii})
=\sigma_m(m-\operatorname{tr}R)\ge2\sigma_m.
\end{aligned}
$$
再取 $R=J_\delta=\operatorname{diag}(1,\ldots,1,-1)$，行列式为 $-1$ 且使上述迹差等于 $2\sigma_m$。故可达到上述上界，对应的 $Q$ 即所述最优解；其行列式为 $\delta\cdot\delta=1$。$\square$

对平方误差而言，由 (106.2)，当 $\delta=-1$ 时旋转约束的最小误差比一般正交约束下的最小误差增加 $4\sigma_m$。如果最小奇异值为零，即使 $UV^\top$ 的行列式为负一，也可在一个零奇异值方向作符号修正而不增加误差。$\delta$ 可能随所选 SVD 而变，但在秩亏时由于 $\sigma_m=0$，最优值不依赖该选择。此时一般正交约束下的全部最优解中，施加定向保持约束相当于选取 $\det R_0=\delta$ 的补空间正交矩阵，该集合非空；因为一般正交最小值已经达到，定向保持最优解也恰为其中满足此条件者。

## 106.4 刚性变换的最优平移

允许附加平移时，考虑刚性变换 $x\mapsto Qx+t$。设原始列分别为 $x_i,y_i$，令质心为 $\bar x,\bar y$，相应中心化列矩阵 $\widetilde X,\widetilde Y$。由中心化向量和为零，展开得
$$
\begin{aligned}
\sum_{i=1}^n\|Qx_i+t-y_i\|^2
&=\|Q\widetilde X-\widetilde Y\|_F^2
+n\|Q\bar x+t-\bar y\|^2.
\end{aligned}
\tag{106.5}
$$
故对任意固定正交矩阵 $Q$，平移的唯一最优值是
$$
t=\bar y-Q\bar x.
$$
因此问题归结为两中心化矩阵的正交 Procrustes 问题；定向保持约束下采用上一节的符号修正。上述求解以两组数据的逐列对应关系已知为前提，不涉及未知对应关系或离群点的鲁棒估计。

## 习题

<div data-mb-exercise="ch106-ex01">

**106.1** 取 $X=I_2$、$Y=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。用正交 Procrustes 公式求最优解和最小误差，并判断它是否也满足旋转约束。

</div>

<div data-mb-exercise="ch106-ex02">

**106.2** 取 $X=I_2,Y=\operatorname{diag}(-1,2)$，分别求允许任意正交矩阵和只允许行列式为一的矩阵的最优解及最小平方误差。

</div>

<div data-mb-exercise="ch106-ex03">

**106.3** 设 $X$ 的两列为 $e_1,-e_1$，$Y$ 的两列为 $e_2,-e_2$。求两个不同的最优正交矩阵（要求它们行列式符号不同），并说明为何禁止反射不增加最小误差。

</div>

<div data-mb-exercise="ch106-ex04">

**106.4** 给定有序点集 $((0,0),(1,0),(0,1))$ 与 $((2,3),(2,4),(1,3))$，求一个旋转和平移使它们按列精确对齐，并核对质心平移公式和最小误差。

</div>

<div data-mb-exercise="ch106-ex05">

**106.5** 令 $X=I_3,Y=\operatorname{diag}(3,2,-1)$。分别求无旋转约束的正交对齐最优值与行列式为一的最优值，明确计算最小奇异值导致的误差增加量。

</div>
