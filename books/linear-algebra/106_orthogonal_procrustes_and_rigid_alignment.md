# 第一百零六章　正交 Procrustes 问题与刚性对齐

给定两组已有对应关系的向量，若其中一组可以整体旋转或反射，怎样才使它与另一组在平方误差意义下尽可能一致？如果再允许整体平移，问题就变成点集的刚性对齐。这里不知道的不是投影子空间，而是一个必须严格保持欧氏长度的变换矩阵。利用奇异值分解可以精确求解，并能区分允许反射的正交约束与只允许定向保持的旋转约束所产生的不同最优值。

## 106.1 正交对齐的目标化成迹

设 $X,Y\in\mathbb R^{m\times n}$，$m,n\ge1$，第 $i$ 列分别为第 $i$ 对数据向量。正交 Procrustes 问题是
$$
\min_{Q^\top Q=I_m}\|QX-Y\|_F^2.
\tag{106.1}
$$
Frobenius 范数 $\|M\|_F^2=\operatorname{tr}(M^\top M)$ 等于全体元素的平方和。利用 $Q^\top Q=I_m$，展开
$$
\begin{aligned}
\|QX-Y\|_F^2
&=\|X\|_F^2+\|Y\|_F^2-2\operatorname{tr}(X^\top Q^\top Y)\\
&=\|X\|_F^2+\|Y\|_F^2-2\operatorname{tr}(Q^\top M),
\end{aligned}
\tag{106.2}
$$
其中 $M=YX^\top\in\mathbb R^{m\times m}$。前两项与 $Q$ 无关，所以只需最大化 $\operatorname{tr}(Q^\top M)$。

## 106.2 利用 SVD 求最优正交矩阵

**定理 106.1。** 设交叉矩阵 $M=YX^\top$ 有奇异值分解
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

**证明。** 给定任意正交 $Q$，令 $R=U^\top QV$，它仍为正交矩阵。由迹的循环性质，
$$
\operatorname{tr}(Q^\top M)
=\operatorname{tr}(R^\top\Sigma)
=\sum_{i=1}^m\sigma_i R_{ii}.
$$
由于 $R$ 的列向量长度均为一，每个对角元素 $R_{ii}\le1$，且 $\sigma_i\ge0$，所以该和不超过 $\sum_i\sigma_i$。取 $R=I$（即 $Q=UV^\top$）时恰达到上界。将最大迹代回 (106.2) 即得结果。$\square$

若 $M$ 满秩，则所有 $\sigma_i>0$。达到上界要求所有 $R_{ii}=1$；正交列一旦自身对应坐标为一，其余坐标便都为零。所以 $R=I$，最优解唯一。若 $M$ 秩亏，某些 $\sigma_i=0$，这些方向上的正交变换可能不再影响目标，因此最优解通常不唯一。

## 106.3 只允许定向保持旋转

在许多对齐问题中，需要禁止镜像反射，即要求 $Q\in SO(m)$，或 $\det Q=1$。由于 $U,V$ 仍为实正交矩阵，定义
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
即 $\delta=1$ 时不变，而 $\delta=-1$ 时最大迹值减少 $2\sigma_m$。

**证明。** 若 $R=U^\top QV$，则 $\det R=\delta$。当 $\delta=1$ 时取 $R=I$ 即可。以下假设 $\delta=-1$。任意实正交矩阵 $R$ 的复特征值绝对值为一，非实特征值成共轭对出现，其每对乘积为一；实特征值只能是 $1$ 或 $-1$。由 $\det R=-1$，至少有一个特征值 $-1$。又其余特征值的实部均不超过一，所以
$$
\operatorname{tr}R\le m-2.
$$
对于每个对角元仍有 $R_{ii}\le1$，故
$$
\begin{aligned}
\sum_i\sigma_i-\operatorname{tr}(R^\top\Sigma)
&=\sum_i\sigma_i(1-R_{ii})\\
&\ge\sigma_m\sum_i(1-R_{ii})
=\sigma_m(m-\operatorname{tr}R)\ge2\sigma_m.
\end{aligned}
$$
再取 $R=J_\delta=\operatorname{diag}(1,\ldots,1,-1)$，行列式为 $-1$ 且恰使上述亏损等于 $2\sigma_m$。故上界达到，恢复 $Q$ 即为所述解；其行列式为 $\delta\cdot\delta=1$。$\square$

对平方误差而言，由 (106.2)，当 $\delta=-1$ 时旋转约束的最小误差比不限制正负行列式时的最小误差多 $4\sigma_m$。如果最小奇异值为零，即使直接的 $UV^\top$ 是反射，也可在一个零奇异方向加入符号修正而不增加误差。这里的 $\delta$ 可以依赖所选 SVD，但在秩亏时由于 $\sigma_m=0$，最终最优值不受该选择所影响。

## 106.4 同时求平移

若两组点不是关于同一原点排列，可求刚性变换 $x\mapsto Qx+t$。设原始列分别为 $x_i,y_i$，令质心为 $\bar x,\bar y$，中心化列矩阵 $\widetilde X,\widetilde Y$。利用中心化向量的总和为零，直接展开得
$$
\begin{aligned}
\sum_{i=1}^n\|Qx_i+t-y_i\|^2
&=\|Q\widetilde X-\widetilde Y\|_F^2
+n\|Q\bar x+t-\bar y\|^2.
\end{aligned}
\tag{106.5}
$$
所以对于任何固定正交矩阵 $Q$，平移的唯一最优值是
$$
t=\bar y-Q\bar x.
$$
随后只需对两个中心化矩阵求之前的正交 Procrustes 问题；若需要保持定向，就使用上一节的修正。这一求解假设两组数据之间已有明确的逐列对应关系，并不解决未知匹配索引或离群数据的鲁棒估计问题。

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
