# 习题解答

## 第一章　中心化与最优保向对齐

<div data-mb-solution="shape-01-01-answer" data-mb-for="shape-01-01">

**解 1.1。** 三个点的平均位置是 $(2/3,2/3)$，所以

$$
HX=\frac13\begin{pmatrix}-2&-2\\4&-2\\-2&4\end{pmatrix},
\qquad \|HX\|_F=\sqrt{\frac{8+20+20}{9}}=\frac4{\sqrt3}.
$$

因为 $H\mathbf1=0$，有 $HY=3HXR_0$，且 $R_0$ 是保向的正交矩阵，故 $\|HY\|_F=3\|HX\|_F$。于是 $Z(Y)=Z(X)R_0$，右乘 $R_0^{\mathsf T}$ 把 $Z(Y)$ 对齐到 $Z(X)$，距离为零。

</div>

<div data-mb-solution="shape-01-02-answer" data-mb-for="shape-01-02">

**解 1.2。** 此时奇异值均正，所以 $s=\det(UV^{\mathsf T})$ 与 $W^{\mathsf T}Z$ 的行列式同号。若为正，最大内积是 $3/5+1/5+1/10=9/10$，平方距离 $2-2(9/10)=1/5$。若为负，最大内积是 $3/5+1/5-1/10=7/10$，平方距离变成 $3/5$。当允许全部正交变换时，无论符号如何都可取 $R=UV^{\mathsf T}$，故两个平方距离都为 $1/5$。

</div>

<div data-mb-solution="shape-01-03-answer" data-mb-for="shape-01-03">

**解 1.3。** 由列秩不足可取 $\|u\|=1$ 且 $Wu=0$。矩阵 $J=I_d-2uu^{\mathsf T}$ 在 $u$ 方向取特征值 $-1$，在其正交补上取特征值一，因此正交且行列式为 $-1$。又有 $WJ=W-2(Wu)u^{\mathsf T}=W$。

若一个正交矩阵 $Q$ 的行列式为 $-1$，则 $JQ$ 行列式为一，且 $WJQ=WQ$。行列式为一的 $Q$ 已经是保向旋转。因此每个全体正交变换下的可达代表都能由保向旋转实现；反向包含由 $SO(d)$ 是正交群的子集得到。

</div>

<div data-mb-solution="shape-01-04-answer" data-mb-for="shape-01-04">

**解 1.4。** 向量 $u,v$ 的坐标和均为零，长度均为一，且 $u^{\mathsf T}v=(1-1+0)/\sqrt{12}=0$。因此 $Z,W$ 的两列都中心化，各自的 Frobenius 范数都是一。交叉矩阵为 $W^{\mathsf T}Z=e_1(v^{\mathsf T}u)e_1^{\mathsf T}=0$，所以每个保向旋转都给内积零，均达到最优。平方距离是 $2-2\cdot0=2$，即 $d_{\rm P}=\sqrt2$。

</div>

<div data-mb-solution="shape-01-05-answer" data-mb-for="shape-01-05">

**解 1.5。** 对每个 $b\ge0$，把平方范数展开为 $1+b^2-2b\langle Z,WR\rangle$。当 $b>0$，需取最大内积 $c(Z,W)$；当 $b=0$，结果与旋转无关。由于 $c(Z,W)\ge0$，接下来的最小化是

$$
\min_{b\ge0}\bigl[(b-c)^2+1-c^2\bigr]=1-c^2,
$$

在 $b=c$ 处取到。若只允许 $b>0$ 且 $c=0$，最佳旋转下平方范数为 $1+b^2$，下确界为一，但没有正的 $b$ 取到这个值。

</div>

## 第二章　形状均值与交替对齐

<div data-mb-solution="shape-02-01-answer" data-mb-for="shape-02-01">

**解 2.1。** 取 $M=Z$，每个 $d_{\rm P}([Z],[Z_i])=0$，故目标为零。这已是最小，因为各项非负。若另取任何最小点，其加权目标仍为零。每个权重都正，所以每项距离均为零。由度量性质，均值的形状类必须等于每个输入的共同形状类，因而唯一。

</div>

<div data-mb-solution="shape-02-02-answer" data-mb-for="shape-02-02">

**解 2.2。** 式（2.2）给出最大范数的平方

$$
\left(\frac14\right)^2+\left(\frac34\right)^2
+2\frac14\frac34\frac35=\frac{17}{20}.
$$

所以最大范数是 $\sqrt{17/20}$，最小的平方距离加权和为 $2-2\sqrt{17/20}$。若 $R_*$ 是将 $W$ 对齐到 $Z$ 的任一最优旋转，则一个均值代表为

$$
M=\frac{\tfrac14 Z+\tfrac34 W R_*}{\sqrt{17/20}}.
$$

因为旋转已使内积达到 $3/5$，该加权和确实达到最大范数，定理 2.1 适用。

</div>

<div data-mb-solution="shape-02-03-answer" data-mb-for="shape-02-03">

**解 2.3。** 对例题的两个预形状，跨形状内积对任意旋转都为零。于是每个加权和 $wZ+(1-w)WR$ 的范数都等于 $\sqrt{w^2+(1-w)^2}$，归一化后都是均值代表。若 $R=I_2$，该加权和只有第一列 $wu+(1-w)v$ 非零，故秩为一。若令 $e_1^{\mathsf T}R=(0,1)$，两列是 $wu$、$(1-w)v$，在 $0<w<1$ 时均非零且正交，故秩为二。列秩在旋转下不变，所以得到不同形状。只保留 $Z$ 时，目标就是 $d_{\rm P}([M],[Z])^2$，唯一最小的形状类为 $[Z]$。

</div>

<div data-mb-solution="shape-02-04-answer" data-mb-for="shape-02-04">

**解 2.4。** 根据（2.3），对前 $T$ 轮求和给

$$
\sum_{t=0}^{T-1}\|S^t\|_F\|M^{t+1}-M^t\|_F^2
\le E(M^0)-E(M^T)\le E(M^0)-\min_{M\in\mathcal S}E(M).
$$

若 $S^t=0$，该轮的左端项为零，不改变总上界。左端为非负项的部分和，所以取 $T\to\infty$ 仍有同一个上界。若 $\|S^t\|_F\ge\eta>0$，再除以 $\eta$ 可知 $\sum_t\|M^{t+1}-M^t\|_F^2$ 有限，所以相邻代表之差趋于零。要仅凭三角不等式比较隔了多轮的代表，需要约束一段步长的总和，例如 $\sum_t\|M^{t+1}-M^t\|_F<\infty$。步长平方可和没有给出这一条件。

</div>

<div data-mb-solution="shape-02-05-answer" data-mb-for="shape-02-05">

**解 2.5。** 因为 $u^{\mathsf T}v=0$，$M^0$ 与两个输入在任何旋转下的内积都为零。所以 $R_1=I_2,R_2=-I_2$ 都是各自的最优旋转，且 $-I_2$ 的行列式为一。此时

$$
S^0=\tfrac12 ue_1^{\mathsf T}+\tfrac12ue_1^{\mathsf T}(-I_2)=0 .
$$

两个对应的平方距离都是二，故 $E(M^0)=2$。取代表 $M=Z_1$ 时两距离都为零，得到全局最小值零。按 $S^0=0$ 时保留原代表的规则，这一步会继续留在 $M^0$。若后续每轮仍在并列中取同一对旋转，目标就会始终为二。

</div>
