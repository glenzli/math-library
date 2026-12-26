# 习题解答

## 第一章　奇异刚度与柔度

<div data-mb-solution="solution-compliance-parallel-rods" data-mb-for="compliance-parallel-rods">

**练习 1.1 解答。** 刚度是标量 $1\cdot1^2+3\cdot(-2)^2=13$，故平衡位移为 $u=5/13$。柔度为 $fu=25/13$。代入二次型得到 $Ku^2=13(5/13)^2=25/13$，与载荷功相等。

</div>

<div data-mb-solution="solution-compliance-rank-one-compatible" data-mb-for="compliance-rank-one-compatible">

**练习 1.2 解答。** $Ku=2(u_1+u_2)(1,1)^\top$，故核为 $\operatorname{span}\{(1,-1)^\top\}$，值域为 $\operatorname{span}\{(1,1)^\top\}$。对于 $(2,2)^\top$，平衡要求 $u_1+u_2=1$，故柔度为 $2(u_1+u_2)=2$。对于 $(1,-1)^\top$，载荷本身就在核上且非零。取 $u=t(1,-1)^\top$，式 (1.1) 中的值为 $4t$，故柔度为 $+\infty$。

</div>

<div data-mb-solution="solution-compliance-all-bars-removed" data-mb-for="compliance-all-bars-removed">

**练习 1.3 解答。** 此时 $K=0$。若 $f=0$，所有位移都满足平衡，式 (1.1) 内恒为零。若 $f\ne0$，没有位移满足 $0=f$，取 $u=tf$ 得到可任意大的 $2t\|f\|_2^2$，故柔度为 $+\infty$。

</div>

<div data-mb-solution="solution-compliance-convex-boundary" data-mb-for="compliance-convex-boundary">

**练习 1.4 解答。** 两端各有一个无刚度的坐标方向，载荷在那个方向均有非零分量，故两端柔度都为 $+\infty$。中点刚度为 $\operatorname{diag}(1/2,1/2)$，平衡位移为 $(2,2)^\top$，故柔度为 $4$。凸不等式的右侧是两端扩展值的平均，即 $+\infty$，所以允许中点柔度为有限的四。

</div>

<div data-mb-solution="solution-compliance-approximate-mechanism" data-mb-for="compliance-approximate-mechanism">

**练习 1.5 解答。** 对竖直分量为 $z$ 的载荷 $(1,z)^\top$，当 $\varepsilon>0$ 时柔度等于 $1+z^2/\varepsilon$。沿 $z=\sqrt\varepsilon$ 始终为 $2$，沿 $z=\varepsilon$ 为 $1+\varepsilon$，极限为 $1$。两条路径的极限模型都只有水平刚度一，载荷都是 $(1,0)^\top$，其柔度为 $1$。竖直载荷虽在两条路径上都趋于零，但平方后除以竖直刚度的贡献可以不同。

</div>

## 第二章　互补能与单载荷设计

<div data-mb-solution="solution-compliance-force-parallel" data-mb-for="compliance-force-parallel">

**练习 2.1 解答。** 总刚度是 $1+3=4$，平衡位移为 $1$。定理 2.1 给出的唯一最优杆力为 $(1,3)$，其和为四，二倍互补能为 $1^2/1+3^2/3=4$，等于柔度。另一组 $(2,2)$ 虽平衡，但代价是 $2^2/1+2^2/3=16/3$，高于四。

</div>

<div data-mb-solution="solution-compliance-perspective-origin" data-mb-for="compliance-perspective-origin">

**练习 2.2 解答。** 对正的 $a$，三个代价依次为 $1$、$a$、$a^{-1/2}$，极限依次是 $1,0,+\infty$。在原点规定 $\phi(0,0)=0$。所有代价非负，所以任意趋向原点的路径都有下极限不小于零，这正是在该点的下半连续条件。下半连续性容许路径极限比函数值更大。

</div>

<div data-mb-solution="solution-compliance-volume-axis" data-mb-for="compliance-volume-axis">

**练习 2.3 解答。** $B$ 是单位矩阵，唯一平衡杆力为 $q=(2,1)$，故 $W(q)=2+2=4$。式 (2.5) 给出 $a_1=6\cdot2/(1\cdot4)=3$、$a_2=6/(2\cdot4)=3/4$，其成本为 $3+4(3/4)=6$。按式 (2.6)，最小柔度为 $16/6=8/3$。直接以对角刚度计算，柔度是 $2^2/3+1/(3/4)=8/3$。

</div>

<div data-mb-solution="solution-compliance-force-budget-tie" data-mb-for="compliance-force-budget-tie">

**练习 2.4 解答。** 平衡方程仍为 $q=(1-t,1-t,t)$，权重代价改成 $2|1-t|+2|t|$。由三角不等式，最小值为二，且取等恰在 $0\le t\le1$。由式 (2.5) 及其等号条件，所有最优刚度为

$$
a=\bigl((1-t)/2,\ (1-t)/2,\ t/4\bigr),\qquad 0\le t\le1.
$$

柔度均为 $2^2/1=4$。取 $t=0$ 时只保留两根坐标杆，取 $t=1$ 时只保留斜杆，取内部参数时三根杆都保留。

</div>

<div data-mb-solution="solution-compliance-force-unrepresentable" data-mb-for="compliance-force-unrepresentable">

**练习 2.5 解答。** 对任意 $q$，$Bq=(q_1-2q_2,0)^\top$。故对 $(0,1)^\top$，杆力平衡无解，所有设计的柔度都是 $+\infty$。对零载荷，平衡杆力有 $q_1=2q_2$ 的一族，其中零杆力给出零互补能、也是加权绝对值和的最小点。任意可行设计给零载荷的柔度均为零。

</div>

## 第三章　共同设计与多载荷

<div data-mb-solution="solution-compliance-groups-two-axes-weights" data-mb-for="compliance-groups-two-axes-weights">

**练习 3.1 解答。** 权重取平方根后，$G=\operatorname{diag}(2,1)$。由于 $B$ 是单位矩阵，$X=G$ 是唯一平衡矩阵。两行范数为 $2,1$，计入成本权重得 $S(X)=2+2=4$。式 (3.3) 给出 $(a_1,a_2)=(2,1/2)$，成本为四。加权柔度和为 $S^2/V=4$，也可直接得到 $4/a_1+1/a_2=2+2=4$。

</div>

<div data-mb-solution="solution-compliance-groups-collinear-loads" data-mb-for="compliance-groups-collinear-loads">

**练习 3.2 解答。** 若 $K(a)u=f$，则 $K(a)(t_\ell u)=f_\ell$，所以该列的柔度为 $t_\ell^2 f^\top u$。其中 $t_\ell=0$ 时对应零载荷，柔度为零。若 $f$ 不在值域中，任何 $t_\ell\ne0$ 的 $f_\ell$ 仍不在值域中，至少一列使总和为 $+\infty$。因此总目标为题设的正系数乘以单载荷柔度，两个优化的最优设计集合相同，有限最优值按该系数缩放。

</div>

<div data-mb-solution="solution-compliance-groups-averaging-fails" data-mb-for="compliance-groups-averaging-fails">

**练习 3.3 解答。** 两组载荷的平衡矩阵为
$$
X=G=\begin{pmatrix}1&1\\1&-1\end{pmatrix}.
$$
两行范数都为 $\sqrt2$，所以柔度和最优的刚度为 $(1/2,1/2)$，最优值为 $(2\sqrt2)^2=8$。平均载荷为 $(1,0)^\top$，其杆力为 $(1,0)$，第二章的公式给出刚度 $(1,0)$、柔度一。该设计的值域为水平方向，原先两个载荷均有竖直分量，因而都不可承受。

</div>

<div data-mb-solution="solution-compliance-groups-orthogonal-rotation" data-mb-for="compliance-groups-orthogonal-rotation">

**练习 3.4 解答。** $BX=G$ 蕴含 $B(XU)=GU$，反向由右乘 $U^\top$ 得到，所以两种平衡矩阵由双射 $X\mapsto XU$ 对应。每个行向量在正交变换下保长，零行也仍是零行。因此组范数保持，同时对任意固定刚度，式 (3.1) 中每一项 $\psi(X_{i:},a_i)$ 保持。故每个设计的目标值相同，最优值及达到它的刚度集合相同。这也处理了不可承受的情形。

</div>

<div data-mb-solution="solution-compliance-groups-check-three-bars" data-mb-for="compliance-groups-check-three-bars">

**练习 3.5 解答。** 记 $a=a_1=a_2=1-1/\sqrt3$、$c=a_3=2/\sqrt3-1$。刚度为

$$
K=\begin{pmatrix}a+c&c\\c&a+c\end{pmatrix}.
$$

沿 $(1,1)^\top$ 的特征值为 $a+2c=\sqrt3-1$，沿 $(1,-1)^\top$ 为 $a=1-1/\sqrt3$。两者均为正。两个坐标载荷的柔度之和是 $K^{-1}$ 的迹，即

$$
\frac{1}{\sqrt3-1}+\frac{1}{1-1/\sqrt3}=2+\sqrt3.
$$

当 $a_3=0$，为承受两个载荷必须有 $a_1,a_2>0$。此时柔度和为 $1/a_1+1/a_2$，由 Cauchy–Schwarz 至少为 $4/(a_1+a_2)\ge4$。取 $a_1=a_2=1/2$ 达到四，比 $2+\sqrt3$ 大。

</div>
