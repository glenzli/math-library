# 习题解答

## 第一章　边界值的正延拓怎样给出概率核

<div data-mb-solution="harmonic-01-operator-norm-answer" data-mb-for="harmonic-01-operator-norm">

**1.1** 定理 1.1 给出 $\|H_Dg\|_{\infty,\overline D}\le\|g\|_{\infty,\partial D}$。取边值 $g\equiv1$，边界范数为一，延拓 $H_Dg\equiv1$ 的范数为一，故 $\|H_D\|=1$。对任意固定内点 $x$，正线性泛函 $L_x$ 满足 $|L_x(g)|\le\|g\|_{\infty,\partial D}$，并且 $L_x(1)=1$。所以它的算子范数也为一，与调和测度总质量一相合。

</div>

<div data-mb-solution="harmonic-01-nonsymmetric-nesting-answer" data-mb-for="harmonic-01-nonsymmetric-nesting">

**1.2** 内区间 $(1,4)$ 中，观察点 $2$ 对左、右端点的权重分别为 $(4-2)/(4-1)=2/3$ 和 $(2-1)/(4-1)=1/3$。在外区间 $(0,5)$，从 $1$ 及从 $4$ 读到端点 $5$ 的概率分别为 $1/5,4/5$。因此合成得到

$$
\omega_{(0,5)}^2(\{5\})=\tfrac23\cdot\tfrac15+\tfrac13\cdot\tfrac45=\tfrac25.
$$

直接从 $2$ 到外区间右端的仿射权重是 $(2-0)/(5-0)=2/5$，完全一致。

</div>

<div data-mb-solution="harmonic-01-open-and-closed-readout-answer" data-mb-for="harmonic-01-open-and-closed-readout">

**1.3** 如果 $E$ 为相对开，且其补集非空，令 $g_n(\zeta)=\min(1,n\operatorname{dist}(\zeta,\partial D\setminus E))$。它们连续且递增到 $\mathbf1_E$。由单调收敛，$x\mapsto\omega_D^x(E)$ 是 $x\mapsto H_Dg_n(x)$ 的逐点上确界。每一个后者都连续，所以上确界下半连续。$E$ 为全集时读数恒为一。若 $E$ 相对闭，则 $\partial D\setminus E$ 相对开，故 $x\mapsto\omega_D^x(E)=1-\omega_D^x(\partial D\setminus E)$ 为上半连续。

</div>

<div data-mb-solution="harmonic-01-three-nested-domains-answer" data-mb-for="harmonic-01-three-nested-domains">

**1.4** 从内域 $D_1$ 开始，定理 1.3 对 $D_1,D_3$ 给出

$$
\omega_{D_3}^x(E)=\int_{\partial D_1}\omega_{D_3}^y(E)\,d\omega_{D_1}^x(y).
$$

对每个积分点 $y\in\partial D_1\subset D_2$ 再对 $D_2,D_3$ 用定理，得

$$
\omega_{D_3}^x(E)=\int_{\partial D_1}
 \left(\int_{\partial D_2}\omega_{D_3}^z(E)\,d\omega_{D_2}^y(z)\right)d\omega_{D_1}^x(y).
$$

括号正是把外两级先合成得到的核值。另一种分组是把 $D_1,D_2$ 先合成为 $\omega_{D_2}^x$，再对 $z\mapsto\omega_{D_3}^z(E)$ 积分。由引理 1.2 该函数有界 Borel，对指标函数用 $D_1,D_2$ 的合成等式，再用简单函数一致逼近，就得到同一个迭代积分。

</div>

<div data-mb-solution="harmonic-01-sheaf-without-regularity-answer" data-mb-for="harmonic-01-sheaf-without-regularity">

**1.5** 连续函数限制到开子集仍连续。若函数在一个开覆盖的每个成员上都连续，则在每点的某个邻域连续，因而在全开集上连续。各 $C(U,\mathbb R)$ 是实向量空间并含常数，所以给出的系统是含常数的调和层。对 $D=(0,1)$，零函数和 $x\mapsto x(1-x)$ 都连续到 $[0,1]$，在内部均属于 $\mathcal H(D)$，在 $0,1$ 的边值同为零。由两个延拓彼此不同，正则性的唯一性要求失效。

</div>

## 第二章　在度量图上怎样验证调和公理

<div data-mb-solution="harmonic-02-three-arm-weights-answer" data-mb-for="harmonic-02-three-arm-weights">

**2.1** 三个长度倒数为 $1,1/2,1/4$，和为 $7/4$。中心概率为 $(4/7,2/7,1/7)$，故中心温度为 $(4/7)\cdot0+(2/7)\cdot1+(1/7)\cdot3=5/7$。最长支路的外端是第三个边界点，至中心中点的值是中心值和该边界值的平均，得 $(5/7+3)/2=13/7$。对任意边值，取中点值同样给出中心读数与第三个端点读数的平均，所以中点概率为 $\tfrac12(4/7,2/7,1/7)+\tfrac12(0,0,1)=(2/7,1/7,4/7)$。

</div>

<div data-mb-solution="harmonic-02-one-arm-and-closed-graph-answer" data-mb-for="harmonic-02-one-arm-and-closed-graph">

**2.2** 只有一条长度为 $r$ 的支路，外端设为 $p$，接点值为 $c$。通量条件是 $(g(p)-c)/r=0$，故 $c=g(p)$。沿支路的仿射插值于是恒为 $g(p)$，中心测度为 $\delta_p$。若在整个闭图上无边界数据，任意实常数都在边上仿射且各顶点通量和为零，所以单靠调和性不能唯一确定全图读数。

</div>

<div data-mb-solution="harmonic-02-path-resistances-answer" data-mb-for="harmonic-02-path-resistances">

**2.3** 以中继点为自由顶点，设其值为 $u$。两个外向通量之和为 $(0-u)/1+(1-u)/3$，令它为零得到 $u=1/4$。沿长边从中继点前进一步，占总长的 $1/3$，因此该处值为 $(2/3)\cdot(1/4)+(1/3)\cdot1=1/2$。这个边值恰为右端指标函数，故在所求点看右端的调和概率为 $1/2$。由总质量一，看左端的概率也为 $1/2$。

</div>

<div data-mb-solution="harmonic-02-two-coupled-vertices-answer" data-mb-for="harmonic-02-two-coupled-vertices">

**2.4** 令 $u_A,u_B$ 为两自由顶点的值。在 $A$ 处三条边长度都为一。在 $B$ 处导向 $L$ 的边长为二，其余两边长为一。故相应通量方程化为

$$
3u_A-u_B=1,\qquad -u_A+\tfrac52 u_B=1.
$$

把 $u_A=(1+u_B)/3$ 代入后，得到 $(13/6)u_B=4/3$，所以 $u_B=8/13$、$u_A=7/13$。这组边值是 $R$ 的指标函数，故 $\omega^A(\{R\})=7/13$、$\omega^B(\{R\})=8/13$。各概率总质量一，所以 $\omega^A=(6/13)\delta_L+(7/13)\delta_R$，$\omega^B=(5/13)\delta_L+(8/13)\delta_R$。

</div>

<div data-mb-solution="harmonic-02-propagation-of-zero-answer" data-mb-for="harmonic-02-propagation-of-zero">

**2.5** 令 $Z=\{x\in U:h(x)=0\}$，连续性使它在 $U$ 中闭。若 $x\in Z$，以 $x$ 为中心的局部比较式给出 $0\le h(y)\le c h(x)=0$，所以整个小邻域都属于 $Z$。故 $Z$ 在 $U$ 中也是开集。因为 $U$ 连通且 $Z$ 非空，得 $Z=U$。若 $U$ 由两段互不相接的开边段组成，可在一段上取常数零、在另一段上取常数一。所得函数仍非负调和，但其零点只覆盖第一段。

</div>
