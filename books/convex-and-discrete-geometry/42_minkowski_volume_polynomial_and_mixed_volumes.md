# 第四十二章　分别伸缩几个凸体，体积怎样形成一个多项式

一张矩形加一条水平线段，只会把横边延长。把长宽分别伸缩以后再相加，面积就出现同时依赖两个输入的交叉项。对一般多面体，边长可以改变，面本身也会随着伸缩一起相加。关键是各个伸缩因子都为正时，哪些法向量能够撑出一个面只取决于输入多面体。固定这批法向后，就能把三维的体积化为二维面的面积，再逐维算出多项式。

## 42.1 同一批法向从头算到尾

设 $d\ge1$、$r\ge1$。每个 $K_i\subset\mathbb R^d$ 都是非空紧凸集，允许没有内部。对 $t_i\ge0$ 沿用[第四章](04_minkowski_sums_and_support_functions.md)的 Minkowski 和与伸缩记号，取 $0K_i=\{0\}$。记 $d$ 维 Lebesgue 体积为 $\operatorname{vol}_d$，定义

$$
P_K(t_1,\ldots,t_r)=\operatorname{vol}_d(t_1K_1+\cdots+t_rK_r).
\tag{42.1}
$$

**定理 42.1（Minkowski 体积多项式）。** 函数 (42.1) 在非负象限上由一个齐次 $d$ 次多项式给出，其系数均非负。零多项式也允许出现。

**证明（多面体）。** 先设每个 $K_i$ 都是非空凸多面体。维数一时，它们是闭区间或单点，区间和的长度是各项长度乘伸缩因子后的和，所以结论成立。以下沿环境维数归纳，允许输入多面体的维数低于环境维数。

对任一单位向量 $u$，写 $h_i(u)=\max_{x\in K_i}\langle u,x\rangle$，并记支撑面为 $F_i(u)=\{x\in K_i:\langle u,x\rangle=h_i(u)\}$。若 $S=\sum_i t_iK_i$ 且每个 $t_i>0$，则

$$
h_S(u)=\sum_i t_i h_i(u),\qquad F_S(u)=\sum_i t_i F_i(u).
\tag{42.2}
$$

内积在 Minkowski 和上逐项相加。要达到总最大值，每个带正权的项都必须达到自己的最大值，这就证明了第二式。对任一非空集合 $F$，记 $\operatorname{span}(F-F)$ 为其仿射方向空间。和集的方向空间等于各输入方向空间之和，当中一边的包含来自拆开差，另一边来自固定其他项、只改变当前一项。正伸缩保持方向空间。因此，$S$ 的维数与正权的具体数值无关，$F_S(u)$ 的维数同样与它们无关。

若 $\sum_i K_i$ 的维数小于 $d$，所有正权组合的 $d$ 维体积都为零。否则 $\sum_i K_i$ 有限个余维一面，各有唯一的外单位法向量，它们组成集合 $\mathcal U$。由上一段，任意正权组合 $S$ 的余维一面恰由 $\mathcal U$ 中的向量支撑。

把各个 $K_i$ 分别平移，使每个都含原点。若各自的平移向量是 $a_i$，总和只平移 $\sum_i t_i a_i$，体积保持。此时 $h_i(u)\ge0$。取 $S$ 内一点作顶，可以把 $S$ 按余维一面拆成棱锥，重叠部分只落在低维子集上。棱锥体积为底面积乘高再除以 $d$，因为与底面平行的截面积按相似比的 $d-1$ 次缩放。把内部顶点沿线段移向原点并取极限，得到

$$
d\,\operatorname{vol}_d(S)=
\sum_{u\in\mathcal U} h_S(u)\operatorname{vol}_{d-1}\bigl(F_S(u)\bigr).
\tag{42.3}
$$

这样也涵盖原点在边界上、高为零的面。对固定 $u$，从每个 $F_i(u)$ 选一点 $p_i$，再把 $F_i(u)-p_i$ 放进欧氏超平面 $u^\perp$。式 (42.2) 说明 $F_S(u)$ 平移后就是这堆低维面按相同参数作 Minkowski 和。在 $u^\perp$ 上应用归纳假设，面体积是齐次 $d-1$ 次多项式，系数非负。再乘以 (42.2) 给出的非负系数线性式 $h_S(u)$。将这些项代入 (42.3) 就得到所需的齐次 $d$ 次多项式。

当某些 $t_i$ 趋于零时，和集在 Hausdorff 距离下收敛到取零后的和集。下面的体积连续性同时说明公式延续到整个非负象限。$\square$

**证明（一般紧凸集）。** 先说明用到的连续性。设 $L_j\to L$ 为非空紧凸集的 Hausdorff 收敛，记误差为 $\epsilon_j$。包含 $L_j\subseteq L+\epsilon_j B_d$，其中 $B_d$ 是闭单位球，给出 $\limsup_j\operatorname{vol}_d(L_j)\le\operatorname{vol}_d(L)$。这是因为 $L+\epsilon B_d$ 随 $\epsilon$ 下降到零时递减至 $L$，这些集合体积有限。若 $L$ 有内部，选 $p+\rho B_d\subseteq L$，其中 $\rho>0$。把 $p$ 作为原点，由[定理 4.10](04_minkowski_sums_and_support_functions.md)的支撑函数估计，在任意单位方向 $u$ 上有

$$
h_{L_j-p}(u)\ge h_{L-p}(u)-\epsilon_j
\ge (1-\epsilon_j/\rho) h_{L-p}(u).
$$

最后一步使用 $h_{L-p}(u)\ge\rho$。支撑函数的大小刻画包含，所以对充分大的 $j$，$L_j$ 含有以 $p$ 为中心、比例为 $1-\epsilon_j/\rho$ 的 $L$ 的收缩像。这给出体积下极限的所需反向估计。若 $L$ 没有内部，它包含在一个真仿射子空间内，体积为零，上极限估计已足够。

对每个 $K_i$ 取有限 $1/j$ 网的凸包 $K_{ij}$。它们在 Hausdorff 距离下收敛到 $K_i$，因为凸包仍在 $K_i$ 内，$K_i$ 的每个点距网至多 $1/j$。固定 $\mathbf t\ge0$，相应和集的 Hausdorff 距离至多为 $\sum_i t_i/j$，因此 $P_{K_j}(\mathbf t)\to P_K(\mathbf t)$。

这些多面体多项式的各变量次数至多为 $d$。它们在有限网格 $\{1,\ldots,d+1\}^r$ 上的取值唯一决定全部系数。单变量时由非零多项式的零点个数可见，多变量时固定其余坐标，逐个变量作插值即可。于是每个系数都是网格取值的固定线性组合，也随 $j$ 收敛。极限系数仍非负，且总次数不为 $d$ 的系数仍为零。逐点取极限得到所求体积多项式。$\square$

这个证明沿用[第十一章](11_steiner_parallel_volumes_and_isoperimetry.md)用有限取值传递体积系数的办法。多面体部分的关键增量是固定法向以后能对支撑面作降维。一般混合体积的标准表述见 [Schneider，《Convex Bodies: The Brunn–Minkowski Theory》，第二增订版 §5.1 定理 5.1.7](https://doi.org/10.1017/CBO9781139003858)。

## 42.2 从一个系数读出不同凸体的贡献

**定义 42.2（混合体积）。** 对 $d$ 个非空紧凸集 $K_1,\ldots,K_d\subset\mathbb R^d$，定义 $V(K_1,\ldots,K_d)$ 为体积多项式中 $t_1\cdots t_d$ 的系数除以 $d!$。圆括号中的每个变量记录一个凸集，允许多个变量取相同凸集。

**命题 42.3（归一及各槽的可加性）。** 混合体积对各参数对称、平移不变、非负，且 $V(K,\ldots,K)=\operatorname{vol}_d(K)$。固定其他参数时，它对当前参数的 Minkowski 和可加，对非负伸缩为一次齐次。

**证明。** 调换集合及其伸缩参数同时调换多项式变量，所以系数不变。单独平移一个集合只平移总和，非负性来自定理 42.1。若所有参数都取 $K$，总和是 $(t_1+\cdots+t_d)K$，因为 $K$ 凸，所以系数为 $d!\operatorname{vol}_d(K)$。

把某个参数改成 $K_i+K_i'$ 时，先把 $K_i,K_i'$ 作为两个独立输入，最后令两者的伸缩变量为同一个 $t_i$。出现 $t_i$ 的一次项，只能来自这两个变量指数为 $(1,0)$ 或 $(0,1)$ 的项。其他变量都取一次，所以系数恰是两次分别使用 $K_i$ 与 $K_i'$ 的系数之和。将 $K_i$ 换成 $aK_i$ 对应代入 $at_i$，系数乘以 $a$，包括 $a=0$。$\square$

用 $K[j]$ 表示连续重复 $j$ 份 $K$，$j=0$ 时省去该参数。把 $d-j$ 份 $K$、$j$ 份 $L$ 先各自赋予不同变量，再按同组变量求和，可比较全乘积项与分组项的系数。具体地，若 $s^{d-j}t^j$ 的系数为 $c_j$，以两组变量的和分别替代 $s,t$ 后，全乘积项系数为 $(d-j)!j!c_j$。因此

$$
\operatorname{vol}_d(sK+tL)=
\sum_{j=0}^d\binom dj V\bigl(K[d-j],L[j]\bigr)s^{d-j}t^j.
\tag{42.4}
$$

在 $d=2$ 时的 $st$ 系数是 $2V(K,L)$，与[第十二章](12_planar_mixed_area_and_support_functions.md)的混合面积归一一致。取 $s=1,L=B_d$，式 (42.4) 的系数 $\binom djV(K[d-j],B_d[j])$ 就是[第十一章](11_steiner_parallel_volumes_and_isoperimetry.md)相应的平行体积系数。

**例 42.4（两块盒子的交叉项）。** 取三维单位立方体 $C=[0,1]^3$ 及盒子 $R=[0,1]\times[0,2]\times[0,4]$。和 $sC+tR$ 的三个边长为 $s+t,s+2t,s+4t$，故体积为 $s^3+7s^2t+14st^2+8t^3$。因此 $V(C,C,R)=7/3$，$V(C,R,R)=14/3$。这两个系数分别取一次来自 $R$ 的边长与两次来自 $R$ 的边长，尽管三维的体积只给每个盒子一个数。

## 习题

[查看本章题解](SOLUTIONS.md#第四十二章)

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 在 $\mathbb R^d$ 中令 $K_j=[0,v_j]$，$1\le j\le d$。求体积多项式及 $V(K_1,\dots,K_d)$，同时处理 $v_1,\ldots,v_d$ 线性相关的情形。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 令 $C=[0,1]^3$，$R=[0,a]\times[0,b]\times[0,c]$，其中 $a,b,c>0$。写出两种混合系数，并找出与 $C$ 体积相同、但 $V(C,C,R)>V(C,C,C)$ 的一个 $R$。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 设 $d\ge2$，$\Delta=\{x_i\ge0,\ \sum_i x_i\le1\}\subset\mathbb R^d$，$I=[0,e_1]$。沿平行于 $e_1$ 的直线切片，求 $\operatorname{vol}_d(s\Delta+tI)$ 及 $V(\Delta[d-1],I)$。说明 $s=0$ 时公式给出什么。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 在三维空间用单位球 $B_3$ 扩大单位立方体 $C$。将外层按最近点的位置拆成六个面、十二条棱和八个顶点的部分，算出 $\operatorname{vol}_3(C+tB_3)$。据此求 $V(C,C,B_3)$ 与 $V(C,B_3,B_3)$。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 设 $K,L,M$ 是三维非空紧凸集。仅用七个体积值 $\operatorname{vol}_3(K),\operatorname{vol}_3(L),\operatorname{vol}_3(M),\operatorname{vol}_3(K+L),\operatorname{vol}_3(K+M),\operatorname{vol}_3(L+M),\operatorname{vol}_3(K+L+M)$ 写出 $V(K,L,M)$。再由这个公式检验任一参数为单点时，混合体积为零。

</div>
