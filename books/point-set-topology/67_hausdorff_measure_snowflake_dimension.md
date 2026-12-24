# 第六十七章　Hausdorff 维数：同一个拓扑空间为什么可以有不同的度量维数

此前讨论的覆盖维数完全由拓扑结构决定，即使更换兼容度量也不会改变。度量空间还有一种基于直径幂次与覆盖成本的维数：它不仅关心能否把空间分成许多小区域，还量化这些区域需要多少尺度成本。这个量称为 Hausdorff 维数。本章从小直径覆盖的定义出发，证明零测集经过 Lipschitz 映射仍为零测集，计算欧氏立方体的维数，再通过改变普通区间的度量构造拓扑维数保持而 Hausdorff 维数变大的例子，为下一章证明两种维数之间的一般关系准备工具。

## 67.1　直径幂次与任意细覆盖

设 $(X,d)$ 为度量空间，$A\subseteq X$，指数 $s>0$，尺度 $\delta>0$。定义未乘归一化常数的 Hausdorff 覆盖量
$$
\mathcal H^s_\delta(A)
=\inf\left\{\sum_{j=1}^\infty(\operatorname{diam}U_j)^s:
A\subseteq\bigcup_{j=1}^\infty U_j,\
\operatorname{diam}U_j<\delta\right\}.
\tag{67.1}
$$
允许有限覆盖，视为在后面补空集；直径按给定度量取值，空集直径规定为零。覆盖成员不要求开，也不要求可测。若不存在满足条件的可数覆盖，取下确界为正无穷。

当 $\delta$ 减小时，允许的覆盖族变少，所以 $\mathcal H^s_\delta(A)$ 非减。于是可定义
$$
\mathcal H^s(A)=\lim_{\delta\downarrow0}\mathcal H^s_\delta(A).
$$
这个定义与有些教材所使用的归一化 Hausdorff 测度相比可能差一个仅依赖 $s$ 的正常数，但零集与维数不受影响。我们只需要 $s>0$ 的情形。

**引理 67.1（指数变化与有限零集并）。** 若 $\mathcal H^s(A)=0$ 且 $t>s$，则 $\mathcal H^t(A)=0$。此外有限多个 $\mathcal H^s$ 零集的并仍为零集。

**证明。** 对直径小于 $\delta$ 的任意覆盖成员 $U_j$，有
$$
(\operatorname{diam}U_j)^t
\leq \delta^{t-s}(\operatorname{diam}U_j)^s.
$$
求和再取下确界，得 $\mathcal H^t_\delta(A)\leq\delta^{t-s}\mathcal H^s_\delta(A)$。由于 $\mathcal H^s(A)=0$，每个固定尺度下的量都为零，故每个 $\mathcal H^t_\delta(A)$ 也为零，取极限得第一项。

对有限个零集 $A_1,\ldots,A_r$，给定尺度 $\delta$ 和预算 $\varepsilon>0$，每个 $A_i$ 都可用直径小于 $\delta$ 的可数集族覆盖，且对应代价小于 $\varepsilon/r$。合并所有这些覆盖，仍为可数族，覆盖并集，总代价小于 $\varepsilon$。由 $\varepsilon$ 可任意小，得并集在该尺度的量为零，对全部尺度均如此。证毕。

定义 Hausdorff 维数
$$
\dim_H A=\inf\{s>0:\mathcal H^s(A)=0\}.
\tag{67.2}
$$
若右侧集合为空，约定维数无穷。由引理可知，若某个指数严格大于 $\dim_H A$ 且维数有限，则该指数的 Hausdorff 量为零。因此这个定义记录的是覆盖成本由非零转为零的临界指数，而非开覆盖重数。

## 67.2　Lipschitz 映射不提高 Hausdorff 维数

**定理 67.1（Lipschitz 映射保持零量）。** 若 $f:A\to Y$ 满足
$$
d_Y(f(x),f(y))\leq Ld(x,y)\qquad(x,y\in A)
$$
且 $0<L<\infty$，则对每个 $s>0$，
$$
\mathcal H^s(f(A))\leq L^s\mathcal H^s(A).
\tag{67.3}
$$
特别地 $\dim_H f(A)\leq\dim_H A$。对常值映射也有相同的维数不等式。

**证明。** 对式 (67.1) 的任意一个覆盖 $(U_j)$，必要时把成员与 $A$ 相交再删空集，得到覆盖 $A$ 的所需子集，直径不增加。其像覆盖 $f(A)$，每个像的直径不超过 $L\operatorname{diam}U_j<L\delta$，因此
$$
\mathcal H^s_{L\delta}(f(A))
\leq L^s\sum_j(\operatorname{diam}U_j)^s.
$$
对所有原覆盖取下确界，再令 $\delta$ 趋于零，得式 (67.3)。若 $\mathcal H^s(A)=0$，则像同样为零，于是依定义取临界指数得维数不等式。若 $f$ 常值，其非空像为一个单点，在每个正指数下量均为零，故维数零，也满足不等式。证毕。

特别地若 $f$ 为双 Lipschitz 双射，即 $f$ 和 $f^{-1}$ 均 Lipschitz，则对两方向应用定理可知 Hausdorff 维数相等。但普通同胚没有给出距离变化的固定比例界，因此不能直接使用这一结论。

## 67.3　欧氏空间中有体积的集合不能具有过低的覆盖成本

**引理 67.2（正整数维欧氏开集的正 Hausdorff 量）。** 对正整数 $k$，若集合 $A\subseteq\mathbb R^k$ 包含一个非空普通开集，则 $\mathcal H^k(A)>0$。

**证明。** 在该开集中选一个边长为 $a>0$ 的闭 $k$ 维立方体 $Q$。给定任意直径有限的覆盖成员 $U\subseteq\mathbb R^k$，记直径为 $d_U$。每个坐标在 $U$ 中的极大上确界与极小下确界之差不超过 $d_U$，因为任意两点的单坐标差不超过其欧氏距离。因此 $U$ 包含于一个边长均不超过 $d_U$ 的闭长方体。若 $U$ 为空则忽略；直径为零时相应长方体体积为零。

由 Lebesgue 外测度的单调性和可数次可加性，对任何覆盖 $A$ 的可数族 $(U_j)$，有
$$
a^k=\operatorname{vol}_k(Q)
\leq\sum_j(\operatorname{diam}U_j)^k.
$$
这是因为这些长方体的并覆盖 $Q$，且各自体积不超过对应的直径幂次。对于任意尺度 $\delta$ 取下确界，得 $\mathcal H^k_\delta(A)\geq a^k$，最终 $\mathcal H^k(A)\geq a^k>0$。证毕。

推论是：在有限维欧氏空间的一个 $m$ 维仿射子空间中，如果一个集合含有非空的相对开球，且 $1\leq k\leq m$，那么它的 $\mathcal H^k$ 不为零。因为正交投影到一个 $k$ 维子空间是 $1$ Lipschitz 映射，在该相对开球上的像含有一个 $k$ 维开球。若原集合的 $\mathcal H^k$ 为零，定理 67.1 会迫使像也为零，与引理 67.2 矛盾。下一章将利用这个结论为有限单纯形内部寻找避开某个零集的点。

## 67.4　欧氏立方体的 Hausdorff 维数

**命题 67.1（立方体的度量维数）。** 对正整数 $k$，有
$$
\dim_H[0,1]^k=k
$$
（采用普通欧氏度量）。

**证明。** 因立方体包含非空开集，由引理 67.2 得 $\mathcal H^k([0,1]^k)>0$。若任意较小的正指数 $s<k$ 的量为零，则由引理 67.1 得 $\mathcal H^k=0$，矛盾。因此 $\dim_H[0,1]^k\geq k$。

对任意 $s>k$，将各坐标轴划分为 $N$ 个等长闭段，得到总计 $N^k$ 个小立方体覆盖整个原立方体。每个小立方体的欧氏直径为 $\sqrt k/N$，代价和为
$$
N^k\left(\frac{\sqrt k}{N}\right)^s
=k^{s/2}N^{k-s}.
$$
当 $N\to\infty$ 时，尺度趋零且代价趋零。因此对任意固定 $\delta>0$，可以取任意大的 $N$ 使尺度小于 $\delta$，并让代价任意小，故 $\mathcal H^s_\delta([0,1]^k)=0$。最终 $\mathcal H^s=0$，得维数至多 $k$。两边结合得命题。证毕。

由于第六十二章已经独立算出普通欧氏立方体的覆盖维数为 $k$，这里得到两种维数相同的一类基本例子。没有使用更复杂的覆盖维数比较定理来反推其中任何一项。

## 67.5　雪花度量改变 Hausdorff 维数却不改变开集

取一个度量空间 $(X,d)$ 和指数 $0<\alpha\leq1$。定义
$$
d_\alpha(x,y)=d(x,y)^\alpha.
$$
这是一个度量，因为对 $a,b\geq0$，有 $(a+b)^\alpha\leq a^\alpha+b^\alpha$（例如 $a+b>0$ 时使用 $u^\alpha\geq u$ 对 $u\in[0,1]$ 成立），于是原有三角不等式提升为新度量的三角不等式。它与 $d$ 定义同一拓扑，因为 $d_\alpha$ 的半径 $r$ 开球恰等于 $d$ 的半径 $r^{1/\alpha}$ 开球。此改变称为雪花度量。

**定理 67.2（雪花度量的 Hausdorff 维数）。** 对任意 $A\subseteq X$，
$$
\dim_H^{d_\alpha}A=\frac{1}{\alpha}\dim_H^d A.
\tag{67.4}
$$

**证明。** 因幂函数连续严格递增，任意集合的 $d_\alpha$ 直径等于其 $d$ 直径的 $\alpha$ 次幂。于是 $\operatorname{diam}_{d_\alpha}U<\delta$ 恰当且仅当 $\operatorname{diam}_dU<\delta^{1/\alpha}$。对每次这样的覆盖，代价满足
$$
(\operatorname{diam}_{d_\alpha}U)^s
=(\operatorname{diam}_dU)^{\alpha s}.
$$
所以定义式直接给出
$$
\mathcal H^{s,d_\alpha}_{\delta}(A)
=\mathcal H^{\alpha s,d}_{\delta^{1/\alpha}}(A).
$$
令 $\delta$ 趋于零，得到 $\mathcal H^{s,d_\alpha}(A)=\mathcal H^{\alpha s,d}(A)$。令这些量转为零的指数相应变化，按式 (67.2) 取下确界即可得 (67.4)。若原维数为无穷，两个指数零集均为空，同样成立。证毕。

特别取 $X=[0,1]$、$d$ 为普通距离、$\alpha=1/2$。由命题 67.1 原 Hausdorff 维数为一，改度量后 Hausdorff 维数为二。然而拓扑没有改变，所以覆盖维数仍为一。这是两种维数不同的完全明确例子：两者之间的区别不一定来自复杂的分形集合，也可能仅来自相同拓扑下选择了不同的尺度变化方式。

## 习题

[查看本章题解](SOLUTIONS.md#第六十七章)

<div data-mb-exercise="ch67-ex01" data-mb-answer="ch67-ex01-answer">

**练习 67.1（可数点集的覆盖成本）。** 设 $A$ 为度量空间中至多可数的集合。证明每个 $s>0$ 都满足 $\mathcal H^s(A)=0$，故 $\dim_H A=0$。

</div>

<div data-mb-exercise="ch67-ex02" data-mb-answer="ch67-ex02-answer">

**练习 67.2（欧氏立方体的正成本）。** 若可数个直径 $d_j$ 的集合覆盖边长为二的平面正方形，证明 $\sum_jd_j^2\geq4$。若所有成员直径小于 $\delta$，进一步对 $0<s<2$ 给出 $\sum_j d_j^s$ 的下界。

</div>

<div data-mb-exercise="ch67-ex03" data-mb-answer="ch67-ex03-answer">

**练习 67.3（Lipschitz 投影）。** 证明正交投影 $\mathbb R^3\to\mathbb R^2$ 为 $1$ Lipschitz 映射，并由引理 67.2 与定理 67.1 证明普通三维单位开球的 $\mathcal H^2$ 不为零。

</div>

<div data-mb-exercise="ch67-ex04" data-mb-answer="ch67-ex04-answer">

**练习 67.4（雪花度量的尺度变化）。** 在 $[0,1]$ 上使用度量 $d_{1/3}(x,y)=|x-y|^{1/3}$。计算它的 Hausdorff 维数及覆盖维数。若用 $N$ 个等长区间覆盖，计算对应三次幂的直径代价总和。

</div>

<div data-mb-exercise="ch67-ex05" data-mb-answer="ch67-ex05-answer">

**练习 67.5（双 Lipschitz 与仅同胚的区别）。** 证明普通区间与平方根雪花度量区间的集合恒等映射为同胚，但由普通区间到雪花区间的恒等映射不 Lipschitz，且两个度量空间之间不存在任何双 Lipschitz 双射。

</div>
