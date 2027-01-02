# 第十四章　第二变分、指标型与共轭点

测地线的能量对任意光滑固定端点变分的一阶导数为零，但这并不蕴含最短性。例如，在球面上从北极沿经线越过南极的测地线段不是全局最短路。本章利用能量的第二变分和 Jacobi 场，研究固定端点变分中的负指标方向与共轭点对最短性的限制。

## 14.1 固定端点时的二阶公式

取 $L>0$，设 $\gamma:[0,L]\to M$ 是单位速率测地线。对定义在 $(-\varepsilon,\varepsilon)\times[0,L]$ 上、光滑延至参数区间端点附近的变分 $F(s,t)$，要求 $F(s,0)=\gamma(0)$、$F(s,L)=\gamma(L)$。记 $T=\partial_tF$、$S=\partial_sF$，令 $V=S|_{s=0}$、$\dot\gamma=T|_{s=0}$。能量及指标型分别为
$$
\mathcal E(s)=\frac12\int_0^L |T|^2\,dt,\qquad
I(V,W)=\int_0^L
 \left(\langle D_tV,D_tW\rangle
       -\langle R(V,\dot\gamma)\dot\gamma,W\rangle\right)dt.
\tag{14.1}
$$
$D_t$ 表示沿基准曲线的协变导数。指标型定义亦适用于连续分段 $C^1$ 的场，此时积分按各段相加。该双线性型是对称的：记 $A(V)=R(V,\dot\gamma)\dot\gamma$，利用曲率张量首对、末对反对称及第一 Bianchi 恒等式，得到
$$
\langle A(V),W\rangle
=-\langle R(V,\dot\gamma)W,\dot\gamma\rangle
=\langle R(\dot\gamma,W)V,\dot\gamma\rangle
=\langle V,A(W)\rangle .
$$

**命题 14.1（第二变分）。** 对上述变分，$\mathcal E'(0)=0$，且
$$
\mathcal E''(0)=I(V,V).
\tag{14.2}
$$
每个光滑且在两端为零的场 $V$ 都能作为这样的变分场。若某个此类场满足 $I(V,V)<0$，则 $\gamma$ 不是最短曲线。

**证明。** 先用 $D_sT=D_tS$（命题 11.1）和分部积分，
$$
\mathcal E'(s)=\int_0^L\langle D_t S,T\rangle\,dt
=-\int_0^L\langle S,D_tT\rangle\,dt.
$$
边界项为零，因为端点固定。取 $s=0$，$D_t\dot\gamma=0$。再对 $s$ 求导，在 $s=0$ 时含 $D_tT$ 的项消失，余下 $-\int\langle V,D_sD_tT|_{s=0}\rangle\,dt$。由式 (11.2)，
$$
D_sD_tT=D_tD_sT+R(S,T)T=D_t^2S+R(S,T)T.
$$
再次分部积分，利用 $V$ 在两端为零，得到式 (14.2)。给定 $V$ 时，取 $F(s,t)=\exp_{\gamma(t)}(sV(t))$。第十二章在切丛上建立的局部流及有限时间光滑依赖同时适用于基点与初速度共同变化，故可流至时间 $1$ 的切向量构成 $TM$ 中的开集，并且指数映射在该开集上联合光滑。该开集包含整条参数曲线的零截面；由 $[0,L]$ 紧性，有共同的 $\varepsilon>0$，使 $|s|<\varepsilon$ 时上述变分有定义且光滑。因 $V$ 两端为零，端点保持不变；又由 $(d\exp_{\gamma(t)})_0=\mathrm{id}$ 知变分场恰为 $V$。若 $I(V,V)<0$，则小的非零 $s$ 使能量严格小于 $\mathcal E(0)=L/2$。Cauchy–Schwarz 给出 $F(s,\cdot)$ 的长度平方不超过 $2L\mathcal E(s)<L^2$，所以长度也严格减少。

## 14.2 第一次相遇之前，二阶形式严格为正

第十二章练习 12.3 给出 $(d\exp_p)_{t\dot\gamma(0)}$ 与始于零的 Jacobi 场的关系。对 $t>0$，改变初速度得到的变分场满足 $J(0)=0$；给定 $D_tJ(0)=w$ 时，它在时刻 $t$ 等于 $(d\exp_p)_{t\dot\gamma(0)}(tw)$。因此共轭时刻就是这个微分降秩的时刻。这里始终沿指定 $\gamma$ 而不是只看终点。

**定理 14.2（无共轭点的指标正性）。** 若 $\gamma(t)$ 对 $\gamma(0)$ 在 $0<t\le L$ 无共轭时刻，则对任意非零、两端为零的连续分段 $C^1$ 场 $V$，有 $I(V,V)>0$。

**证明。** 沿 $\gamma$ 选平行正交标架，将场写成欧氏列向量，协变导数写成普通导数。此标架由初始正交单位基解平行方程得到：沿曲线协变导数为零是关于坐标分量的线性常微分方程，在各紧时间子区间在线性系统的光滑有界系数条件下可延拓，由唯一性在相邻坐标域粘合；内积沿平行场恒定，故标架始终正交且单位。下文 Jacobi 矩阵初值问题同样是线性常微分方程，光滑系数在紧区间有界，解可延至整个 $[0,L]$。记 $A(t)$ 为曲率算子 $R(-,\dot\gamma)\dot\gamma$ 的对称矩阵。依 Jacobi 初值问题，存在矩阵 $Y$ 满足
$$
Y''+A(t)Y=0,\qquad Y(0)=0,\quad Y'(0)=\mathrm{id}.
$$
$Y(t)w$ 是初始导数为 $w$ 的 Jacobi 场。故 $Y(t)$ 对 $0<t\le L$ 可逆。在此定义 $B(t)=Y'(t)Y(t)^{-1}$。计算可知
$$
\frac{d}{dt}\left(Y^{\mathsf T}Y'-Y'^{\mathsf T}Y\right)
=-Y^{\mathsf T}AY+Y^{\mathsf T}A^{\mathsf T}Y=0.
$$
初值处括号为零，两侧分别乘 $Y^{-\mathsf T}$、$Y^{-1}$，得 $B$ 对称。由 Jacobi 方程又有 $B'+B^2=-A$。于是逐段配平方得到
$$
|V'|^2-\langle A V,V\rangle
=|V'-BV|^2+\frac{d}{dt}\langle BV,V\rangle .
\tag{14.3}
$$
在 $[\varepsilon,L]$ 上积分，相邻段在折点处的边界项抵消，因为 $V$ 连续。$L$ 端 $V(L)=0$。又 $Y(t)=t\,\mathrm{id}+O(t^3)$、$Y'(t)=\mathrm{id}+O(t^2)$（由 $Y''(0)=0$ 及光滑性），故 $B(t)=t^{-1}\mathrm{id}+O(t)$；$V(0)=0$ 且分段 $C^1$ 给 $V(t)=O(t)$，所以 $\langle B(t)V(t),V(t)\rangle\to0$。令 $\varepsilon\downarrow0$，$I(V,V)=\int_0^L|V'-BV|^2dt$。若积分为零，$(Y^{-1}V)'=0$ 在每个光滑段成立，由连续性各段为同一常向量，且 $Y(L)$ 可逆、$V(L)=0$，故这个常向量为零，与 $V$ 非零矛盾。

指标型的正性仅涉及固定端点变分的二阶项，不能据此推出相对于所有同端点路径的全局最短性。例如平坦圆柱的测地线可能绕行而不是全局最短路，尽管沿其 Jacobi 方程没有共轭时刻。

## 14.3 第一次相遇之后，可以在端点不动时缩短

**定理 14.3（内部共轭点阻止最短）。** 若存在 $a\in(0,L)$ 使 $\gamma(a)$ 沿 $\gamma$ 与 $\gamma(0)$ 共轭，则有光滑、两端为零的场 $V$ 满足 $I(V,V)<0$。

**证明。** 取非零 Jacobi 场 $J$，使 $J(0)=J(a)=0$。由初值唯一性 $D_tJ(a)\ne0$。令 $W$ 在 $[0,a]$ 等于 $J$，在 $[a,L]$ 为零。这是连续分段光滑场。若 $U$ 光滑且端点为零，分部积分和 Jacobi 方程给出
$$
I(W,U)=\langle D_tJ(a),U(a)\rangle .
$$
同样分部积分也给 $I(W,W)=0$，因为 $J$ 在 $[0,a]$ 两端为零。取在 $a$ 附近支撑的 $U$，使 $U(a)=-D_tJ(a)$（可将这个向量平移再乘光滑截断）。于是
$$
I(W+\varepsilon U,W+\varepsilon U)
=-2\varepsilon|D_tJ(a)|^2+\varepsilon^2 I(U,U)<0
$$
对足够小 $\varepsilon>0$ 成立。要去掉折点，在平行标架下，将 $W+\varepsilon U$ 的各坐标作连续 Lipschitz 零延拓，再以光滑近似恒等核卷积。这些卷积在区间上一致收敛，导数在 $L^2$ 收敛：导数有界，在有限个折点以外局部连续，故可用支配收敛。减去用两个端点值插成的仿射函数，使光滑逼近也严格在两端为零；该修正及其导数都趋于零。$I$ 对值和导数的 $L^2$ 收敛连续，因此某个光滑逼近仍有负指标，便可用命题 14.1。

**例题 14.4（端点正好共轭）。** 在单位球面取从北极到南极的经半圆，参数区间 $[0,\pi]$。平行单位法向 $N$ 给出端点皆零的 $V(t)=\sin(t)N(t)$，由 Jacobi 方程和分部积分 $I(V,V)=0$。然而该经半圆仍最短。事实上，余纬函数在整个球面连续，在去掉两极后光滑。对任何北极到南极的分段 $C^1$ 曲线，取 $0<\varepsilon<\pi/2$，令末时刻为首次达到余纬 $\pi-\varepsilon$ 的时刻，初时刻为在此之前最后一次达到余纬 $\varepsilon$ 的时刻。由连续性，这一段的余纬均在 $[\varepsilon,\pi-\varepsilon]$ 内，故不经过两极。由度量表达，$|\dot\theta|$ 不超过曲线速率，该段长度至少为两端余纬差 $\pi-2\varepsilon$。令 $\varepsilon\downarrow0$ 即得所求。定理 14.3 的共轭时刻必须落在开区间内。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 设 $V=f\dot\gamma$，其中 $f(0)=f(L)=0$，$W$ 沿 $\gamma$ 处处垂直于 $\dot\gamma$。求 $I(V,V)$ 和 $I(V,W)$。用结果说明负指标方向不必选切向分量。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 在截面曲率为正数 $K$ 的空间中，沿单位速率测地线取平行单位法向 $N$，令 $V(t)=\sin(\pi t/L)N(t)$。计算 $I(V,V)$，并说明其符号如何随 $L$ 改变。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 假定一个 $n\ge2$ 维黎曼流形的截面曲率恒为 $K$。沿定义在足够长区间上的单位速率测地线，写出所有满足 $J(0)=0$ 的 Jacobi 场。找出正共轭时刻及每个的重数；如果测地线只定义到某时刻，则仅计该区间内的时刻。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 平坦圆柱 $M=(\mathbb R/2\pi\mathbb Z)\times\mathbb R$ 取乘积度量，沿角坐标由 $0$ 走到 $L\in(\pi,2\pi)$，高度保持不变。证明路径无共轭点而不是最短路径；算出实际距离，并指出这里的较短路径为何不会与定理 14.2 矛盾。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 假定 $(0,L]$ 无共轭时刻。固定 $w\in T_{\gamma(L)}M$，证明存在唯一 Jacobi 场 $J$ 满足 $J(0)=0,J(L)=w$。在相同端点的分段光滑场里，求 $I(V,V)$ 的最小值并说明何时取到。

</div>
