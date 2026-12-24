# 第四十六章　非对称凸体的最大内接椭球，为什么还需要一条接触力的平衡条件

第四十四章已经对原点对称的凸体证明 John 椭球的接触方向分解，以及外包含的平方根维数界。若凸体不再关于原点对称，最大内接椭球不仅可以改变形状，也必须允许整体平移。这个新自由度在接触条件中增加一个向量平衡式：若接触法向的加权和不为零，就可能通过平移与少量形变同时增大椭球体积。本章证明任意凸体中的 John 分解，并利用零均值约束将外包含常数精确改成维数本身，最后用正单纯形检验其锐性。

## 46.1 任意凸体的最大体积椭球

令 $K\subset\mathbb R^d$ 为具有非空内部的紧凸集，$B$ 为标准闭单位球。任意非退化实椭球都可唯一写成

$$
E=c+TB,\qquad c\in\mathbb R^d,\quad T=T^{\mathsf T}>0.
$$

这里使用线性映射的极分解，将任意可逆线性映射的正交因子吸收到球中。椭球体积为 $\kappa_d\det T$，其中 $\kappa_d=|B|$。

要求 $E\subset K$ 等价于对所有单位向量 $u$，

$$
c\cdot u+|Tu|\le h_K(u),\qquad
h_K(u)=\max_{x\in K}x\cdot u .
\tag{46.1}
$$

任一可行椭球的中心 $c$ 位于有界集 $K$，而每个 $2Tu$ 都是椭球中两点之差，故 $\|T\|_{\mathrm{op}}\le\tfrac12\operatorname{diam}K$。将 $T$ 允许为半正定矩阵，满足 (46.1) 的参数集合是紧的。由于 $K$ 有内点，它包含一个小球，故最大行列式严格正，达到最大值的 $T$ 自动正定。于是最大体积内接椭球存在。

对任一此类最大椭球作仿射变换 $x\mapsto T^{-1}(x-c)$，可归一化为标准球 $B$，此变换将所有椭球体积统一乘一个固定正数，因此保持最大体积性质。下文先刻画这一归一化位置，再证明最大椭球实际上唯一。

## 46.2 接触条件的必要性：形状与平移同时扰动

假设 $B\subset K$，定义接触方向集合

$$
\mathcal U=\{u\in S^{d-1}:h_K(u)=1\},
$$

它为紧集。若 $B$ 是最大内接椭球，则 $\mathcal U$ 非空，否则紧致性会给 $h_K(u)>1$ 的统一余量，可略微放大球。接触的支撑平面 $x\cdot u=1$ 恰是在单位球接触点 $u$ 处的公共支撑平面。

**定理 46.1（非对称 John 接触分解）。** $B\subset K$ 为最大体积内接椭球当且仅当存在有限个 $u_i\in\mathcal U$ 与正系数 $c_i$ 使

$$
\boxed{
\sum_i c_i u_iu_i^{\mathsf T}=I_d,\qquad
\sum_i c_i u_i=0.}
\tag{46.2}
$$

**证明（必要性）。**在有限维向量空间 $\operatorname{Sym}(d)\times\mathbb R^d$ 中，考虑由 $(uu^{\mathsf T},u)$，$u\in\mathcal U$ 生成的凸锥 $\mathcal K$。此锥闭合：生成集合紧，第一分量迹恒为一，故任一非零锥元素可写成非负标量乘生成集合的凸包中的点。如果锥中序列收敛，其标量等于第一分量迹从而有界；取凸包中的收敛子列即可得极限仍在锥中。

若 $(I_d,0)\notin\mathcal K$，由有限维闭凸锥分离存在实对称矩阵 $S$ 和向量 $t$，使

$$
\operatorname{tr}S>0,\qquad
u^{\mathsf T}Su+t\cdot u\le0\quad(u\in\mathcal U),
$$

其中线性配对采用矩阵迹与通常内积的和。将 $S$ 略减去正的单位矩阵倍数 $\delta I_d$，取 $\delta>0$ 足够小，仍有 $\operatorname{tr}S>0$，但接触处不等式全部严格为负（以新的 $S$ 记之）。

现在扰动椭球为 $E_\varepsilon=\varepsilon t+(I+\varepsilon S)B$，当 $\varepsilon>0$ 充分小时，线性部分正定。其支撑函数在所有单位向量上一致展开

$$
h_{E_\varepsilon}(u)=1+\varepsilon(t\cdot u+u^{\mathsf T}Su)+O(\varepsilon^2).
$$

在接触集合的某个开邻域，线性项统一严格为负，故充分小正 $\varepsilon$ 时支撑函数不超过一，当然不超过 $h_K$。该邻域补集紧，与 $\mathcal U$ 不交，故 $h_K-1$ 有严格正的统一下界；取更小的 $\varepsilon$ 也使那里有 $h_{E_\varepsilon}\le h_K$。由 (46.1)，扰动椭球仍完全在 $K$ 中。然而

$$
\det(I+\varepsilon S)=1+\varepsilon\operatorname{tr}S+O(\varepsilon^2)>1,
$$

与最大性矛盾。因此 $(I_d,0)$ 位于锥中，正是 (46.2) 的有限非负表示（删去零系数即可得正系数）。必要性证毕。

两个条件都来自可变参数的线性项：第一条对应对称矩阵的形状变化，第二条对应中心位置变化。如果事先锁死椭球中心，后者便不能从这一扰动得出。

## 46.3 充分性、唯一性与维数外包含

现在证明定理 46.1 的充分性。假设 (46.2) 成立。取任何内接椭球 $E=c+TB$，$T$ 正定对称。每个接触方向满足 $c\cdot u_i+|Tu_i|\le1$。乘 $c_i$ 相加，由向量平衡与矩阵迹得到

$$
\operatorname{tr} T=\sum_i c_i u_i^{\mathsf T}Tu_i
\le\sum_i c_i|Tu_i|
\le\sum_i c_i=d.
$$

其中第一矩阵恒等式取迹给 $\sum_i c_i=d$，且 $u_i$ 为单位向量，所以 Cauchy–Schwarz 给中间不等式。对 $T$ 的 $d$ 个正特征值使用 AM–GM，

$$
\det T\le\left(\frac{\operatorname{tr}T}{d}\right)^d\le1.
$$

于是任何内接椭球体积不超过球，充分性成立。若体积相等，则所有特征值皆相等且迹为 $d$，故 $T=I_d$。此时接触不等式变为 $c\cdot u_i\le0$；其加权和为零且所有权为正，所以每项均零。由第一分解，$u_i$ 张成 $\mathbb R^d$，故 $c=0$。这不仅证明球位置中的唯一性，仿射变换回去还证明任意凸体的最大体积内接椭球唯一。

**推论 46.2（一般凸体的 John 界）。** 在归一化 $J(K)=B$ 时，

$$
B\subset K\subset d B.
\tag{46.3}
$$

更一般地若 $J(K)=c+TB$，则 $E\subset K\subset c+dTB$。

**证明。** 对任意 $x\in K$，记 $R=|x|$，$s_i=x\cdot u_i$，由接触支撑函数得 $s_i\le1$，由 Cauchy–Schwarz 得 $s_i\ge-R$。对这个区间中的实数有

$$
s_i^2\le (1-R)s_i+R
$$

因为 $(1-s_i)(s_i+R)\ge0$。乘权相加，结合两个接触分解，

$$
R^2=\sum_i c_i s_i^2
\le (1-R)\sum_i c_i s_i+R\sum_i c_i=dR .
$$

若 $R=0$ 当然满足；若 $R>0$，除以 $R$ 得 $R\le d$。因此得 (46.3)，并可反向仿射归一化。$\square$

在原点对称的情况，接触平面还有对边约束 $-1\le s_i\le1$，直接得 $R^2\le d$，所以第四十四章的 $\sqrt d$ 界更好。一般凸体中仅有上界一而缺少同样的下界，必须利用零加权均值作上述估计。

## 46.4 正单纯形达到维数界

在 $\mathbb R^{d+1}$ 的零和超平面 $H$ 中取

$$
u_i=\sqrt{\frac{d+1}{d}}\left(e_i-\frac{\mathbf1}{d+1}\right),
\qquad i=1,\ldots,d+1 .
$$

这些向量均为单位向量，且

$$
u_i\cdot u_j=-1/d\quad(i\ne j),\qquad
\sum_i u_i=0,\qquad
\sum_i u_iu_i^{\mathsf T}=\frac{d+1}{d}I_H .
$$

最后一式可用 $\sum_i(e_i-\mathbf1/(d+1))(e_i-\mathbf1/(d+1))^{\mathsf T}$ 等于 $H$ 上正交投影直接验证。定义

$$
K=\{x\in H:x\cdot u_i\le1\text{ 对全部 }i\}.
$$

这是包含单位球的正单纯形，具体顶点为 $v_i=-d u_i$。确实，对任意 $x\in K$ 令 $\lambda_i=(1-x\cdot u_i)/(d+1)\ge0$，则 $\sum_i\lambda_i=1$，且 $\sum_i\lambda_i v_i=x$（由上面矩阵恒等式）。反之每个 $v_i$ 满足对其他法向的内积一、自法向内积 $-d$，故属于 $K$，于是该集合确等于这些顶点的凸包。

每个 $u_i$ 都为接触方向，取权 $c_i=d/(d+1)$ 即满足 (46.2)，所以 $B$ 是其 John 椭球。每个顶点长度为 $d$，故 (46.3) 的常数恰好达到。在全体 $d$ 维非对称凸体中不能以更小常数统一替换它。由仿射等价，任意非退化 $d$ 单纯形的最大内接椭球均是此正单纯形椭球的相应仿射像；下章还会从重心坐标独立计算单纯形的最小不对称度。

## 习题

<div data-mb-exercise="ch46-ex01">

**46.1。** 在一维 $K=[a,b]$（$a<b$）的情形求 John 椭球及其中心，并把归一化对象的接触分解写出。

</div>

<div data-mb-exercise="ch46-ex02">

**46.2。** 证明 (46.2) 必有至少 $d+1$ 个接触向量（允许删除重复向量），并指出正单纯形如何达到此最少数目。

</div>

<div data-mb-exercise="ch46-ex03">

**46.3。** 在归一化 John 界中，若某点 $x\in K$ 达到 $|x|=d$，说明它对于所有有正权接触方向的内积只能取 $1$ 或 $-d$。

</div>

<div data-mb-exercise="ch46-ex04">

**46.4。** 对二维正三角形的接触向量 $(1,0)$、$(-1/2,\sqrt3/2)$、$(-1/2,-\sqrt3/2)$，验证分解权、三个顶点及外包含等号。

</div>

<div data-mb-exercise="ch46-ex05">

**46.5。** 在归一化 $J(K)=B$ 的条件下，若另一个内接椭球 $c+TB$ 与球同体积，直接证明它的中心和矩阵分别为零与恒等，不引用已经证明的唯一性结论。

</div>

[查看本章题解](SOLUTIONS.md#第四十六章)
