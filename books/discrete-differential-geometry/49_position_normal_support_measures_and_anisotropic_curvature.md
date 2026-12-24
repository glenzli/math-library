# 第四十九章　为了保留曲率方向，怎样把最近点和外法向一起记录并证明各向异性积分收敛

上一章的三个局部曲率测度记录了空间位置：凸多面体的面面积分布在面上，棱转角集中在整条棱上，顶点立体角集中到单点。可是一个顶点有整片外法锥，只用位置测度会忘记这些外法向究竟如何分布。本章把外偏移点的单位方向也作为变量，从而得到联合位置与法向的三项支持测度。我们证明它们同样按 Hausdorff 距离弱连续，并在光滑凸体上恢复通常曲率面积形式。最后利用外偏移面上的散度恒等式，导出这三项测度之间的三个 Minkowski 型关系。

## 49.1 联合外管测度及多面体系数

沿用上章全维紧凸体 $K\subset\mathbb R^3$。对 $x\notin K$ 定义

$$
 n_K(x)=\frac{x-\pi_K(x)}{\operatorname{dist}(x,K)}\in S^2 .
$$

由最近点判据 (48.1)，这个方向满足 $n_K(x)\cdot(q-\pi_K(x))\le0$ 对所有 $q\in K$，即在原最近点的某个外法向。定义联合位置–方向测度

$$
 \Xi_t^K(G)=\mathcal L^3\{x:0<\operatorname{dist}(x,K)\le t,\
                     (\pi_K(x),n_K(x))\in G\}
 \quad(G\subset\mathbb R^3\times S^2\text{ Borel}).
 \tag{49.1}
$$

映射在 $K$ 外连续，因此这是有限正测度；投影到第一坐标正好得到上一章的 $\mu_t^K$。它支撑在外法向关联集

$$
 \mathcal N(K)=\{(p,u):p\in\partial K,\ u\in S^2,\
                u\cdot(q-p)\le0\ \text{对所有 }q\in K\}.
 \tag{49.2}
$$

该集合闭且紧。这里必须排除 $x\in K$，否则方向分母零。

若 $K=P$ 为凸多面体，设 $n_F$ 为二维面的单位外法向，$\Gamma_e=N_e\cap S^2$ 为棱法锥的短大圆弧，$V_v=N_v\cap S^2$ 为顶点法锥对应的球面多边形。定义联合测度

$$
 \begin{aligned}
 \Sigma_2^P&=\sum_F (\mathcal H^2|_{F^\circ})\otimes\delta_{n_F},\\
 \Sigma_1^P&=\sum_e (\mathcal H^1|_{e^\circ})\otimes(\mathcal H^1|_{\Gamma_e}),\\
 \Sigma_0^P&=\sum_v \delta_v\otimes(\mathcal H^2|_{V_v}).
 \end{aligned}
\tag{49.3}
$$

球面的一维、二维 Hausdorff 测度采用单位球的弧长、面积；弧长 $\mathcal H^1(\Gamma_e)=\beta_e$，球面多边形面积为 $\Omega_v$。于是这三份测度投影到位置空间恰为 (48.3)。

**命题 49.1（多面体的联合局部 Steiner 式）。** 对任意 $t>0$，

$$
 \boxed{\Xi_t^P=t\Sigma_2^P+\frac{t^2}{2}\Sigma_1^P+
                                \frac{t^3}{3}\Sigma_0^P.}
 \tag{49.4}
$$

**证明。** 沿用上一章最近点在面胞相对内部的正交分解。将法向位移写成 $r u$，$0<r\le t$，$u$ 在相应单位法锥中。二维面的法向空间为一维，积分为 $\int_0^t dr=t$；棱的法向空间为二维，极坐标给径向因子 $\int_0^t r\,dr=t^2/2$，方向为 $\Gamma_e$ 弧长；顶点的三维极坐标给 $\int_0^t r^2dr=t^3/3$ 以及 $V_v$ 的球面面积。每一项的最近点位置与方向按对应乘积测度分离，因此对任何联合测试函数积分得到 (49.4)，并非只在测试函数为常数时成立。证毕。

## 49.2 支持测度的弱连续性

**定理 49.2（一般凸体的联合支持测度）。** 对任意全维紧凸体 $K$，存在唯一三个有限正测度 $\Sigma_i^K$（$i=0,1,2$），均支撑在 $\mathcal N(K)$，使得对所有厚度 $t>0$ 有

$$
 \Xi_t^K=t\Sigma_2^K+\frac{t^2}{2}\Sigma_1^K+
                           \frac{t^3}{3}\Sigma_0^K.
 \tag{49.5}
$$

若 $K_j\to K$ 按 Hausdorff 距离收敛且各体全维，则 $\Sigma_i^{K_j}\rightharpoonup\Sigma_i^K$。其位置边缘测度恰为 $C_i^K$。

**证明。** 上章已证明对全维极限，几乎每个外部积分点 $x$ 的外管指标在 $K_j\to K$ 时收敛，且最近点收敛。对任何满足 $0<\operatorname{dist}(x,K)\le t$ 且不落在外管边界的点，距离也趋于一个严格正值，因此

$$
 (\pi_{K_j}(x),n_{K_j}(x))\to(\pi_K(x),n_K(x)).
$$

取连续紧支联合测试函数，对外部点写出 (49.1) 的积分，使用统一有界支配。排除 $\partial K$、$\partial(K+tB)$ 的零测集后，若极限外管指标为零则最终指标为零，方向未定义处可令整被积函数为零；若为一则联合变量如上收敛。因此 $\Xi_t^{K_j}\rightharpoonup\Xi_t^K$ 对每个固定 $t>0$ 成立。

随后照搬上一章三个厚度的固定逆 Vandermonde 矩阵：先以三个不同正厚度的 $\Xi_t^K$ 定义三个有限有符号系数；由全维凸多面体逼近，(49.4) 的正系数测度弱收敛到它们，故正性成立。任意厚度下让多面体逼近通过 (49.4) 即得 (49.5)，从而系数独立于选取的三厚度且唯一。支撑性亦直接由三份外管输入均支撑在闭集 $\mathcal N(K)$。对一般 Hausdorff 收敛列再次使用固定逆矩阵，得到各 $\Sigma_i$ 的弱连续性。

最后，把 (49.5) 推前到第一坐标，所得左侧是 $\mu_t^K$。由 (48.9) 和三项系数的唯一性，位置边缘测度正是各 $C_i^K$。证毕。

这里保留联合位置与方向，因而比只知道二者的独立边缘分布更强。比如测试函数可以同时涉及 $p$ 的坐标和法向 $u$ 的方向系数，这正是后面各向异性曲率积分所需的结构。

## 49.3 光滑凸体的局部曲率密度

假设凸体 $K$ 边界为 $C^2$ 光滑闭曲面，记外单位法向 $n(p)$，主曲率约定为切向导数 $D n$ 的特征值 $\kappa_1,\kappa_2$（球半径 $R$ 的外法向给 $1/R$）。凸性使这两个曲率均非负：例如将局部边界表示为支撑切平面上方或下方的凸图，切向二阶导数按外法向约定给非负型。每个外点最近点在光滑边界上，法锥只有一条外法向半直线，故全外部可唯一写成

$$
 x=p+r n(p),\quad p\in\partial K,\quad r>0.
$$

反过来每个这样的点的最近点确为 $p$，由支撑不等式和 (48.1) 核对。沿两个主方向的切向微分伸缩因子为 $1+r\kappa_1,1+r\kappa_2$，径向导数为 $n(p)$。外部法向坐标的 Jacobian 因此为

$$
 J(p,r)=(1+r\kappa_1(p))(1+r\kappa_2(p))>0.
 \tag{49.6}
$$

注意这里只用凸性保证所有外法向射线没有最近点二义性，且 Jacobian 对所有 $r>0$ 正；并不是一般曲面的全距离管邻域定理。由局部坐标换元，任意联合连续测试函数 $\varphi$ 的积分为

$$
 \int \varphi\,d\Xi_t^K
 =\int_{\partial K}\varphi(p,n(p))
 \left[t+\frac{t^2}{2}(\kappa_1+\kappa_2)+
             \frac{t^3}{3}\kappa_1\kappa_2\right]dA(p).
 \tag{49.7}
$$

由三系数唯一性，得到

$$
 \begin{aligned}
 \int\varphi\,d\Sigma_2^K&=\int_{\partial K}\varphi(p,n(p))\,dA(p),\\
 \int\varphi\,d\Sigma_1^K&=\int_{\partial K}\varphi(p,n(p))(\kappa_1+\kappa_2)\,dA(p),\\
 \int\varphi\,d\Sigma_0^K&=\int_{\partial K}\varphi(p,n(p))\kappa_1\kappa_2\,dA(p).
 \end{aligned}
 \tag{49.8}
$$

用均值曲率 $H=(\kappa_1+\kappa_2)/2$ 以及 Gaussian 曲率 $K_G=\kappa_1\kappa_2$ 的通常记号，则 $C_1^K=2H\,dA$、$C_0^K=K_G\,dA$，恰解释了第 34 章棱曲率总量的系数二。

特别，对于任意一系列凸多面体 $P_j$ Hausdorff 收敛到这样的光滑凸体，弱连续性给所有连续测试函数的离散到光滑积分收敛。例如棱上各向异性弯曲量满足

$$
 \lim_{j\to\infty}\sum_{e\subset P_j}
 \int_e\int_{\Gamma_e}\varphi(p,u)\,du\,ds(p)
 =\int_{\partial K}2H(p)\varphi(p,n(p))\,dA(p).
 \tag{49.9}
$$

其中 $du$ 是相应单位球面弧长。仅有全局棱外角和收敛不能替代这份带连续方向权的结论。

## 49.4 顶层方向边缘为何与形状无关

**命题 49.3（Gaussian 支持测度的方向边缘）。** 对任意全维紧凸体 $K$，$\Sigma_0^K$ 推前到单位球方向空间后的测度，恰为标准球面积分布 $d\sigma(u)$。

**证明。** 对多面体 $P$，几乎每个单位方向使线性函数 $p\mapsto u\cdot p$ 在顶点集中有唯一最大点。非唯一情形意味着至少两个不同顶点的内积相同，导致 $u$ 位于有限个大圆的并，这个集合球面面积为零。所以几乎每个方向恰位于一个顶点法锥球面区域内，$\{V_v\}$ 在零测交叠之外覆盖整个单位球。由 (49.3)，把 $\Sigma_0^P$ 推前到 $u$ 的方向边缘即为这些区域上的标准球面积之和，恰为 $d\sigma$。

对一般 $K$，取凸多面体 Hausdorff 逼近，按定理 49.2 联合测度弱收敛。对只依赖方向的连续测试函数，可乘一个在所有凸体支撑上为一的空间紧支函数，故方向边缘也弱收敛。每份多面体的方向边缘都是同一个标准球面积分布，极限仍为它。证毕。

于是包括曲面存在平坦部分在内的任何全维凸体，其 $C_0$ 总质量都为 $4\pi$。方向分布是均匀标准球面积，但位置分布一般依赖形状；两者不矛盾。

## 49.5 由外偏移面散度公式导出 Minkowski 关系

对于凸多面体 $P$，其半径 $t>0$ 的外偏移边界由平行面、圆柱弧面、球面片组成。最近点为 $p$、方向为 $u$ 的外偏移点是 $p+t u$，其外法向为 $u$（因为 $q+t v$ 为偏移体任意点时，
$u\cdot((q+tv)-(p+tu))\le0+t(u\cdot v-1)\le0$）。各类面片的面积系数分别是 $1,t,t^2$ 乘以 (49.3) 中对应联合面、棱、顶点测度。可直接通过圆柱半径 $t$ 和球面半径 $t$ 核对，面片交界零面积。

对向量场 $X(x)=x$，在偏移体上应用散度定理（这些面片提供分片光滑边界），得

$$
 3\operatorname{Vol}(P+tB)
 =\int (p+t u)\cdot u\,d(\Sigma_2^P+t\Sigma_1^P+t^2\Sigma_0^P).
 \tag{49.10}
$$

令 $c_i=C_i^P(\mathbb R^3)$。左端由 (48.4) 为
$3\operatorname{Vol}(P)+3tc_2+\frac32t^2c_1+t^3c_0$；
右端按幂次展开分别为
$\int p\cdot u\,d\Sigma_2^P$、$\int p\cdot u\,d\Sigma_1^P+c_2$、$\int p\cdot u\,d\Sigma_0^P+c_1$、$c_0$。
比较前三个系数，得到重要恒等式。

**定理 49.4（联合测度的 Minkowski 积分关系）。** 任意全维紧凸体 $K$ 都满足

$$
 \boxed{\begin{aligned}
 \int p\cdot u\,d\Sigma_2^K(p,u)&=3\operatorname{Vol}(K),\\
 \int p\cdot u\,d\Sigma_1^K(p,u)&=2C_2^K(\mathbb R^3),\\
 \int p\cdot u\,d\Sigma_0^K(p,u)&=\tfrac12 C_1^K(\mathbb R^3).
 \end{aligned}}
 \tag{49.11}
$$

**证明。** 多面体情形已经由 (49.10) 和全局 Steiner 系数比较建立。对一般凸体取凸多面体逼近，各支撑在共同紧区域上，联合弱收敛适用于 $p\cdot u$（可乘空间紧支截止），系数总质量也弱连续。凸体体积连续可由其指标函数几乎处处收敛（上一章内部点、外部点与零测边界的论证）和有界支配证明。让多面体趋于 $K$，得到 (49.11)。证毕。

特别在 $\mathcal N(K)$ 上有 $p\cdot u=h_K(u)$，且由命题 49.3，第三式给

$$
 \int_{S^2}h_K(u)\,d\sigma(u)
 =\tfrac12 C_1^K(\mathbb R^3).
 \tag{49.12}
$$

这使支撑函数的平均值与棱曲率的总量相联系，且其形式在任意凸体下保持。它说明联合位置–方向测度不仅能控制局部曲率收敛，也自然储存凸几何中的整体积分关系。

## 习题

<div data-mb-exercise="ch49-ex01">

**练习 49.1。** 对半径 $R$ 的球，计算 $C_2,C_1,C_0$ 的总质量，并逐一核对 (49.11)（球心取原点）。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2。** 对边长 $L$、中心在原点的正方体，求 $\int u_1^2\,d\Sigma_i$ 对 $i=2,1,0$ 的三个值（$u_1$ 为法向第一坐标）。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3。** 对长方体 $[0,a]\times[0,b]\times[0,c]$，写出 $\Sigma_2$ 的方向边缘（六个法向的原子质量），并核对 $\int u\,d\Sigma_2=0$。

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4。** 设一系列凸多面体 Hausdorff 收敛到半径一的球。证明其棱曲率总和 $\sum_e L_e\beta_e$ 收敛至 $8\pi$，并说明在联合测度意义下对应的法向方向边缘趋于什么测度。

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5。** 对中心在原点、边长 $2a,2b,2c$ 的长方体，支撑函数为 $h_K(u)=a|u_1|+b|u_2|+c|u_3|$。直接积分 $\int_{S^2}|u_1|d\sigma=2\pi$，并用 (49.12) 核对棱外角总量。

</div>

[查看本章题解](SOLUTIONS.md#第四十九章)
