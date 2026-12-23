# 第十章　Cauchy–Green 算子与局部 Dolbeault 正合性

给一个光滑函数指定它对共轭变量的导数，是在反过来求解 Cauchy–Riemann 方程。一维只有一条方程，积分核便能给出一个解；多添一个复坐标以后，各方向的导数处方就必须互相兼容。这里先把一维积分核的符号和奇点处理清楚，再把相同算子逐个用在不同坐标上。每一步只消除含有当前坐标微分的那部分，而且不会重新引入已消除的方向。证明不仅给出函数方程的解，也解释了更高次数的反全纯微分式为何在小多圆盘上局部正合。

## 10.1 一维逆算子从哪个符号开始

写 $z=x+iy$，取 $\partial_{\bar z}=(\partial_x+i\partial_y)/2$，$dA=dx\,dy$。对光滑紧支撑函数 $g$ 定义
$$
(Tg)(z)=\frac1\pi\int_{\mathbb C}\frac{g(\zeta)}{z-\zeta}\,dA(\zeta).
\tag{10.1}
$$
代换 $\xi=z-\zeta$，写成 $g(z-\xi)/\xi$ 的积分。对 $z$ 处在任意固定紧集，分子的所有固定阶导数只可能在同一个有界 $\xi$ 区域内非零，且 $1/|\xi|$ 在二维原点可积。因此 $Tg$ 光滑，可以把任何实导数移到 $g$ 上。在 $g$ 还光滑依赖额外参数、且紧支撑在参数紧集上统一时，相同理由也允许参数求导。

**引理 10.1（两个一维恒等式）。** 对 $g\in C_c^\infty(\mathbb C)$，有
$$
\partial_{\bar z}(Tg)=g,\qquad T(\partial_{\bar z}g)=g.
\tag{10.2}
$$

**证明。** 按前述求导公式，左端两种操作相同。选大圆盘使 $g$ 在边缘附近为零且包含 $z$，挖去 $z$ 周围半径为 $\epsilon$ 的小圆盘。在所得区域，外微分满足
$$
d\!\left(\frac{g(\zeta)}{z-\zeta}\,d\zeta\right)
=
2i\,\frac{\partial_{\bar\zeta}g(\zeta)}{z-\zeta}\,dA(\zeta),
$$
因为 $d\bar\zeta\wedge d\zeta=2i\,dA(\zeta)$。外圈积分为零；内圈按边界定向顺时针。在逆时针参数 $\zeta=z+\epsilon e^{i\theta}$ 下，$d\zeta/(z-\zeta)=-i\,d\theta$，所以实际内圈贡献在极限为 $2\pi i\,g(z)$。左边微分的面积积分由可积性可取 $\epsilon\to0$，除以 $2\pi i$ 便得到 $T(\partial_{\bar z}g)=g$。证毕。

虽然输入有紧支撑，$Tg$ 未必有紧支撑。下一章会区分一维的尾项和多维兼容条件带来的抵消。

## 10.2 多个方向的兼容条件

在 $\mathbb C^n$ 的开集上，写一个光滑 $(0,q)$-形式为
$$
\alpha=\sum_{|I|=q} a_I\,d\bar z_I,\qquad
\bar\partial\alpha=\sum_{|I|=q}\sum_{j=1}^n
(\partial_{\bar z_j}a_I)\,d\bar z_j\wedge d\bar z_I .
\tag{10.3}
$$
这里 $I$ 是严格递增的坐标指标列，$d\bar z_I$ 表示按此顺序的外积；每次把新微分放在左侧。对于函数，$I$ 为空而外积因子为 $1$。混合偏导数交换，但交换两个外积因子会改变符号，所以 $\bar\partial^2=0$。因此若 $\bar\partial u=\alpha$，必要条件是 $\bar\partial\alpha=0$。当 $q=1$，把 $\alpha$ 写成 $\sum_j a_j\,d\bar z_j$，这个条件就是
$$
\partial_{\bar z_i}a_j=\partial_{\bar z_j}a_i
\quad (1\le i,j\le n).
\tag{10.4}
$$
对于光滑函数，$\bar\partial u=0$ 等价于全纯：逐变量满足一维 Cauchy–Riemann 方程后，可在小多圆盘依次对各变量用 Cauchy 公式，得到第一章的多圆盘幂级数。

## 10.3 依次消去外积因子

**定理 10.2（小多圆盘上的 Dolbeault 正合性）。** 设 $P=\prod_{j=1}^n D_j$ 为多圆盘，$P'=\prod_{j=1}^n D'_j$，其中同心小圆盘各自紧包含于 $D_j$。若 $\alpha$ 是 $P$ 上光滑 $\bar\partial$-闭的 $(0,q)$-形式且 $1\le q\le n$，则有 $P'$ 上光滑 $(0,q-1)$-形式 $u$ 满足 $\bar\partial u=\alpha|_{P'}$。

**证明。** 令 $P_j=D'_1\times\cdots\times D'_j\times D_{j+1}\times\cdots\times D_n$，从 $P_0=P$ 与残差 $\alpha^{(0)}=\alpha$ 开始。归纳到第 $j$ 步时，残差 $\alpha^{(j-1)}$ 在 $P_{j-1}$ 上闭，而且外积项不含 $d\bar z_i$（$i<j$）。对任意 $i<j$，在 $\bar\partial\alpha^{(j-1)}$ 中，带 $d\bar z_i$ 的项只能来自其系数的 $\partial_{\bar z_i}$；写到标准外积基中后，这些分量彼此独立。因残差闭，各系数都关于先前坐标全纯。

把残差唯一写成
$$
\alpha^{(j-1)}=d\bar z_j\wedge\beta+\gamma,
$$
其中 $\beta,\gamma$ 都不含 $d\bar z_j$。取仅依赖第 $j$ 坐标的光滑截断 $\chi_j$，支撑紧包含于 $D_j$ 且在 $D'_j$ 上等于一。对 $\chi_j\beta$ 的各系数沿第 $j$ 坐标补零到整平面并应用 $T$，所得 $(0,q-1)$-形式记为 $u_j$。系数关于参数光滑，且 $\partial_{\bar z_j}u_j=\beta$ 在 $P_j$ 上按系数成立。由于先前方向的导数可进入积分，又因它们不作用在该截断上，所有 $\partial_{\bar z_i}u_j$ 在 $i<j$ 时仍为零。

故 $\alpha^{(j)}=\alpha^{(j-1)}-\bar\partial u_j$ 在 $P_j$ 上闭，不含 $d\bar z_j$，也不会重新出现先前的因子。进行完全部 $n$ 步后，正次数的形式若不含任何外积因子就只能是零。因此把各 $u_j$ 限制到 $P'$ 后相加即可。证毕。

当 $q=1$，这是向量形式的非齐次 Cauchy–Riemann 方程；两份解之差是全纯函数。更高次数时，两份解之差只一定是 $\bar\partial$-闭的形式，而不是系数逐项全纯。可对照 [MIT 多复变讲义第 4 讲](https://ocw.mit.edu/courses/18-117-topics-in-several-complex-variables-spring-2005/resources/18117_lec04/)。

**例题 10.3。** 若在 $\mathbb C^2$ 上取
$$
\alpha=(2\bar z_1z_2+\bar z_2)\,d\bar z_1+
(\bar z_1+2\bar z_2z_1)\,d\bar z_2,
$$
则两条交叉导数均为 $1$。先对第一方向取原函数 $\bar z_1^2z_2+\bar z_1\bar z_2$，处理后第二方向只剩 $2\bar z_2z_1$，加上 $\bar z_2^2z_1$ 即得一份全局多项式解。一般光滑系数未必有这种代数原函数，此时 (10.1) 取代形式上的逐项积分。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 设 $g$ 径向光滑，支撑在 $|\zeta|\le R$，且 $c=\int g\,dA\ne0$。求 $Tg(0)$ 及 $|z|>R$ 时的精确表达，再判断 $Tg$ 是否紧支撑。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 设 $q=1$，$\alpha=\bar z_2\,d\bar z_1+\bar z_1\,d\bar z_2$。先查兼容条件，求一份解，并描述在任意连通开集上所有光滑解。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 设 $\alpha=\bar z_2\,d\bar z_1$。固定 $z_2$ 时能解第一条方向方程；证明在任何非空开集上，两个方向的方程却不能同时成立。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 在 $\mathbb C^3$ 验证下式闭，并找一个只有 $d\bar z_1$ 分量的原形式：
$$
\alpha=(z_2\bar z_1+\bar z_3)\,d\bar z_1\wedge d\bar z_2
+\bar z_2\,d\bar z_1\wedge d\bar z_3 .
$$

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 设 $g(z_1,z_2)$ 光滑，关于 $z_1$ 全纯，定义在两个圆盘的乘积上。沿第二坐标分别用两份都等于一于小圆盘的截断和 (10.1) 得 $U,V$。证明在该小乘积内 $U,V$ 关于 $z_1$ 都全纯，且 $U-V$ 是双变量全纯函数。

</div>
