# 第二章　闭环归零以后留下的二阶增量

从原点先向右走一格，再向上走一格，与先向上再向右有相同的起点和终点。若沿途累积 $\int x^1\,\mathrm dx^2$，前一种走法得到 $1$，后一种得到 $0$。一个短段的坐标增量不记录方向的先后次序，而方程里的下一个方向可能要用已经变化过的状态。二阶增量记录的正是这一类信息。

## 2.1　计算一段并拼接两段

固定 $T>0$、整数 $d\ge1$，取 $E=\mathbb R^d$，配欧氏范数。用 $E^{\otimes2}$ 表示实二阶张量空间，在标准正交基下采用 Hilbert–Schmidt 范数，因而 $\|a\otimes b\|=\|a\|\|b\|$。以 $\tau(a\otimes b)=b\otimes a$ 表示交换因子，记 $\operatorname{Sym}D=(D+\tau D)/2$。对分段 $C^1$ 路径 $X\colon[0,T]\to E$，定义其二阶增量

$$
X_{s,t}=X_t-X_s,\qquad
\mathbb X_{s,t}=\int_s^t X_{s,r}\otimes\dot X_r\,\mathrm dr
\quad (0\le s\le t\le T).
$$

积分逐分段取 Riemann 积分。第 $(i,j)$ 个坐标是 $\int_s^t (X^i_r-X^i_s)\,\mathrm dX^j_r$，所以索引 $i$ 记录先积累的方向，$j$ 记录随后用于积分的方向。零长区间两阶增量都为零。若各段导数范数不超过 $L$，基本微积分给出 $\|X_{s,t}\|\le L(t-s)$，进而

$$
\|\mathbb X_{s,t}\|\le\int_s^t L(r-s)L\,\mathrm dr
=\tfrac12 L^2(t-s)^2.
$$

该积分还随两个端点连续变化。事实上 $B_t=\int_0^t X_r\otimes\dot X_r\,\mathrm dr$ 连续，而 $\mathbb X_{s,t}=B_t-B_s-X_s\otimes X_{s,t}$。

**命题 2.1（Chen 关系与对称部分）。** 上述二阶增量对每个 $0\le s\le u\le t\le T$ 满足

$$
\mathbb X_{s,t}=\mathbb X_{s,u}+\mathbb X_{u,t}+X_{s,u}\otimes X_{u,t},
\qquad
\operatorname{Sym}\mathbb X_{s,t}=\tfrac12 X_{s,t}\otimes X_{s,t}.
$$

**证明。** 在积分里切出 $[s,u]$。在余下的 $[u,t]$ 上，将 $X_{s,r}$ 写成 $X_{s,u}+X_{u,r}$。常量的积分是 $X_{s,u}\otimes X_{u,t}$，另一项是 $\mathbb X_{u,t}$，得到 Chen 关系。对称部分来自乘积法则

$$
\frac{\mathrm d}{\mathrm dr}(X_{s,r}\otimes X_{s,r})
=\dot X_r\otimes X_{s,r}+X_{s,r}\otimes\dot X_r.
$$

逐段积分后，中间分段端点抵消，左端剩 $X_{s,t}\otimes X_{s,t}$，右端为 $\tau\mathbb X_{s,t}+\mathbb X_{s,t}$。

一条直线若总增量为 $a$，其二阶增量为 $\frac12 a\otimes a$，这是对线性参数逐项积分得到的。两条直线依次走过 $a,b$ 时，再加入 $a\otimes b$。交换顺序使二阶增量改变 $a\otimes b-b\otimes a$，差恰在反对称部分。闭环更进一步：$X_{s,t}=0$ 时，整个二阶增量就是反对称的。在二维中正向单位圆的 $(1,2)$ 坐标给出累积面积，稍后可以直接算出来。

Chen 关系可写成一个乘法。对 $a,b\in E$、$A,B\in E^{\otimes2}$，令

$$
(a,A)\cdot(b,B)=(a+b,A+B+a\otimes b).
$$

三段相乘无论先合并哪两段，二阶项都等于 $A+B+C+a\otimes b+a\otimes c+b\otimes c$。因此乘法结合，且单位元是 $(0,0)$。代入公式可核对，$(a,A)$ 的双侧逆为 $(-a,-A+a\otimes a)$。若 $A,B$ 分别满足对称条件，乘积的对称部分由两项自身的二次项与 $\operatorname{Sym}(a\otimes b)$ 相加，恰等于 $\tfrac12(a+b)\otimes(a+b)$。线性增量的可加性与二阶增量的 Chen 关系合在一起，就是这种乘法下的拼接。

## 2.2　指定二阶数据的含义

固定 $1/3<\alpha\le1/2$，令 $\Delta_T=\{(s,t)\mid 0\le s\le t\le T\}$。一个**二阶 $\alpha$-Hölder 粗糙路径** $\mathbf X=(X,\mathbb X)$ 由 $\alpha$-Hölder 路径 $X\colon[0,T]\to E$ 与连续映射 $\mathbb X\colon\Delta_T\to E^{\otimes2}$ 组成，要求零长区间上 $\mathbb X_{t,t}=0$，且

$$
[\mathbb X]_{2\alpha}
=\sup_{0\le s<t\le T}\frac{\|\mathbb X_{s,t}\|}{(t-s)^{2\alpha}}<\infty,
\qquad
\mathbb X_{s,t}-\mathbb X_{s,u}-\mathbb X_{u,t}=X_{s,u}\otimes X_{u,t}.
$$

额外满足 $\operatorname{Sym}\mathbb X_{s,t}=\frac12 X_{s,t}\otimes X_{s,t}$ 时，称二阶粗糙路径为弱几何的。在这里我们按代数条件使用「弱几何」一词。下文对具体例子另外证明它能以增强路径的距离由光滑路径逼近。由于二阶量由两个一阶增量的乘积尺度定标，它的指数是 $2\alpha$。区间下界 $1/3$ 则给后续粗糙积分留出 $3\alpha>1$ 的缝合余量。

对起点都为零的增强路径，用距离

$$
\rho_\alpha(\mathbf X,\widetilde{\mathbf X})
=[X-\widetilde X]_{\alpha;[0,T]}+[\mathbb X-\widetilde{\mathbb X}]_{2\alpha}.
$$

两项分别对相应差取半范数。若距离为零，一阶路径差因起点为零而恒为零，二阶差在 $s<t$ 时为零且对角线上也为零。对称性和三角不等式由范数给出。

假如 $\mathbb A$ 与 $\mathbb B$ 都满足同一条 $X$ 的 Chen 关系，那么 $D_{s,t}=\mathbb A_{s,t}-\mathbb B_{s,t}$ 可加。设 $K_t=D_{0,t}$，可加性给出 $D_{s,t}=K_t-K_s$，反过来任何这样的差都保留 Chen 关系。两种提升都弱几何时，$K_t$ 取反对称张量值。特别地，若 $\mathbf X$ 已给定，$H\in E^{\otimes2}$ 且 $\tau H=-H$，则将 $\mathbb X_{s,t}$ 改为 $\mathbb X_{s,t}+(t-s)H$ 仍给出弱几何提升，因为

$$
\sup_{s<t}\frac{\|(t-s)H\|}{(t-s)^{2\alpha}}
\le \|H\|T^{1-2\alpha}.
$$

在较光滑一侧，指数量级本身就消除了这种自由度。

**命题 2.2（Young 区间里的唯一二阶增量）。** 若 $X\colon[0,T]\to E$ 为 $\alpha$-Hölder，$1/2<\alpha\le1$，则存在一个满足 Chen 关系和 $2\alpha$-Hölder 界的二阶增量。它由 Young 积分定义，对称部分与命题 2.1 一致。任何有同阶界并满足 Chen 关系的二阶增量都与它相同。

**证明。** 对固定的 $s$，把 $r\mapsto (v\mapsto X_{s,r}\otimes v)$ 当作从 $[s,T]$ 到 $\mathcal L(E,E^{\otimes2})$ 的被积路径。它是 $\alpha$-Hölder，半范数等于 $[X]_{\alpha;[s,T]}$。由[定理 1.3](01_variation_and_young_integration.md#13young-积分)取

$$
\mathbb X_{s,t}=\int_s^t X_{s,r}\otimes\mathrm dX_r.
$$

被积路径在 $s$ 处为零，因此 $[\mathbb X]_{2\alpha}\le C_{2\alpha}[X]_{\alpha;[0,T]}^2$。按积分可加性分段，在 $[u,t]$ 的分割和中把 $X_{s,r}$ 拆成 $X_{s,u}+X_{u,r}$，便得到 Chen 关系。这个关系与二阶界一起保证端点连续：移动任一端点产生一段长度趋零的二阶项，以及一因子趋零、另一因子有界的张量积项。在接近对角线时直接用二阶界。

在一份 $[s,t]$ 的分割上展开相邻的 $X_{s,t_i}\otimes X_{s,t_i}$ 之差。望远镜求和给出 $X_{s,t}\otimes X_{s,t}$ 等于二阶左端和、其转置以及 $\sum_iX_{t_i,t_{i+1}}\otimes X_{t_i,t_{i+1}}$ 三项之和。最后一项范数至多为 $[X]_{\alpha;[s,t]}^2(t-s)|P|^{2\alpha-1}$，取极限得对称条件。若两个增量满足假设，差 $D$ 可加且 $\|D_{u,v}\|\le C(v-u)^{2\alpha}$。求和给出 $\|D_{s,t}\|\le C(t-s)|P|^{2\alpha-1}$，让网格趋零即知 $D=0$。

在 $2\alpha\le1$ 时，后一条唯一性证明失效，而 $(t-s)H$ 给出了实际的选择空间。接下来的计算表明，光滑驱动经过逼近也会落到这个空间的不同点上。

## 2.3　看不见的小圆如何产生匀速面积

取周期为 $1$ 的平面路径 $q\colon\mathbb R\to\mathbb R^2$，$q(v)=(\cos(2\pi v)-1,\sin(2\pi v))$。每个整数处 $q=0$。在 $0\le t\le1$ 上设

$$
X^n_t=n^{-1/2}q(nt),\qquad
Q=\pi(e_1\otimes e_2-e_2\otimes e_1)
$$

其中 $n$ 为正整数，$\mathbb X^n$ 为 $X^n$ 的光滑二阶提升。在一圈 $[0,1]$ 上，第一交叉坐标是 $\int_0^1(\cos(2\pi v)-1)\,2\pi\cos(2\pi v)\,\mathrm dv=\pi$，第二个是 $\int_0^1\sin(2\pi v)(-2\pi\sin(2\pi v))\,\mathrm dv=-\pi$。对角项由命题 2.1 为零，所以该圈的二阶增量为 $Q$。重参数化及两次振幅因子给出每一整圈的二阶增量 $Q/n$。

**命题 2.3（小圆的增强极限）。** 对任意 $1/3<\alpha<1/2$，

$$
\rho_\alpha\bigl((X^n,\mathbb X^n),(0,\mathbb A)\bigr)\longrightarrow0,
\qquad
\mathbb A_{s,t}=(t-s)Q.
$$

一阶驱动在 $\alpha=1/2$ 时不以相应 Hölder 半范数趋零。

**证明。** $(0,\mathbb A)$ 满足弱几何条件：$\mathbb A$ 可加，值是反对称张量，且其 $2\alpha$-Hölder 界有限。写 $h=t-s>0$。由于单位圆相距至多 $2$，同时 $\|\dot X^n\|\le2\pi\sqrt n$，

$$
\|X^n_{s,t}\|\le\min(2n^{-1/2},2\pi\sqrt n\,h).
$$

分别对 $h\le1/n$ 与 $h\ge1/n$ 除以 $h^\alpha$，得到 $[X^n]_{\alpha;[0,1]}\le2\pi n^{\alpha-1/2}$。

当 $h\le1/n$，光滑积分的局部估计给出

$$
\|\mathbb X^n_{s,t}-hQ\|
\le 2\pi^2nh^2+h\|Q\|\le(2\pi^2+\|Q\|)h .
$$

除以 $h^{2\alpha}$，上界至多是 $(2\pi^2+\|Q\|)n^{2\alpha-1}$。当 $h\ge1/n$，取 $a=\lceil ns\rceil/n$ 和 $b=\lfloor nt\rfloor/n$，有 $s\le a\le b\le t$。中间 $[a,b]$ 只含整圈，每圈一阶增量都为零。反复用 Chen 关系得到 $\mathbb X^n_{a,b}=(b-a)Q$，当 $a=b$ 时公式仍成立。拼接两端剩下

$$
\mathbb X^n_{s,t}-(b-a)Q
=\mathbb X^n_{s,a}+\mathbb X^n_{b,t}
+X^n_{s,a}\otimes X^n_{b,t}.
$$

两条边段各不超过 $1/n$，二阶项各由 $2\pi^2/n$ 控制，交叉项至多 $4/n$。此外 $|h-(b-a)|\le2/n$。因此长段上除以 $h^{2\alpha}$ 后的误差不超过 $C n^{2\alpha-1}$，其中 $C=4\pi^2+4+2\|Q\|$ 同样支配短段的常数。两个半范数均趋于零。对 $\alpha=1/2$，取 $s=0$、$t=1/(2n)$，有 $\|X^n_{0,t}\|/t^{1/2}=2\sqrt 2$。

曲线 $X^n$ 最远只离原点 $2/\sqrt n$，全程总变差却为 $2\pi\sqrt n$。后一数值可以逐段由圆弧长求得，也可用习题 2.3 的等式与 $\|\dot X^n\|=2\pi\sqrt n$ 计算。这说明估计增强极限时，必须用每一短段和相邻段的关系。仅给出端点面积或全程变差都无法代替式中的 $2\alpha$-Hölder 界。

## 2.4　让方程读出看不见的面积

在 $[0,1]$ 上以任意光滑平面路径 $x$ 驱动状态 $(y,z)\in\mathbb R^2$，取 $x_0=0$、$(y_0,z_0)=(0,0)$，并令

$$
y'_t=(x^1)'_t,\qquad z'_t=y_t(x^2)'_t.
$$

积分第一式得到 $y_t=x^1_t$，再代入第二式得到 $z_t=\mathbb x^{12}_{0,t}$。两次积分还证明了这个光滑方程的解唯一。取 $x=X^n$ 时，$y$ 一致趋零，二阶收敛给出 $z_t\to\pi t$，而且在整个 $[0,1]$ 上一致。取每条逼近路径恒为零，同一个一阶极限却给出 $z=0$。增加的二阶输入区分了这两条逼近路线。

这里的方程恰好直接读出第二坐标积分。对一般向量场，$y$ 会随 $x$ 变化，被积项也需要自己的局部展开。保留这次变化的一阶响应，并把余项估计到二阶，是下一步构造积分所需的结构。

## 习题

<div data-mb-exercise="rough-02-01">

**2.1　同位移的两条折线。** 在平面先走 $a=(2,1)$ 再走 $b=(-1,1)$，或者先走 $b$ 再走 $a$，每段沿直线。分别给出整个区间的二阶矩阵、对称部分和两矩阵的差。

</div>

<div data-mb-exercise="rough-02-02">

**2.2　沿原路返回。** 对分段 $C^1$ 路径 $X\colon[0,T]\to E$，令 $\widetilde X_t=X_{T-t}$。用变量替换计算 $\widetilde{\mathbb X}_{0,T}$，并证明先走原路径、再原路返回时，两阶总增量都是零。

</div>

<div data-mb-exercise="rough-02-03">

**2.3　短段的弧长界。** 证明对分段 $C^1$ 路径及任意子区间 $[s,t]$，有 $V_1(X;[s,t])=\int_s^t\|\dot X_r\|\,\mathrm dr$，再由它给出 $\|\mathbb X_{s,t}\|\le \tfrac12 V_1(X;[s,t])^2$。说明全程弧长界与局部二阶时间幂次界在量词上的区别。

</div>

<div data-mb-exercise="rough-02-04">

**2.4　直线的全部弱几何提升。** 在 $[0,1]$ 上取 $X_t=(t,0)$ 与 $1/3<\alpha\le1/2$。证明二阶弱几何 $\alpha$-Hölder 提升恰好由一条从零出发的实值 $2\alpha$-Hölder 路径参数化，并给出公式。若改为 $1/2<\alpha\le1$，同样的 Chen、对称性及二阶时间幂次条件还允许多少选择？

</div>

<div data-mb-exercise="rough-02-05">

**2.5　面积随振幅怎样变。** 固定 $1/3<\alpha<1/2$，将小圆改为 $Z^n_t=n^{-\gamma}q(-nt)$。比较 $\alpha<\gamma<1/2$、$\gamma=1/2$ 和 $\gamma>1/2$ 时的一阶 Hölder 收敛、末端二阶张量和增强极限。

</div>
