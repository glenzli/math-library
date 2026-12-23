# 第十六章　在平边上先做切向差商，再由方程找回法向导数

在内部，可以把试验函数向任一坐标方向推一点；在边界附近，向外推会读到区域之外，向内推也可能破坏零边值。譬如 $u(x)=x_d$ 在平边上为零，但沿法向作差商，边上的值立即变成 $1$。边界估计因此先避开法向平移，用切向差商得到混合二阶导数，最后再借方程恢复缺失的那一项。

## 16.1　试验函数不能离开平面

令 $d\ge2$，$Q_R^+=(-R,R)^{d-1}\times(0,R)$，其底面为 $x_d=0$。设实矩阵 $A$ 一致椭圆，满足
$$
\xi\cdot A(x)\xi\ge\lambda|\xi|^2,\qquad
\|A(x)\|_{\mathrm{op}}\le\Lambda,\qquad
\|A(x)-A(y)\|_{\mathrm{op}}\le K|x-y|,
$$
不要求对称。设 $u\in H^1(Q_R^+)$ 在底面有零迹，且对每个 $\phi\in H_0^1(Q_R^+)$ 有
$$
\int_{Q_R^+} A\nabla u\cdot\nabla\phi=\int_{Q_R^+}f\phi,\qquad f\in L^2(Q_R^+).
\tag{16.1}
$$
不要求 $u$ 在其他面为零；只是这部分边界离我们想估计的区域有正距离。矩形盒的迹和零迹判据由[第十章](10_traces_and_compactness_on_the_cube.md)在立方体上的结果经仿射换元得到。

**定理 16.1（平坦 Dirichlet 边界的二阶估计）。** 对任意 $0<r<R$，有 $u\in H^2(Q_r^+)$，并且
$$
\|D^2u\|_{L^2(Q_r^+)}
\le C\bigl(\|\nabla u\|_{L^2(Q_R^+)}+\|f\|_{L^2(Q_R^+)}\bigr),
\tag{16.2}
$$
其中 $C$ 只依赖维数、$\lambda,\Lambda,K$ 与 $R-r$。这里 $Q_r^+$ 的闭包也碰到底面，所以不同于在内点球上证明同样形式的估计。

**证明（切向部分）。** 取光滑截止 $0\le\eta\le1$，使它在 $Q_r^+$ 上为一，离侧面和顶面留出距离，而允许在底面为一；可取 $\|\nabla\eta\|_\infty\le C_d/(R-r)$。固定切向指标 $k<d$，以 $\delta_hu(x)=(u(x+he_k)-u(x))/h$ 记差商，只取足够小的 $|h|$。置 $v_h=\delta_hu$、$w=\eta^2 v_h$。沿底面的平移保持底面；迹与这样的平移在对应小盒上交换，可先对光滑函数核对，再用 $H^1$ 逼近和迹连续性。所以 $w$ 的底面迹为零，侧面和顶面迹也因截止为零。$\phi=-\delta_{-h}w$ 同样零迹，在 (16.1) 中合法。

用[第十四章](14_difference_quotients_and_local_energy_estimates.md)的差商分部积分，得到
$$
\int(A_h\nabla v_h+(\delta_h A)\nabla u)\cdot\nabla w
=-\int f\,\delta_{-h}w,\qquad A_h(x)=A(x+he_k).
\tag{16.3}
$$
各项仅在截止及其平移所涉及的盒内计算。令 $X=\|\eta\nabla v_h\|_2$、$Y=\|v_h\nabla\eta\|_2$、$U=\|\nabla u\|_{L^2(Q_R^+)}$、$F=\|f\|_{L^2(Q_R^+)}$。由于 $w$ 的零迹允许作 $H^1$ 零延拓，$\|\delta_{-h}w\|_2\le\|\partial_k w\|_2\le X+2Y$。再展开 $\nabla w=\eta^2\nabla v_h+2\eta v_h\nabla\eta$，得
$$
\lambda X^2\le 2\Lambda XY+KU X+2KUY+F(X+2Y).
$$
切向差商的范数估计给 $Y\le\|\nabla\eta\|_\infty U$；Young 不等式吸收含 $X$ 的线性项，故 $X\le C(U+F)$，其中常数不依赖 $h$。于是 $\delta_h\partial_j u$ 对每个 $j$ 在整个 $Q_r^+$ 的 $L^2$ 中一致有界。取弱收敛子列，对 $Q_r^+$ 内的紧支撑光滑测试函数用差商分部积分识别其极限，就得到 $\partial_k\partial_j u\in L^2(Q_r^+)$ 及上述范数界。这一步并没有把测试函数从底面移到外边去。

## 16.2　已经知道的混合导数，足以解出剩下的通量

**证明（法向部分）。** 分布方程给
$$
\partial_d(A_{dd}\partial_d u)
=-f-\sum_{(i,j)\ne(d,d)}\partial_i(A_{ij}\partial_j u)
\quad\text{于 }Q_r^+.
\tag{16.4}
$$
在和式中，只要 $i$ 或 $j$ 切向，$\partial_i\partial_j u$ 就是刚才已知的 $L^2$ 函数；交换的是分布导数，所以不假设经典二阶导存在。系数的弱一阶导有界，故每项
$\partial_i(A_{ij}\partial_j u)=(\partial_i A_{ij})\partial_j u+A_{ij}\partial_i\partial_j u$
均在 $L^2$，并由 $C(U+F)$ 控制。令 $z=A_{dd}\partial_d u$，则 $z$ 与 $\partial_d z$ 都在 $L^2$。由椭圆性 $A_{dd}\ge\lambda$，其倒数有界且 Lipschitz；沿最后一维对 $\partial_d u=A_{dd}^{-1}z$ 用弱乘积公式，得到
$$
\partial_d^2u=A_{dd}^{-1}\partial_d z
-A_{dd}^{-1}(\partial_d A_{dd})\,\partial_d u\in L^2(Q_r^+).
$$
右侧也有 $C(U+F)$ 的界，定理得证。这里先证通量的导数可以作为函数存在，再除掉正系数；不能直接把一个尚未知阶的分布乘以不够光滑的系数后宣布它是 $L^2$。

例如在二维取
$$
A(x,y)=\begin{pmatrix}2&1/2\\0&1+y\end{pmatrix},\qquad u(x,y)=xy.
$$
在 $y>0$ 有 $\partial_x\partial_yu=1$，而 $-\operatorname{div}(A\nabla u)=-(x+1/2)$。将已知的切向部分移到 (16.4) 右边，得到 $\partial_y((1+y)u_y)=x$。由于 $u_y=x$，再减掉 $(\partial_y A_{22})u_y=x$，余下的法向二阶导数正好为零。若忽略系数导数，这里便会算出一个根本不存在的曲率。

若底面数据不为零，但存在 $g\in H^2(Q_R^+)$ 具有同样底面迹，可令 $v=u-g$。它有零底面迹，方程右端变成 $f+\operatorname{div}(A\nabla g)\in L^2$。所以估计 $v$ 后能够恢复 $u$；边值有多光滑，在这个做法里由延拓 $g$ 的二阶范数控制。[下一章](17_curved_boundary_h2_and_reentrant_corner.md)把平边结果转移到光滑度足够的曲边，再检查一个内凹角为何不能这样处理。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 取 $u(x)=x_d(1+x_1)$。算出它在底面上的迹、切向 $\delta_h^{(1)}u$ 的迹，以及 $h>0$ 时法向 $\delta_h^{(d)}u$ 的底面迹。解释这说明什么。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 在 $Q_R^+$ 取 $A=\operatorname{diag}(1,\ldots,1,1+x_d)$，$u(x)=\log(1+x_d)$。核对方程右端和底面迹；不用直接对 $\log(1+x_d)$ 求两次导数，以通量公式求 $\partial_d^2u$。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 在二维用常系数 $A=\begin{pmatrix}2&1\\1&3\end{pmatrix}$，$u(x,y)=x^2y+xy^2$。算出右端 $f=-\operatorname{div}(A\nabla u)$；假想只知道 $u_{xx},u_{xy}$ 和 $f$，用法向通量公式找回 $u_{yy}$。

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 若 $-\Delta u=f$ 且平边数据是 $x_1^2$，取一个简单的 $H^2$ 延拓并写出零迹问题。用 $u=x_1^2+x_d^2$ 校验新旧右端的符号。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 在一维区间 $(0,R)$，设 $a\ge\lambda>0$ 且 $a$ 的 Lipschitz 常数为 $K$，$u\in H^1$ 满足 $-(au')'=f\in L^2$。证明 $\|u''\|_2\le\lambda^{-1}(\|f\|_2+K\|u'\|_2)$，并说明为什么这一步不需要端点边值。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
