# 习题解答

## 第一章　解析函数的图何时给出多项式关系

<div data-mb-solution="nfm-rational-graph-answer" data-mb-for="nfm-rational-graph">

**解答 1.1。** 图恰由 $x^2-1\ne0$、$(x^2-1)y=x^2+1$ 给出。前一条件是两个严格符号条件的并，后一条件是多项式等式，所以图半代数。因为分母在 $U$ 上不为零，商在 $U$ 上实解析。分子 $x^2+1$ 处处正，故在 $U$ 上可以取倒数，而

$$
\widetilde f(x)=\frac{x^2-1}{x^2+1}
$$

在所有实数上定义。它的图由 $(x^2+1)y=x^2-1$ 唯一刻画，它也处处实解析，因此是所求 Nash 延拓，在 $x=\pm1$ 处都取零。

</div>

<div data-mb-solution="nfm-positive-square-root-composition-answer" data-mb-for="nfm-positive-square-root-composition">

**解答 1.2。** 图 $\Gamma_f$ 由 $t=1+x^2$ 给出，图 $\Gamma_g$ 由 $t>0$、$y>0$、$ty^2=1$ 给出。把这些条件放在一起，代入 $t=1+x^2$ 后可直接忘去 $t$，得到

$$
(1+x^2)y^2=1,\qquad y>0 .
$$

反过来，满足这两个条件的 $(x,y)$，取 $t=1+x^2$ 就恢复原来的三组条件。只保留等式时，因为 $1+x^2>0$，每个 $x$ 都还有负根 $y=-1/\sqrt{1+x^2}$，所以要用 $y>0$ 选定正根。

</div>

<div data-mb-solution="nfm-nonanalytic-graph-answer" data-mb-for="nfm-nonanalytic-graph">

**解答 1.3。** 图由 $y\geq0$、$y\geq x$、$y(y-x)=0$ 给出。最后一个条件迫使 $y=0$ 或 $y=x$，两个不等式恰好留下其中较大的一个。故图半代数，并满足非零多项式关系 $Y(Y-X)=0$。在 $0$ 处左导数为 $0$，右导数为 $1$，所以函数不实解析，也不是整条实直线上的 Nash 函数。在负开半轴上它是常数零，在正开半轴上是恒等函数，两者都是各自域上的多项式限制，因此分别为 Nash 函数。

</div>

<div data-mb-solution="nfm-log-transpose-answer" data-mb-for="nfm-log-transpose">

**解答 1.4。** $I=\log(J)$ 是一个非空开区间，因为对数是从正实轴到实直线的严格递增同胚。交换图 $\Gamma_{\log|_J}$ 中的两个坐标，得到

$$
\{(u,x):u=\log x,\ x\in J\}=\{(u,e^u):u\in I\}.
$$

坐标交换只需在多项式的符号条件中交换两个变量，故保持半代数性。若 $\log|_J$ 是 Nash 函数，右边就是半代数集，与定理 1.4 矛盾。

</div>

<div data-mb-solution="nfm-nonzero-subinterval-answer" data-mb-for="nfm-nonzero-subinterval">

**解答 1.5。** 每个非空开区间 $I$ 都含非零点 $a$。取 $a$ 周围包含于 $I$ 的小开区间 $J$，半径小于 $|a|$，则 $0\notin J$。若 $xe^x$ 在 $I$ 上 Nash，限制到 $J$ 后仍实解析，且图是原图和 $J\times\mathbb R$ 的交，故仍半代数。$1/x$ 在 $J$ 上是 Nash 函数。若将这两个 Nash 函数相乘，命题 1.2 会给出 $e^x$ 在 $J$ 上 Nash，与定理 1.4 矛盾。

</div>

## 第二章　从正则方程得到 Nash 坐标图

<div data-mb-solution="nfm-ellipse-switch-answer" data-mb-for="nfm-ellipse-switch">

**解答 2.1。** 设 $F=x^2+4y^2-4$。$\partial_xF=2x$、$\partial_yF=8y$，在 $(2,0)$ 处分别为 $4,0$，故应当解 $x$。在 $|y|<1/2$ 中，正根 $h(y)=2\sqrt{1-y^2}$ 落在 $(1,3)$ 内，另一支为负，故该开盒内正根唯一。其图由同一多项式方程与开盒条件给出，因此是 Nash 隐图。求导得 $h'(y)=-2y/\sqrt{1-y^2}$，所以 $h'(0)=0$。若令 $x<2$ 从左逼近 $2$，则该 $x$ 同时对应

$$
y=\sqrt{1-x^2/4},\qquad y=-\sqrt{1-x^2/4}.
$$

两点都趋近 $(2,0)$，而同一横坐标有两个纵坐标，故整个局部椭圆不能写成单个 $y=f(x)$ 的图。

</div>

<div data-mb-solution="nfm-two-dependent-coordinates-answer" data-mb-for="nfm-two-dependent-coordinates">

**解答 2.2。** 两方程对 $(u,v)$ 的矩阵为

$$
\begin{pmatrix}1&1\\1&-1-2v\end{pmatrix},
$$

在原点的行列式为 $-2$。消去 $u$ 得 $(v+1)^2=1+x$。当 $|x|<1/4$，负号根 $v=-1-\sqrt{1+x}<-1$，在开盒外。正号根为

$$
v(x)=-1+\sqrt{1+x},\qquad u(x)=x-v(x).
$$

它满足 $|v(x)|=|x|/(1+\sqrt{1+x})<1/4$，从而 $|u(x)|<1/2$。回代验证两个方程同时成立，故它是开盒中的唯一解，按定理 2.1 给出 Nash 图。直接求导得到 $v'(0)=1/2$ 和 $u'(0)=1-v'(0)=1/2$。

</div>

<div data-mb-solution="nfm-stereographic-coordinates-answer" data-mb-for="nfm-stereographic-coordinates">

**解答 2.3。** $\varphi_N(2)=(4/5,3/5)$，所以在南极图中 $s=(4/5)/(1+3/5)=1/2$。反代 $\varphi_S(1/2)$ 的两分量分别为 $(1)/(1+1/4)=4/5$ 和 $(1-1/4)/(1+1/4)=3/5$，给出同一个圆上的点。北极图的 $t=0$ 给出南极 $S$，南极图的 $s=0$ 给出北极 $N$。

</div>

<div data-mb-solution="nfm-unique-but-nonanalytic-cube-answer" data-mb-for="nfm-unique-but-nonanalytic-cube">

**解答 2.4。** $y\mapsto y^3$ 严格递增并取遍实数，所以解为唯一的实立方根 $y=x^{1/3}$。取 $x>0$ 朝零逼近时，差商 $x^{1/3}/x=x^{-2/3}$ 发散，故它在零处不可微，因而不是 Nash 函数。在 $x\ne0$ 时，解有 $y\ne0$，方程 $y^3-x=0$ 对 $y$ 的偏导 $3y^2$ 非零，所以每一点的解局部实解析。再用 $y^3=x$ 和 $x\ne0$ 写出整个限制的半代数图，知它在这两个开半轴的并上为 Nash 函数。改用 $y$ 作参数，则 $t\mapsto(t^3,t)$ 是 $\mathbb R$ 到此曲线的全局多项式参数，逆是第二坐标的投影，给出全局 Nash 坐标。

</div>

<div data-mb-solution="nfm-product-atlas-transition-answer" data-mb-for="nfm-product-atlas-transition">

**解答 2.5。** 两个因子都要同时落在各自的北极图和南极图中，所以源、目标的重叠坐标域均为 $(\mathbb R\setminus\{0\})^2$。由命题 2.2，从北极图到南极图或从南极图到北极图都取倒数，故换图为 $(t,u)\mapsto(1/t,1/u)$，逆式同形。在 $(2,-1/2)$ 的像为 $(1/2,-2)$。Jacobian 矩阵是 $\operatorname{diag}(-1/t^2,-1/u^2)$，该点取 $\operatorname{diag}(-1/4,-4)$，行列式为 $1$。

</div>
