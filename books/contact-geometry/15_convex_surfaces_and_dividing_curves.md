# 第十五章　在接触流盒里，哪条曲线把曲面分成两侧

把一张曲面放进三维接触流形，每一点的接触平面可以斜着切过曲面，也可以恰好与它相切。直接追踪这些切线，稍微移动曲面就可能看见不同的图案。若有一个处处横穿曲面、同时保持接触平面的流，就能沿流把问题摊开：只记流向是否落在接触平面里，就得到几条光滑分割曲线。曲线上没有特征叶的奇点，特征线还会整齐地从一侧穿向另一侧。

## 15.1　这里的「凸」指有一股保持接触平面的横穿流

**定义 15.1。** 设 $\Sigma$ 是三维共定向接触流形 $(M,\ker\alpha)$ 中的一张紧嵌入曲面。若在它的邻域有向量场 $Y$，处处横截 $\Sigma$，且其局部流保持 $\ker\alpha$，则称 $\Sigma$ 是**接触凸曲面**。这里的凸性与欧氏曲率无关。$Y$ 不一定是 Reeb 场，也无需保持给定的 $\alpha$ 本身。

**命题 15.2（横穿流的坐标）。** 用 $r$ 记沿 $Y$ 流动的时间，在 $\Sigma$ 的一个流盒里，乘以适当的正函数后可把接触形式写成
$$
\alpha=u\,dr+\beta, \tag{15.1}
$$
其中 $u$ 是 $\Sigma$ 上的函数，$\beta$ 是 $\Sigma$ 上的一形式，两者都沿 $r$ 不变。

**证明。** 沿 $Y$ 流动给出 $\Sigma\times(-a,a)$ 的坐标，$Y=\partial_r$。局部可逆来自横截性；紧性使 $a$ 可统一缩小到流盒嵌入。具体说，若任意小的 $a$ 都出现在两个不同初值处的碰撞，取收敛子列，极限必须是同一个 $(x,0)$，与该点附近的局部可逆矛盾。带边界的情形在曲面边缘先作局部延伸，再把流盒限制回来。

接触平面不变等价于 $\mathcal L_Y\alpha=g\alpha$，其中 $g$ 光滑：导数只能沿着同一条由非零 $\alpha$ 张成的余法线。取
$$
h(x,r)=\exp\left(-\int_0^r g(x,\rho)\,d\rho\right)>0,
$$
则 $\mathcal L_{\partial_r}(h\alpha)=(\partial_r h+hg)\alpha=0$。把不变形式拆成 $dr$ 系数与沿曲面的分量，即得（15.1）。$\square$

取 $\Sigma$ 的取向，使得若 $\sigma$ 为正的曲面面积形式，$dr\wedge\sigma$ 为正的接触三维取向。以下的 $d$ 作用在 $\Sigma$ 上的系数时，是曲面上的外微分。直接展开（15.1）可得
$$
\alpha\wedge d\alpha=dr\wedge\mathcal A,\qquad
\mathcal A=u\,d\beta+\beta\wedge du. \tag{15.2}
$$
因此，任意给定 $u,\beta$，只要右边的 $\mathcal A$ 是正面积形式，就在整个乘积上定义了一个接触形式，且其水平曲面均由接触场 $\partial_r$ 横穿。

## 15.2　为什么分割曲线不是一条特征叶

**定义 15.3。** 对选定的横穿场 $Y$，曲面上的分割集是
$$
\Gamma=\{x\in\Sigma:Y(x)\in\ker\alpha_x\}=\{u=0\}.
$$
$u>0$ 与 $u<0$ 分别叫正区与负区。曲面上的特征线在 $\beta\ne0$ 处为 $\ker\beta$；若 $\beta=0$，则 $T_x\Sigma=\ker\alpha_x$，该点为特征线场的奇点。

**命题 15.4（分割处的横穿）。** 在 $\Gamma$ 上，$du\ne0$ 且 $\beta\ne0$。特征线横截 $\Gamma$。若用
$$
\iota_X\sigma=\beta
$$
把特征线定向为向量场 $X$，则 $X$ 在 $\Gamma$ 处由正区穿向负区。这里 $X$ 并不是横穿整个曲面的外部向量场 $Y$。

**证明。** 沿 $\Gamma$，式（15.2）变成 $\mathcal A=\beta\wedge du$，其非零性说明两个一形式独立；所以 $u$ 在零点正则，且 $\ker\beta$ 与 $\ker du=T\Gamma$ 不同。将 $\beta=\iota_X\sigma$ 代入，有
$$
d\beta=(\operatorname{div}_\sigma X)\sigma,\qquad
\beta\wedge du=-du(X)\sigma .
$$
第一式是 $\mathcal L_X\sigma=d\iota_X\sigma$，第二式可在正坐标中展开，也可对恒等式 $\sigma\wedge du=0$ 作缩并。于是
$$
u\,\operatorname{div}_\sigma X-X(u)>0, \tag{15.3}
$$
特别在 $\Gamma$ 上有 $X(u)<0$。若 $\Sigma$ 无边界，$\Gamma$ 是紧无边界的一维流形，因而是有限条互不相交的圆。$\square$

另一个读法是：在 $\{u\ne0\}$ 上，
$$
d(\beta/u)=\frac{\mathcal A}{u^2}>0. \tag{15.4}
$$
两区内部都有一个恰当的正面积形式，但其原始一形式通常不能跨过分割曲线。特别地，非空闭凸曲面的每个连通分量都必须有分割曲线：若某一分量上 $u$ 处处非零，由 Stokes 定理，式（15.4）在该闭分量上的积分应为零，和严格正性冲突。由于零点正则，有分割曲线就必有两种符号。

## 15.3　一条赤道与任意偶数条平行圈

**例 15.5（标准接触空间里的圆球）。** 在 $\mathbb R^3$ 取
$$
\alpha=dz+\tfrac12(x\,dy-y\,dx),\qquad
Y=x\partial_x+y\partial_y+2z\partial_z.
$$
沿 $Y$ 的流会把 $(x,y,z)$ 变为 $(e^r x,e^r y,e^{2r}z)$，故 $\alpha$ 的拉回乘以 $e^{2r}$，接触平面不变。对任意以原点为中心的圆球，$Y(x^2+y^2+z^2)=2(x^2+y^2+2z^2)>0$，所以 $Y$ 横截。因为 $\alpha(Y)=2z$，分割集是赤道，正、负区分别为两个半球。判断它们的关键是 $\alpha(Y)$，而不是另算整张球面的特征叶。

**例 15.6（二维环面上的平行分割曲线）。** 令 $x,y$ 都以 $2\pi$ 为周期，$k$ 为任意正整数。在 $T^2\times\mathbb R$ 上取
$$
u=\cos(kx),\qquad \beta=\sin(kx)\,dy,\qquad \sigma=dx\wedge dy.
$$
代入式（15.2），两项分别给 $k\cos^2(kx)\sigma$ 与 $k\sin^2(kx)\sigma$，所以 $\mathcal A=k\sigma$。分割集有 $2k$ 条 $x$ 固定的圆，符号交替。特征向量场为 $X=\sin(kx)\partial_x$；它的奇点都在 $\sin(kx)=0$ 处，而不在分割线上，沿分割线还有 $X(u)=-k$。

分割线并不记录每一条特征叶。下一章在同一个 $u$ 下改变 $\beta$，一方面用移动曲面实现这种变化，另一方面说明分割线所圈出的两区仍能决定哪一项全局不变量。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**15.1** 把给定接触形式换成 $f\alpha$，其中 $f>0$ 可以沿横穿流变化。固定 $Y$，说明接触条件和分割集不变，特征线的方向也不变。用命题 15.2 的归一化解释：归一后的两份不变形式相差什么函数？

</div>

<div data-mb-exercise="ch15-ex02">

**15.2** 例 15.6 中改取 $\beta=\sin(kx)\,dy+a(x)\,dx$，其中 $a$ 光滑周期。求 $\mathcal A$ 与 $X$，给出特征线场没有任何奇点的充要条件，并检查在分割集上的方向是否变了。

</div>

<div data-mb-exercise="ch15-ex03">

**15.3** 在 $\alpha=dz-y\,dx$ 的标准空间，取平面 $z=0$ 中的单位闭圆盘与横穿场 $Y=\partial_z$。求 $u,\beta,\Gamma$，并计算 $\int_{\partial\Sigma}\beta/u$。说明这为什么不与闭凸曲面的非空分割集结论冲突。

</div>

<div data-mb-exercise="ch15-ex04">

**15.4** 在 $\alpha=dz-y\,dx$ 的空间中，仍用例 15.5 的 $Y$ 和半径任意的圆球。求分割方程，证明每条经线半圆（固定经度、从南极到北极）恰与分割集相交一次，因此它仍是一条光滑圆。不要用只适用于很小半径的导数估计。

</div>

<div data-mb-exercise="ch15-ex05">

**15.5** 在（15.1）的流盒中取图像 $r=f(x)$。证明在原曲面的参数下，其限制一形式是 $\beta+u\,df$，相同的 $\mathcal A$ 仍适用，且分割集不变。若 $\Gamma$ 上 $du\ne0$，说明此图像上的特征奇点依然不可能落在 $\Gamma$。

</div>
