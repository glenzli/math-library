# 习题解答

## 第一章　从最近的点切出一个平移单胞

<div data-mb-solution="pvt-rectangular-ties-answer" data-mb-for="pvt-rectangular-ties">

**解答 1.1。** 对 $(x,y)$ 和格点 $(2m,3n)$，距离平方是 $(x-2m)^2+(y-3n)^2$。两项可分别取最小。当且仅当 $-1\le x\le1$ 时，$0$ 是离 $x$ 最近的偶数之一。当且仅当 $-3/2\le y\le3/2$ 时，$0$ 是离 $y$ 最近的三的倍数之一。这给出所求矩形。在 $(1,1)$ 处，横向可选 $0$ 或 $2$ 而纵向只能选 $0$，故最近格点为 $(0,0),(2,0)$。在 $(1,3/2)$ 处纵向可选 $0$ 或 $3$，两组选择的组合给出四个最近格点。

</div>

<div data-mb-solution="pvt-similarity-answer" data-mb-for="pvt-similarity">

**解答 1.2。** 对 $x=sQz$ 和 $w'=sQw$，有 $|x|=s|z|$、$|x-w'|=s|z-w|$。除以正数 $s$ 后，所有距离不等式恰与 $z\in V_\Lambda$ 等价，故 $V_{sQ\Lambda}=sQ V_\Lambda$。平移所有标记点后，$x$ 属于 $b$ 的胞当且仅当 $x-b\in V_{sQ\Lambda}$。得到 $b+sQ V_\Lambda$，面积是 $s^2|\det(u,v)|$，因为正交变换与平移保持面积，统一缩放 $s$ 使面积乘以 $s^2$。

</div>

<div data-mb-solution="pvt-common-face-answer" data-mb-for="pvt-common-face">

**解答 1.3。** 原胞是 $[-1/2,1/2]^2$。分别与三块平移后的闭正方形取交，得到

$$
\{1/2\}\times[-1/2,1/2],\qquad \{(1/2,1/2)\},\qquad \varnothing.
$$

第一条边的相对内点只有横坐标在整数之间的中点上，所以有两个最近格点。在顶点处两个坐标都在相邻整数间的中点上，故有四个最近格点。要让两个坐标同时居中，需要同时满足两条独立的直线方程，因此在这两块正方形的交里只留下那个顶点。

</div>

<div data-mb-solution="pvt-skew-basis-counterexample-answer" data-mb-for="pvt-skew-basis-counterexample">

**解答 1.4。** $x\cdot u=-9/5$，它的绝对值小于 $|u|^2/2=2$。$x\cdot v=23/10$，它的绝对值小于 $|v|^2/2=5/2$。但对 $w=v-u=(-1,2)$，有 $x\cdot w=41/10>5/2=|w|^2/2$。展开平方可得 $|x-w|^2-|x|^2=|w|^2-2x\cdot w=-16/5<0$。因此这个 $w$ 比原点更近。

</div>

<div data-mb-solution="pvt-inradius-answer" data-mb-for="pvt-inradius">

**解答 1.5。** 对所有 $|x|\le\ell/2$ 和非零 $w\in\Lambda$，有 $2x\cdot w\le\ell|w|\le|w|^2$，故该圆盘包含在胞内。取长度为 $\ell$ 的格向量 $w_0$，就有一对相反的约束 $|x\cdot w_0|\le|w_0|^2/2$。它们把整个胞限制在宽度为 $\ell$ 的平行直线条带内。任何半径 $r$ 的圆盘投影到 $w_0$ 的方向都有长度 $2r$，所以即使允许移动圆心也须 $2r\le\ell$。

</div>

## 第二章　为什么格的单胞只有四条或六条边

<div data-mb-solution="pvt-obtuse-superbase-answer" data-mb-for="pvt-obtuse-superbase">

**解答 2.1。** 格向量的纵坐标为 $2n$。若 $n\ne0$，长度至少为 $2$。若 $n=0$ 且向量非零，长度是正整数，最小为 $1$，由 $u=(1,0)$ 达到。用第二条原基向量减去 $2u$，得 $v=(1/2,2)$，保持同一格基。点积 $u\cdot v=1/2$，符合引理 2.1。超基为 $(1,0),(-1/2,2),(-1/2,-2)$，其三个两两点积为 $-1/2,-1/2,-15/4$。由定理 2.3 得六边形。

</div>

<div data-mb-solution="pvt-skew-vertices-answer" data-mb-for="pvt-skew-vertices">

**解答 2.2。** 超基给出 $|x|\le1$、$|x+2y|\le5/2$、$|-x+2y|\le5/2$。因为实数 $p,q$ 满足 $\max(|p+q|,|p-q|)=|p|+|q|$，后两条等价于 $|x|+2|y|\le5/2$。六个顶点是 $(0,\pm5/4)$ 和 $(\pm1,\pm3/4)$，后一组中符号可独立选取。竖直截面长度为 $5/2-|x|$，所以面积是

$$
\int_{-1}^{1}(5/2-|x|)\,dx=2(5/2-1/2)=4.
$$

行列式的绝对值同为 $4$。

</div>

<div data-mb-solution="pvt-edge-neighbor-answer" data-mb-for="pvt-edge-neighbor">

**解答 2.3。** $v/2=(1/2,1)$ 满足 $x+2y=5/2$，另有 $|x|=1/2<1$、$|-x+2y|=3/2<5/2$。故它在该支撑边的相对内部。由定理 1.3，此边正是原胞与 $v$ 的胞的交。对原胞的任一点 $z$，有 $z\cdot v\le |v|^2/2$，所以 $2z\cdot(2v)\le2|v|^2<|2v|^2$。向量 $2v$ 的距离比较处处严格，两胞没有公共点。

</div>

<div data-mb-solution="pvt-shear-degeneration-answer" data-mb-for="pvt-shear-degeneration">

**解答 2.4。** $u$ 是最短向量之一，因为有非零纵坐标的格向量长度至少为 $1$，而其余非零格向量是 $u$ 的非零整数倍。设 $A=(s^2+1)/2$、$D=((s-1)^2+1)/2$。六条约束写成 $|x|\le1/2$、$|sx+y|\le A$、$|(s-1)x+y|\le D$。所求边所在直线为 $y=D+(1-s)x$。把它代入第二组约束得到 $-A-D\le x\le A-D$。因为 $-A-D=s-s^2-3/2<-1/2$ 且 $A-D=s-1/2$，所以直线在胞内的部分恰对应 $-1/2\le x\le s-1/2$。两个端点是

$$
\left(-\frac12,\frac{1-s+s^2}{2}\right),\qquad
\left(s-\frac12,\frac{1+s-s^2}{2}\right).
$$

当 $s\downarrow0$，两者都趋于 $(-1/2,1/2)$。在 $s=0$，约束化为单位正方形的四条边以及一对冗余约束，所求直线只经过这个顶点。

</div>

<div data-mb-solution="pvt-square-hexagon-distance-answer" data-mb-for="pvt-square-hexagon-distance">

**解答 2.5。** 凸多边形内每个点都是顶点的凸组合。三角不等式给出该点的长度不超过顶点长度的最大值，因此只需比较顶点。单位面积正方形的中心到顶点距离是 $1/\sqrt2$。本章正六边形的原面积是 $\sqrt3/2$，原顶点距中心 $1/\sqrt3$。把它按边长比例 $\sqrt{2/\sqrt3}$ 放大以后，最大距离为 $\sqrt{2/(3\sqrt3)}$。其平方小于 $1/2$，因为 $4<3\sqrt3$。故同面积的这两种胞中，正六边形的最大距离较小。

</div>
