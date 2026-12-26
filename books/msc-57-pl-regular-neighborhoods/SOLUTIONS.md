# 习题解答

## 第一章

<div data-mb-solution="pln01-edge-in-tetrahedron-answer" data-mb-for="pln01-edge-in-tetrahedron">

**解答 1.1。** 写 $x=(\lambda_0,\lambda_1,\lambda_2,\lambda_3)$。除了 $\lambda_i\ge0$ 与 $\sum_i\lambda_i=1$，还要 $f(x)=\lambda_2+\lambda_3\le1/3$。在 $f=0$ 的层上是边 $[e_0,e_1]$，在 $f=1/3$ 的层上，两组坐标分别有和 $2/3$ 与 $1/3$。两组各自在两端分配这笔权重，因此后一层是四个点

$$
 \tfrac23e_i+\tfrac13e_j\qquad(i=0,1;\ j=2,3)
$$

的凸包。具体地，将每组的归一化坐标记为 $a_i$ 与 $b_j$，即可用系数 $a_i b_j$ 把层上的点写成这四点的凸组合。对 $0<f(x)<1/3$，由 $x=(1-f(x))r(x)+f(x)s(x)$，把外权重从 $f(x)$ 改为 $1/3$ 得到同一条线段在顶层的端点，$x$ 夹在该端点与 $r(x)$ 之间。故整个切片是 $e_0,e_1$ 和上述四点的凸包。两个原顶点仍是极点；对每个混合点，只有它同时满足 $f=1/3$ 和另外两坐标为零，所以它也为极点，没有别的顶点。

给定点的 $f=1/4$，将前两坐标除以 $3/4$，得到 $r(x)=(2/3,1/3,0,0)$。

</div>

<div data-mb-solution="pln01-endpoints-after-subdivision-answer" data-mb-for="pln01-endpoints-after-subdivision">

**解答 1.2。** 原边的两个顶点均在 $L$，标号都是零，故原来的 $f$ 在整条边上为零。第一次重心细分把 $1/2$ 加入顶点集，它不属于 $L$，应标一。新的两个单形 $[0,1/2]$ 和 $[1/2,1]$ 上仿射插值，给出

$$
 f(t)=2\min\{t,1-t\},\qquad
 N_\varepsilon=[0,\varepsilon/2]\cup[1-\varepsilon/2,1].
$$

第一段的所在小单形只有 $0$ 是 $L$ 顶点，回缩值恒为 $0$。第二段只有 $1$ 是 $L$ 顶点，回缩值恒为 $1$。由于 $\varepsilon<1$，两段相互分离，分段给出的回缩连续。

</div>

<div data-mb-solution="pln01-normalization-not-piecewise-linear-answer" data-mb-for="pln01-normalization-not-piecewise-linear">

**解答 1.3。** 沿该段，$f(x(u))=1/2-u\le1/4<1/3$，所以整段确在梯形内。回缩后第一坐标为

$$
 g(u)=\frac{u}{u+1/2},\qquad g''(u)=-\frac{1}{(u+1/2)^3}.
$$

二阶导数处处非零，因此 $g$ 在任何有内部的子区间上都不是仿射函数。若梯形上的回缩是分片线性的，取一个使其仿射的有限三角剖分，并与这条线段逐片相交，就得到线段上的有限仿射分割。至少一片包含非退化子区间，这与 $g''$ 的计算矛盾。

</div>

<div data-mb-solution="pln01-shrink-into-open-neighborhood-answer" data-mb-for="pln01-shrink-into-open-neighborhood">

**解答 1.4。** 若 $O=|K|$，任取 $0<\varepsilon<1$ 即可。否则 $|K|\setminus O$ 是非空闭子集，因 $K$ 有限而紧。第一章的 $f$ 连续且零值集为 $|L|\subseteq O$，所以 $f$ 在该闭子集上取得严格正的最小值 $\delta$。取 $0<\varepsilon<\min\{\delta,1\}$。补集上没有点满足 $f\le\varepsilon$，即 $N_\varepsilon\subset O$。

</div>

<div data-mb-solution="pln01-tripod-nonmanifold-answer" data-mb-for="pln01-tripod-nonmanifold">

**解答 1.5。** 设三条边的另一端分别为 $w_1,w_2,w_3$。在边 $[c,w_i]$ 上写 $x=(1-t)c+tw_i$，则 $f(x)=t$，保留部分是 $0\le t\le\varepsilon$。归一化只有 $c$ 的坐标，所以三段都回缩到 $c$。$c$ 的任何开邻域都在三段上各截出一段正长度的小邻域，去掉 $c$ 后至少有三个连通分支，因为三个原边在别处互不相交。若 $N_\varepsilon$ 是一维带边界流形，$c$ 会有同胚于开区间或半开区间的邻域，其中 $c$ 分别为内点或端点。去掉该点后只会留下两个或一个分支，矛盾。

</div>

## 第二章

<div data-mb-solution="pln02-raw-closed-star-answer" data-mb-for="pln02-raw-closed-star">

**解答 2.1。** $ab$ 全在 $L$，$bc$ 遇到 $b$，$ca$ 遇到 $a$，所以三条闭边都进闭星。闭星就是整个圈，Euler 示性数为 $3-3=0$。$|L|$ 是一条闭区间，Euler 示性数为 $2-1=1$。有限次塌缩保持 Euler 示性数，故这个闭星无法塌缩到 $|L|$。虽然 $L$ 在原剖分中已经满，仍需实际截线或合适的导出细分。

</div>

<div data-mb-solution="pln02-trees-give-balls-answer" data-mb-for="pln02-trees-give-balls">

**解答 2.2。** 若树只有一个顶点，已到终点。否则取一条最长的简单路径。它的任一端点只接路径上的第一条边，因为若有另一相邻顶点，它或者不在路径中而允许延长路径，或者已经在路径上并与这一段路径围成圈。两种情形都不可能。删除该叶端点与它唯一相接的边，沿剩余端点发生一次一维初等塌缩。剩余图连通，因为连接两个剩余顶点的简单路径不会经过原叶顶点，也仍无圈。如此有限次后得到一个顶点。因 $|T|$ 全部在 PL 流形内部，可共同细分使其成为满子复形并取正规邻域。任一正规邻域为 PL $m$ 维球，由 Bryant 推论 3.17 得到。[Bryant，推论 3.17](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/pltop.pdf#page=13)

</div>

<div data-mb-solution="pln02-equator-boundary-count-answer" data-mb-for="pln02-equator-boundary-count">

**解答 2.3。** 赤道的 $r$ 个顶点全部标零，$u,d$ 标一。每张三角形正好有两个赤道顶点，因此上下各有 $r$ 段截线。北侧由 $[u,a_i]$ 上的截点接到 $[u,a_{i+1}]$ 上的截点，绕 $i$ 一周得到一条有 $r$ 段的圈。南侧同样得到一条有 $r$ 段的圈。赤道上处处有 $f=0$，两条截线分别留在北、南两个开锥面内，所以没有公共截点。总数为 $2r$ 段。由命题 2.2，赤道有相同数目的顶点与边，故 $\chi(N_\varepsilon)=r-r=0$。

</div>

<div data-mb-solution="pln02-moebius-core-answer" data-mb-for="pln02-moebius-core">

**解答 2.4。** 矩形两条竖直端边的剖分相容，粘合把上面一条单位竖段送到下面一条，反之亦然。各三角形只在一条单位宽的竖条中，两个端部竖条的非接缝顶点分别在 $x=1$ 与 $x=2$，因此粘合后没有三角形重复顶点，也不会额外重合。沿接缝把一侧坐标写为 $(x-3,-y)$，即可与另一侧的坐标接成 PL 平面图或半平面图，得到带边界的 PL 曲面。

位于 $L$ 的顶点恰在中间一行。没有三角形的三个顶点都在这一行，而有两个顶点在这一行的边就位于 $y=0$，所以 $L$ 满。上半部 $f$ 在每张三角形上等于 $y$，下半部等于 $-y$，因为这些仿射函数与顶点标号一致，且 $|y|$ 在接缝两边取同值。故

$$
 N_\varepsilon=[0,3]\times[-\varepsilon,\varepsilon]\big/\bigl((0,y)\sim(3,-y)\bigr).
$$

中圈在 $M$ 内部，所以这确是正规的 Möbius 带邻域。沿 $y=\varepsilon$ 从 $x=0$ 走到 $x=3$，终点被粘到 $x=0,y=-\varepsilon$。再沿下边走到 $x=3$，才回到初始端点。因此两条水平截线合成一条圆周边界。

</div>

<div data-mb-solution="pln02-square-bipyramid-cycle-answer" data-mb-for="pln02-square-bipyramid-cycle">

**解答 2.5。** $u,d$ 不相连，$a_0,a_2$ 也不相邻。每个锥顶分别与这两个赤道顶点相接，所以 $G$ 有四个顶点和四条边，是四边形圈，没有三角形。由命题 2.2，$\chi(N_\varepsilon)=4-4=0$。

记 $E_i$ 为赤道边 $[a_i,a_{i+1}]$ 的截点，$U_j$ 和 $D_j$ 为 $[u,a_j]$ 与 $[d,a_j]$ 的截点，其中 $j=1,3$。每张三角形恰有一条混合赤道边与一条混合锥边，所以从 $E_0$ 在北面到 $U_1$，接着到 $E_1$，过赤道后从南面到 $D_1$，最后回到 $E_0$。另一条按相同连接规则依次为 $E_2,U_3,E_3,D_3,E_2$。这两条四段圈恰走过全部八条边界线段，也分别给出了它们经过的混合边。

</div>
