# 习题解答

## 第一章

<div data-mb-solution="tmb01-interval-chart-answer" data-mb-for="tmb01-interval-chart">

**解答 1.1。** 坐标差映射是 $(x,y)\mapsto(x,y-x)$，故其像和逆为

$$
 D=\{(x,v):0<x<1,\ -x<v<1-x\},\qquad (x,v)\longmapsto(x,x+v).
$$

确实，$0<x+v<1$ 恰好等价于 $-x<v<1-x$。取 $\rho(x)=\min\{x,1-x\}>0$，则 $|v|<\rho(x)$ 给出 $D$ 中含整条零截面的开集，因为 $\rho$ 连续且满足两个端点的限制。它在 $(0,1)^2$ 内对应邻域 $|y-x|<\rho(x)$。若要在每个 $x$ 处都允许 $|v|<r$ 且 $r>0$，可取 $0<x<\min\{r,1\}$ 和 $v=-x$。这时 $|v|<r$ 但 $x+v=0$，不在开区间内。因此原来的坐标差需要随底点调整位移范围。

</div>

<div data-mb-solution="tmb01-ignore-distant-component-answer" data-mb-for="tmb01-ignore-distant-component">

**解答 1.2。** 投影都是到单点的常值映射。在第一总空间取开邻域 $\mathbb R$，在第二总空间取它的实数分支。两邻域都包含零截面，且作为带零点的空间是同一个 $\mathbb R$，所以实数坐标上的恒等同胚满足定义 1.2 的两项条件。这也给出第二总空间在零处所需的局部模型。整个 $\mathbb R$ 连通，$\mathbb R\sqcup S^1$ 有两个非空的不交开闭分支，故两个总空间不同胚。

</div>

<div data-mb-solution="tmb01-three-charts-answer" data-mb-for="tmb01-three-charts">

**解答 1.3。** 记第二张图中的底坐标和位移为 $(b,w)$。它们满足 $b>0$、$b+w>0$。第三张图在第二张图的坐标上的换图函数是 $g(b)=b^2$，故位移变换为

$$
 (b,w)\longmapsto (b^2,(b+w)^2-b^2)=(b^2,2bw+w^2).
$$

从第一张图的 $(a,v)$ 出发，有 $b=e^a$、$b+w=e^{a+v}$。代入得底坐标 $e^{2a}$、位移 $e^{2(a+v)}-e^{2a}$。这与直接用换图 $a\mapsto e^{2a}$ 所得结果相同，且在中间每一步都满足正坐标的定义域条件。

</div>

<div data-mb-solution="tmb01-cubic-homeomorphism-answer" data-mb-for="tmb01-cubic-homeomorphism">

**解答 1.4。** 在恒等坐标中 $(a,v)$ 对应点对 $(a,a+v)$。应用 $f\times f$ 得 $(a^3,(a+v)^3)$，转回位移坐标是

$$
 (a,v)\longmapsto\bigl(a^3,(a+v)^3-a^3\bigr)
                =\bigl(a^3,3a^2v+3av^2+v^3\bigr).
$$

底点 $a=0$ 仍送到 $0$，该纤维的位移变为 $w=v^3$。逆 $w\mapsto\sqrt[3]{w}$ 在整个实线上连续，所以给出零处的连续逆芽。其在 $w\ne0$ 时到零处的差商是 $\sqrt[3]{w}/w=|w|^{-2/3}$，在 $w\to0$ 时无有限极限。故逆在零处不可微。

</div>

<div data-mb-solution="tmb01-boundary-obstruction-answer" data-mb-for="tmb01-boundary-obstruction">

**解答 1.5。** 假设存在定义 1.1 中的图 $\theta:V\to W\subset U\times\mathbb R$，且 $0\in U\subset M$。因 $\theta$ 保持第一投影，它限制成纤维 $V\cap(\{0\}\times M)$ 到 $W\cap(\{0\}\times\mathbb R)$ 的同胚，并把 $(0,0)$ 送到 $(0,0)$。右侧纤维在第二坐标中包含某个开区间 $(-\varepsilon,\varepsilon)$。取这个区间在左侧纤维的原像，在第二坐标中记为 $P\subset[0,\infty)$。它是含零的连通开邻域，因为它同胚于该区间，而 $V$ 在总空间中开。

实线中的连通子集是区间，故 $P$ 是以 $0$ 为最小点的区间，并因相对开而含一些正点。删去 $0$ 后，$P\setminus\{0\}$ 仍是非空区间，因而连通。$(-\varepsilon,\varepsilon)\setminus\{0\}$ 则由负半区间与正半区间分离。原同胚应该限制成两个穿孔空间的同胚，连通性矛盾排除了这种微丛图。

</div>

## 第二章

<div data-mb-solution="tmb02-euclidean-half-plane-answer" data-mb-for="tmb02-euclidean-half-plane">

**解答 2.1。** 记底点为 $p=(x,y)$、向量为 $v=(v_1,v_2)$。直线测地线是 $p+tv$。在 $0\le t\le1$ 上，它留在上半平面恰当 $y+v_2>0$，因为高度是端点高度的凸组合。因此指数映射的定义域为

$$
 \{(p,v):y>0,\ y+v_2>0\},\qquad \exp_p(v)=p+v.
$$

比较 $F(p,v)=(p,p+v)$ 在这个域上有逆 $(p,q)\mapsto(p,q-p)$，对任意 $q\in M$ 都符合定义域条件。若有统一正半径 $r$，取底点高度 $0<y<r$，向量 $v=(0,-y)$ 满足 $\lVert v\rVert=y<r$，终点却在边界，不在 $M$。所以半径需要依赖底点。这与比较在其整个实际定义域上可逆是可以同时成立的。

</div>

<div data-mb-solution="tmb02-inversion-first-order-answer" data-mb-for="tmb02-inversion-first-order">

**解答 2.2。** 当 $a>0$ 且 $a+v>0$ 时，两种公式为

$$
 h(a+v)-h(a)=-\frac{v}{a(a+v)},\qquad Dh(a)v=-\frac{v}{a^2}.
$$

两者相减得到 $v^2/(a^2(a+v))$。若 $|v|<a/2$，则 $a+v>a/2$，所以其绝对值不超过 $2|v|^2/a^3$。余项除以 $|v|$ 随 $v\to0$ 趋零，但每个满足条件的非零 $v$ 都使余项为正。因此两个公式在任意固定的 $a>0$ 处都不能在一个零邻域上相同，也就不定义同一个芽。

</div>

<div data-mb-solution="tmb02-torus-product-answer" data-mb-for="tmb02-torus-product">

**解答 2.3。** 写 $z=(z_1,z_2)\in S^1\times S^1$。先取两个角度 $t_1,t_2\in(-\pi,\pi)$，映射

$$
 \bigl(z,(t_1,t_2)\bigr)\longmapsto
 \bigl(z,(z_1e^{\mathrm{i}t_1},z_2e^{\mathrm{i}t_2})\bigr).
$$

它的像是对角线的开邻域 $\{(z,w):w_1\ne -z_1,\ w_2\ne -z_2\}$。逆映射保留 $z$，并逐坐标取 $t_j=\operatorname{Arg}_{(-\pi,\pi)}(\bar z_j w_j)$。两个角度函数都连续，因为每个 $\bar z_j w_j$ 都避开 $-1$，且目标邻域各点有唯一的两角度。若以 $\mathbb R^2$ 为标准纤维，先逐坐标用 $r_j\mapsto2\arctan r_j$ 到 $(-\pi,\pi)$，逆为 $t_j\mapsto\tan(t_j/2)$。这两个逐坐标同胚固定零，整个映射保投影并把零截面送到对角线，因此给出平凡化代表。

</div>

<div data-mb-solution="tmb02-arbitrary-neighborhood-union-answer" data-mb-for="tmb02-arbitrary-neighborhood-union">

**解答 2.4。** 如果两个圆切丛坐标同像，它们的底点由第一坐标确定相同，且角位移之差是 $2\pi$ 的整数倍。在任一所给开区间中，两个不同角位移的差的绝对值严格小于 $2\pi$，故只能是零。因此每个条带分别单射。并集则含有 $-\pi$ 和 $\pi$，对同一 $z$ 两者都给 $(z,-z)$，所以并集不单射。

定理 2.1 在同一底点处使用的都是以零为中心的开球，半径排序就使两个候选同时落入其中较大的球。这里的两个区间都含零，却互不包含，$-\pi$ 和 $\pi$ 分在两边，没有一个原条带同时容纳它们。

</div>

<div data-mb-solution="tmb02-chosen-comparison-and-diffeomorphisms-answer" data-mb-for="tmb02-chosen-comparison-and-diffeomorphisms">

**解答 2.5。** 对仿射变换，$Tf(x,v)=(Ax+b,Av)$，故先作用于切向量再作比较所得为 $(Ax+b,Ax+b+Av)$。先作比较再作用于点对所得为 $(Ax+b,A(x+v)+b)$，两式相等。

对 $f(x)=e^x$，切映射是 $Tf(x,v)=(e^x,e^xv)$。记两空间的比较为 $F_{\mathbb R}$ 与 $F_{(0,\infty)}$，在共同定义域 $v>-1$ 上有

$$
 \begin{aligned}
 (f\times f)\circ F_{\mathbb R}(x,v)&=(e^x,e^xe^v),\\
 F_{(0,\infty)}\circ Tf(x,v)&=(e^x,e^x(1+v)).
 \end{aligned}
$$

共同定义域的条件来自 $e^x(1+v)>0$。在 $v=0$ 时两式相同，且第二坐标沿 $v$ 的导数均为 $e^x$。若 $v\ne0$，函数 $e^v-1-v$ 严格为正，所以两式的第二坐标不同。任意开零截面邻域都包含某个底点的非零小向量，两种复合因而给出不同的比较芽。

</div>
