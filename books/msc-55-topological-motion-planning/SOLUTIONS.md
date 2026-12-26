# 习题解答

## 第一章

<div data-mb-solution="tm01-pointwise-versus-uniform-solution" data-mb-for="tm01-pointwise-versus-uniform">

**1.1　端点相同，路径仍可能相差很远。** 每个 $\gamma_n$ 连续，且 $\gamma_n(0)=0$、$\gamma_n(1)=0$，后者使用 $n\ge2$。对固定 $t>0$，充分大的 $n$ 满足 $nt\ge2$，于是 $\gamma_n(t)=0$。在 $t=0$ 处每项已经为零，所以逐点极限是零路径。但是 $\gamma_n(1/n)=1$，故 $d_\infty(\gamma_n,0)=1$。由命题 1.1，序列在紧开拓扑中也不趋于零路径。

</div>

<div data-mb-solution="tm01-convex-interpolation-solution" data-mb-for="tm01-convex-interpolation">

**1.2　凸集中的直线规则。** 令 $s(x,y)(t)=(1-t)x+ty$。凸性使整段都属于 $X$，端点显然是 $x,y$。对任意两个端点对，

$$
\begin{aligned}
|s(x,y)(t)-s(x',y')(t)|
&\le(1-t)|x-x'|+t|y-y'|\\
&\le\max\{|x-x'|,|y-y'|\}.
\end{aligned}
$$

取所有时刻的最大值即得一致距离的估计，所以这是全局连续规则。

</div>

<div data-mb-solution="tm01-homotopy-of-endpoint-maps-solution" data-mb-for="tm01-homotopy-of-endpoint-maps">

**1.3　参数化的两端。** 若有这样的 $s$，令 $H(y,t)=s(y)(t)$。联合评价连续，而且 $H(y,0)=g(y)$、$H(y,1)=h(y)$，所以 $H$ 是所需同伦。反过来，若 $H:Y\times I\to X$ 是从 $g$ 到 $h$ 的同伦，令 $s(y)$ 为路径 $t\mapsto H(y,t)$，命题 1.1 保证它连续，端点评价恰为 $(g,h)$。对于 $g=h=\operatorname{id}_X$，取 $H(x,t)=x$，即给每个 $x$ 分配在该点的常路径。这只需要在对角线上选路径。

</div>

<div data-mb-solution="tm01-circle-overlap-solution" data-mb-for="tm01-circle-overlap">

**1.4　两套规则在重叠处怎样不同。** 记 $w=\overline x y$。在重叠处 $w$ 不等于 $1,-1$。若 $\operatorname{Im}w>0$，两支辐角都落在 $(0,\pi)$，所以差为零，两条路径相同。若 $\operatorname{Im}w<0$，第一支辐角在 $(-\pi,0)$，第二支在 $(\pi,2\pi)$，故差为 $2\pi$。

此时若有一份固定端点的同伦 $F:I\times I\to S^1$ 连接两条路径，可以沿第一个坐标作一个对整段同伦都适用的细分。相邻点的比值都避开 $-1$，用 $A_0$ 逐段求角度增量。各段增量的和依赖同伦参数连续，其指数恒为 $y/x=w$，所以它取值于一个离散集合 $A_0(w)+2\pi\mathbb Z$。细分可取得足够细，使两端的显式路径在每段的角度变化都落在 $(-\pi,\pi)$ 内，故在同伦的两端得到的总增量分别为 $A_0(w)$ 与 $A_1(w)$。二者差 $2\pi$，与总增量恒定矛盾。

</div>

<div data-mb-solution="tm01-reparameterization-solution" data-mb-for="tm01-reparameterization">

**1.5　同时改变走法和时钟。** 由一致收敛，$\rho$ 连续且仍固定两个端点。逐时刻有

$$
d\bigl(\gamma_n(\rho_n(t)),\gamma(\rho(t))\bigr)
\le d_\infty(\gamma_n,\gamma)+d\bigl(\gamma(\rho_n(t)),\gamma(\rho(t))\bigr).
$$

第一项与 $t$ 无关且趋于零。对第二项，用 $\gamma$ 在紧区间 $I$ 上的一致连续性，再用 $\rho_n\to\rho$ 的一致收敛，得到它对所有 $t$ 一起趋于零。因此复合路径一致收敛。每个 $\gamma_n\circ\rho_n$ 的端点分别为 $\gamma_n(0)$、$\gamma_n(1)$。

</div>

## 第二章

<div data-mb-solution="tmp02-finite-discrete-group-solution" data-mb-for="tmp02-finite-discrete-group">

**2.1　有限离散群的限制。** 连续路径的像连通，而离散空间的连通子集至多含一个点，故 $G$ 中所有路径都恒定。若 $G$ 有两个不同点，相应的不相等端点对无法得到任何路径，因此 $\mathrm{TC}(G)=\infty$。对于任一在 $G$ 中可缩的非空开集 $V$，其每个点都要通过同伦中的一条路径走向同一个目标点。路径必须恒定，所以 $V$ 只能是一个单点。所有单点都是可缩开集，故 $\mathrm{cat}(G)=|G|$。若 $G$ 只有一个元素，两个计数都是 $1$。若元素多于一个，道路连通性失效，定理 2.2 的假设不满足。

</div>

<div data-mb-solution="tmp02-retract-monotonicity-solution" data-mb-for="tmp02-retract-monotonicity">

**2.2　收回到小空间以后。** 若 $Y\times Y$ 有有限开覆盖 $U_j$ 和相应规则 $s_j$，取 $V_j=(i\times i)^{-1}(U_j)$。这些集开且覆盖 $X\times X$。对 $(x,x')\in V_j$，定义

$$
\widetilde s_j(x,x')(t)=r\bigl(s_j(i(x),i(x'))(t)\bigr).
$$

这在 $(x,x',t)$ 上联合连续，故由命题 1.1 定义连续路径赋值。它的起点是 $r(i(x))=x$，终点是 $r(i(x'))=x'$，因此每个 $V_j$ 都有相应规则。取最少覆盖个数得到 $\mathrm{TC}(X)\le\mathrm{TC}(Y)$。若 $\mathrm{TC}(Y)=\infty$，所述不等式直接成立。

</div>

<div data-mb-solution="tmp02-product-of-circle-rules-solution" data-mb-for="tmp02-product-of-circle-rules">

**2.3　两个关节各自选规则。** 将端点写成 $x=(x_1,x_2)$ 和 $y=(y_1,y_2)$。对 $a,b\in\{0,1\}$，取开集

$$
W_{ab}=\{(x,y):(x_1,y_1)\in U_a,\ (x_2,y_2)\in U_b\}.
$$

因每个圆的两个 $U_j$ 都覆盖全部端点对，这四个 $W_{ab}$ 覆盖环面的全部端点对。在 $W_{ab}$ 上选择路径 $(s_a(x_1,y_1)(t),s_b(x_2,y_2)(t))$，每个坐标关于参数和时间联合连续，所以乘积路径满足连续规则的要求。这个覆盖只给上界 $\mathrm{TC}(T^2)\le4$。事实上，在一个坐标可取相等端点使它只属于 $U_0$，或取对向端点使它只属于 $U_1$，因此从这个特定的乘积覆盖里删掉任何一集都会漏掉端点对。正文构造的三集覆盖用的是相对位置空间的三色开星。

</div>

<div data-mb-solution="tmp02-iterated-cup-obstruction-solution" data-mb-for="tmp02-iterated-cup-obstruction">

**2.4　把杯积推广到三个开集。** 设 $V_1,\ldots,V_k$ 是给定开覆盖，$\alpha_j\in H^{p_j}(X)$，$p_j>0$。因 $V_j$ 在 $X$ 中可缩，$\alpha_j$ 在其中的限制为零，所以可选相对提升 $\widetilde\alpha_j\in H^{p_j}(X,V_j)$。递归地作相对杯积。前 $j$ 个相对类的积属于 $H^{p_1+\cdots+p_j}(X,V_1\cup\cdots\cup V_j)$。每步都适用相对杯积，因为此前所有开集的并仍是开集。到 $j=k$ 时相对上同调是 $H^{p_1+\cdots+p_k}(X,X)=0$。自然性逐步说明其绝对像是 $\alpha_1\smile\cdots\smile\alpha_k$，故该绝对乘积为零。

在 $T^3$ 上，三个圆坐标的投影类的三重乘积非零。因此不可能用三个范畴开集覆盖它。如果更少开集可行，重复其中的开集可得到三个，仍然矛盾。于是 $\mathrm{cat}(T^3)\ge4$。环面是紧度量道路连通拓扑群，由定理 2.2 得 $\mathrm{TC}(T^3)\ge4$。

</div>

<div data-mb-solution="tmp02-right-translation-order-solution" data-mb-for="tmp02-right-translation-order">

**2.5　换成右边的相对位置。** 若路径 $a(t)$ 从 $e$ 走到 $yx^{-1}$，则右侧乘 $x$ 的路径 $a(t)x$ 从 $ex=x$ 走到 $(yx^{-1})x=y$。若将局部路径规则依照这一公式逐点改写，乘法连续和命题 1.1 保证仍是连续规则。如果改为左乘，路径 $x a(t)$ 的终点为 $xyx^{-1}$，当 $xy\ne yx$ 时就不等于 $y$。

对题中的两个矩阵，$x,y$ 都是行列式为 $1$ 的酉矩阵，且 $xy=\begin{pmatrix}0&i\\i&0\end{pmatrix}=-yx$，故错误次序得到的终点是 $-y$。这里 $\operatorname{SU}(2)$ 确实可用于该定理。以第一列 $(a,b)$ 给矩阵编号，第二列只能为 $(-\overline b,\overline a)$，因为它须与第一列正交、范数为一并使行列式为 $1$。所以它与 $\{(a,b)\in\mathbb C^2:|a|^2+|b|^2=1\}$ 同胚，故为紧度量道路连通拓扑群。

</div>
