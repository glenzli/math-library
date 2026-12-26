# 习题解答

## 第一章　怎样把短大圆弧变成平面线段

<div data-mb-solution="scp-midpoint-projection-answer" data-mb-for="scp-midpoint-projection">

**解答 1.1。** 两点都除以第三坐标 $1/\sqrt2$，分别得到 $(1,0,1)$、$(0,1,1)$。线段中点 $(1/2,1/2,1)$ 的单位方向是 $(1,1,2)/\sqrt6$。它沿 $x+y$ 方向，故与 $x,y$ 都有相同点积，因为 $(x+y)\cdot x=(x+y)\cdot y=1+x\cdot y$。又由引理 1.1，它属于从 $x$ 到 $y$ 的短弧，所以平分这条弧的角度。

</div>

<div data-mb-solution="scp-octant-slices-answer" data-mb-for="scp-octant-slices">

**解答 1.2。** 切平面是 $z_1+z_2+z_3=\sqrt3$，三角形还要求三坐标均非负。令 $x=(1,2,3)/\sqrt{14}$，则 $n\cdot x=6/\sqrt{42}$，所以 $g_n(x)=\tfrac{\sqrt3}{6}(1,2,3)$。把这个点在三个平面顶点 $\sqrt3 e_i$ 下写成凸组合，系数为 $(1/6,1/3,1/2)$，非负且和为一。

</div>

<div data-mb-solution="scp-cap-projection-answer" data-mb-for="scp-cap-projection">

**解答 1.3。** 对 $z\in P_n$，可唯一写 $z=n+w$，其中 $w\perp n$。逆投影 $x=z/|z|$ 满足 $n\cdot x=1/\sqrt{1+|w|^2}$。因 $\cos\rho>0$，不等式 $n\cdot x\ge\cos\rho$ 等价于 $|w|^2\le 1/\cos^2\rho-1=\tan^2\rho$。所以像是所述闭圆盘，并由定理 1.3 得到球面凸性。

</div>

<div data-mb-solution="scp-large-cap-answer" data-mb-for="scp-large-cap">

**解答 1.4。** 取 $x=(\sin\rho,0,\cos\rho)$、$y=(-\sin\rho,0,\cos\rho)$。它们都在球冠边界且不互为反点，因为 $\cos\rho<0$。在二者张成的平面内，$x+y$ 的单位方向是 $-e_3$，正处在短弧上。它的第三坐标是 $-1<\cos\rho$，故离开球冠。若 $\rho=\pi/2$，取边界上的 $e_1$ 与 $-e_1$，每个通过这两点的大圆都有两个长度为 $\pi$ 的半弧，经过北极和南极的两段已是不同的选择。

</div>

<div data-mb-solution="scp-three-generators-answer" data-mb-for="scp-three-generators">

**解答 1.5。** 中心投影使球面凸包与平面凸包相对应。平面凸包中的任一点 $z$ 可以写成某些像点 $p_i$ 的凸组合 $z=\sum_i\lambda_i p_i$，删去零系数后各 $\lambda_i>0$。若有四个或更多点，则在平面中存在不全为零的系数 $c_i$，使 $\sum_i c_i=0$ 且 $\sum_i c_i p_i=0$。这来自三个线性方程对至少四个未知量。至少一个 $c_i>0$。取

$$
\tau=\min_{c_i>0}\frac{\lambda_i}{c_i}.
$$

把系数改为 $\lambda_i-\tau c_i$，仍非负、和为一、给出同一点，且至少多出一个零系数。反复应用可把点数减到至多三。逆投影后即为所求的球面凸包。

</div>

## 第二章　球面三角形的边界怎样变成对偶顶点

<div data-mb-solution="scp-polar-hemisphere-answer" data-mb-for="scp-polar-hemisphere">

**解答 2.1。** 由定义，$\{n\}^\circ=\{y:y\cdot n\le0\}$，是以 $-n$ 为极点的闭半球。若 $z$ 在这个闭半球的极集中，它必须与赤道上的每个 $y$ 同时满足 $z\cdot y\le0$ 和 $z\cdot(-y)\le0$，所以 $z$ 垂直于整个赤道平面。于是 $z=\pm n$。再取 $y=-n$ 检验，只有 $z=n$ 满足不等式，而 $n$ 的确符合整个闭半球的约束。第一个极集含有赤道上的反点，无法整个落入开半球，说明仅有原集合位于开半球还不足以保证极集也如此。

</div>

<div data-mb-solution="scp-polar-cap-answer" data-mb-for="scp-polar-cap">

**解答 2.2。** 对候选极点 $y$，设 $\theta$ 是它距 $-n$ 的球面角。由于 $n\in C_\rho$，必须 $y\cdot n\le0$，所以 $\theta\le\pi/2$。若 $\theta=0$，则 $y=-n$ 符合全部约束。其余情况写 $y=-\cos\theta\,n+\sin\theta\,u$，其中 $u$ 是垂直于 $n$ 的单位向量。写 $x=\cos r\,n+\sin r\,v$，其中 $0\le r\le\rho$。对固定 $r$，用 $v=u$ 取得点积最大值 $-\cos(\theta+r)$。因为 $0\le\theta+r<\pi$，它在 $r$ 上递增，整个球冠上的最大值为 $-\cos(\theta+\rho)$。当且仅当 $\theta+\rho\le\pi/2$ 时，这个最大值不大于零，得到所述闭球冠。

</div>

<div data-mb-solution="scp-obtuse-triangle-answer" data-mb-for="scp-obtuse-triangle">

**解答 2.3。** 方程 $w_i\cdot v_j=-\delta_{ij}$ 给出 $w_1=(-1,0,1)$、$w_2=(0,-1,1)$、$w_3=(0,0,-\sqrt3)$。对偶顶点分别为 $(-1,0,1)/\sqrt2$、$(0,-1,1)/\sqrt2$、$(0,0,-1)$。前两个的点积是 $1/2$，对偶的第三条对边长 $\pi/3$，所以原三角形在 $v_3$ 的内角为 $2\pi/3$。直接核对时，从 $v_3$ 出发的两个切向量沿 $(2,-1,-1)$ 和 $(-1,2,-1)$，它们的归一化点积为 $-3/6=-1/2$，得到相同的角。

</div>

<div data-mb-solution="scp-polar-lune-answer" data-mb-for="scp-polar-lune">

**解答 2.4。** 取 $K=\{ra+sb:r,s\ge0\}$。它在 $a,b$ 张成的闭平面内由两个半平面给出，因此是闭凸锥，其极锥是 $\{x:a\cdot x\le0,\ b\cdot x\le0\}$。后一个锥与球面的交就是 $C$，并且 $K_C=K^\circ$。欧氏双极定理给 $C^\circ=K\cap S^2$，即从 $a$ 到 $b$ 的短大圆弧。这里使用的是对任意闭凸锥的双极论证。$C$ 的反点来自 $\operatorname{span}\{a,b\}^\perp$，确使它无法落入开半球，但它仍然是一个闭凸锥的球面截面。

</div>

<div data-mb-solution="scp-support-boundary-answer" data-mb-for="scp-support-boundary">

**解答 2.5。** 若 $x\cdot y<0$ 对每个 $x\in C$ 成立，由 $C$ 紧，连续函数 $x\mapsto -x\cdot y$ 取得正的最小值 $\delta$。对任何单位向量 $y'$ 若 $|y'-y|<\delta/2$，则对所有 $x\in C$ 有

$$
x\cdot y'\le -\delta+|y'-y|<0.
$$

于是 $y$ 是极集的内点。反过来，若 $x\cdot y=0$，则把 $y+\epsilon x$ 归一化所得单位方向可以任意接近 $y$，且与 $x$ 的点积为正，所以它不在极集内。极集本身闭，故属于极集的 $y$ 在其边界上。

</div>
