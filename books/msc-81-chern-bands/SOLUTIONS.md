# 习题解答

## 第一章　怎样用谱投影计算 Berry 曲率

<div data-mb-solution="solution-scalar-shift-and-projector" data-mb-for="scalar-shift-and-projector">

**1.1　解。** $n=(0,0,1)$，因此 $P=(I-\sigma_z)/2=\operatorname{diag}(0,1)$。当 $d_0=0$ 时，$E_-=-2,E_+=2$；当 $d_0=3$ 时，$E_-=1,E_+=5$。两次的下能带都由 $e_2$ 张成，带间距都是 $4$。

</div>

<div data-mb-solution="solution-projected-chart-sections" data-mb-for="projected-chart-sections">

**1.2　解。** 对正交投影有 $\|Pe_j\|^2=\langle e_j,Pe_j\rangle$。直接取矩阵的两个对角元得到

$$
\|Pe_1\|^2=\frac{1-n_z}{2},\qquad \|Pe_2\|^2=\frac{1+n_z}{2}.
$$

北极 $n_z=1$，可用 $Pe_2$；南极 $n_z=-1$，可用 $Pe_1$；赤道 $n_z=0$，两者的范数平方都是 $1/2$，所以都可归一化成局部向量。

</div>

<div data-mb-solution="solution-connection-from-angle-vector" data-mb-for="connection-from-angle-vector">

**1.3　解。** 对 $x$ 求导，只有第二分量变化，故 $u^\dagger\partial_x u=i\sin^2(\beta/2)$，从而 $A_x=-\sin^2(\beta/2)$。对 $\beta$ 求导，两项为 $-\frac12\cos(\beta/2)\sin(\beta/2)$ 和 $\frac12\sin(\beta/2)\cos(\beta/2)$，相加是零，所以 $A_\beta=0$。于是

$$
\mathcal F_{x\beta}=\partial_x A_\beta-\partial_\beta A_x=\tfrac12\sin\beta.
$$

</div>

<div data-mb-solution="solution-phase-shift-curvature" data-mb-for="phase-shift-curvature">

**1.4　解。** 相位 $\chi=x\beta$ 的两个偏导数是 $\beta,x$。新的联络分量为 $A_x'=-\sin^2(\beta/2)-\beta$ 与 $A_\beta'=-x$。因此

$$
\partial_x A_\beta'-\partial_\beta A_x'=-1-\bigl(-\tfrac12\sin\beta-1\bigr)=\tfrac12\sin\beta.
$$

额外的两个常数项互相抵消。

</div>

<div data-mb-solution="solution-disk-integrated-curvature" data-mb-for="disk-integrated-curvature">

**1.5　解。** 设极坐标半径为 $r$，对角度积分后给出

$$
\int_{\{x^2+y^2\le R^2\}}\mathcal F_{xy}\,dx\,dy
=\pi m\int_0^R\frac{r\,dr}{(r^2+m^2)^{3/2}}
=\pi\left(1-\frac{m}{\sqrt{R^2+m^2}}\right).
$$

这里 $m>0$，所以原函数在下端点给出 $-1/m$。令 $R\to\infty$ 得 $\pi$，再除以 $2\pi$ 等于 $1/2$。这个积分定义在非紧的平面上，第二章闭合环面的整数公式不适用。

</div>

## 第二章　一个整数怎样区分能带

<div data-mb-solution="solution-count-north-preimages" data-mb-for="count-north-preimages">

**2.1　解。** 在 $m=-1/2$ 时，只有 $(0,0)$ 的 $d_z=m+2>0$；两余弦同号为正，符号为 $+1$，故 $C=1$。在 $m=1/2$ 时，$(0,0)$、$(\pi,0)$ 和 $(0,\pi)$ 的 $d_z$ 为正，符号依次为 $+1,-1,-1$；$(\pi,\pi)$ 的 $d_z<0$，不计入北极逆像。因此 $C=1-1-1=-1$。

</div>

<div data-mb-solution="solution-closing-momenta" data-mb-for="closing-momenta">

**2.2　解。** $\sin k_x=\sin k_y=0$ 只在四个点出现。在 $m=-2$ 时只有 $(0,0)$ 的 $d_z=0$；在 $m=0$ 时是 $(\pi,0)$ 和 $(0,\pi)$；在 $m=2$ 时是 $(\pi,\pi)$。这些点上 $E_-=E_+$，$n=\mathbf d/|\mathbf d|$ 无定义，因此按 (2.1) 使用的全局光滑下能带投影没有建立。

</div>

<div data-mb-solution="solution-bounded-perturbation-gap" data-mb-for="bounded-perturbation-gap">

**2.3　解。** 令 $a=\cos k_x,b=\cos k_y$。在 $m=-1$ 时，

$$
|\mathbf d|^2=(1-a^2)+(1-b^2)+(-1+a+b)^2
=1+2(1-a)(1-b)\ge1.
$$

沿 $\mathbf d_t=\mathbf d+(0,0,\frac t2\cos(k_x+k_y))$，$0\le t\le1$，有 $|\mathbf d_t|\ge |\mathbf d|-t/2\ge1/2$。因此命题 2.2 适用，新模型的 Chern 数仍为 $C(-1)=1$。

</div>

<div data-mb-solution="solution-reverse-orientation-on-torus" data-mb-for="reverse-orientation-on-torus">

**2.4　解。** 记交换映射为 $S(k_x,k_y)=(k_y,k_x)$。它把 $dk_x\wedge dk_y$ 拉回为 $dk_y\wedge dk_x=-dk_x\wedge dk_y$。新模型的曲率形式为原形式经 $S$ 的拉回，即在原定向下的曲率函数为 $-\mathcal F_{xy}(k_y,k_x)$。交换积分变量后得到新积分等于原积分的相反数，故 $m=-1$ 时新 Chern 数为 $-1$。

</div>

<div data-mb-solution="solution-global-periodic-eigenvector" data-mb-for="global-periodic-eigenvector">

**2.5　解。** 若全局 $u$ 存在，$A=i u^\dagger du$ 就是全环面上的光滑一阶形式，其外微分等于曲率形式。环面无边界，Stokes 公式给 $\int_{\mathbb T^2}dA=0$。但 (2.3) 给 $m=1$ 时 $C=-1$，即积分是 $-2\pi$，矛盾。在任一点至少有一个 $Pe_j\ne0$，因为 $P$ 的秩为 $1$；连续性使选中的向量在一邻域内仍非零，因而仍可局部归一化。

</div>

## 第三章　完全占据时的横向响应

<div data-mb-solution="solution-interband-matrix-element-at-origin" data-mb-for="interband-matrix-element-at-origin">

**3.1　解。** 在原点，$E_+-E_-=2m$。$\langle e_2,\sigma_xe_1\rangle=1$，$\langle e_1,\sigma_y e_2\rangle=-i$，所以 $B_{xy}=-i/(4m^2)$，其共轭 $B_{yx}=i/(4m^2)$。代入得 $i(B_{xy}-B_{yx})=1/(2m^2)$。式 (1.1) 在 $\mathbf d=(0,0,m)$ 也给出 $m/(2m^3)=1/(2m^2)$。

</div>

<div data-mb-solution="solution-positive-rescaling-spectral-response" data-mb-for="positive-rescaling-spectral-response">

**3.2　解。** 令 $\widehat H=\lambda H$。$\lambda>0$ 保留能带的排序与向量，新的带间距为 $\lambda(E_+-E_-)$。由乘积法则

$$
\langle u,(\partial_\ell\widehat H)v\rangle
=(\partial_\ell\lambda)\langle u,Hv\rangle+\lambda\langle u,(\partial_\ell H)v\rangle.
$$

第一项为 $(\partial_\ell\lambda)E_+\langle u,v\rangle=0$。交换 $u,v$ 的另一项也同样消去。带间响应的分子与分母都乘 $\lambda^2$，故 $B_{xy}$ 保持不变。

</div>

<div data-mb-solution="solution-chemical-potential-interval" data-mb-for="chemical-potential-interval">

**3.3　解。** 本征值为 $a\cos k_x-1$ 与 $a\cos k_x+1$。前者最大为 $a-1$，后者最小为 $1-a$。所有合格化学势组成开区间 $(a-1,1-a)$，它非空当且仅当 $0\le a<1$。在 $a=1$ 时上下两端相等，只有逐点带间距仍为正。

</div>

<div data-mb-solution="solution-odd-curvature-nonzero-local-values" data-mb-for="odd-curvature-nonzero-local-values">

**3.4　解。** 在 $(\pi/2,\pi/2)$，$\mathbf d=(0,0,2)$，两个偏导数为 $(-1,-1,0)$ 与 $(0,-1,-1)$。叉积的第三分量为 $1$，所以式 (1.1) 的分子为 $2$，分母为 $16$，给 $1/8$。命题 3.2 给出反向动量处的结果 $-1/8$。曲率积分为零来自抵消，局部值可以非零。

</div>

<div data-mb-solution="solution-complementary-band-cancellation" data-mb-for="complementary-band-cancellation">

**3.5　解。** 写 $Q=I-P$。$\partial_\ell Q=-\partial_\ell P$，故 $[\partial_xQ,\partial_yQ]=[\partial_xP,\partial_yP]=M$。交换子的迹是零，因此

$$
i\operatorname{tr}(QM)=i\operatorname{tr}(M)-i\operatorname{tr}(PM)
=-i\operatorname{tr}(PM).
$$

所以全环面上两条带的曲率逐点互为相反数。在 $m=-1$ 时下能带的 Chern 数为 $1$，上能带为 $-1$。两条曲率之和的积分为零。

</div>
