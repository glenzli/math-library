# 第二章　圆盘点源的显式 Green 核与正性

把载荷集中到圆盘内部一点，位移会在点源附近留下一个特定的函数项。先在整个平面上校准这项，使两次 Laplace 运算恰好读出一个单位点源。随后加入光滑的修正，消去圆周上的位移与法向斜率。这个圆盘公式还能直接判断响应的符号，再沿点源的位置把响应叠加，便得到光滑载荷的解，并用前一章的能量唯一性确认它确是同一个边值问题。

## 2.1 把点源系数校准为一

沿用[第一章](01_clamped_and_navier_boundary_conditions.md)的 $\Delta$ 和单位圆盘 $D$。对 $y\in\mathbb R^2$，$\delta_y$ 是作用于 $\phi\in C_c^\infty(\mathbb R^2)$ 的分布 $\langle\delta_y,\phi\rangle=\phi(y)$。以下把 $r^2\log r$ 在 $r=0$ 的值定义为其连续极限 $0$。

<a id="biharmonic-plane-fundamental-normalization"></a>

**引理 2.1（平面双调和基本解）。** 函数

$$
E(x)=\frac{|x|^2\log|x|^2}{16\pi}
$$

局部可积，并在分布意义下满足 $\Delta^2E=\delta_0$。

**证明。** 令 $r=|x|>0$，直接算径向 Laplace 量得

$$
\Delta(r^2\log r^2)=8(\log r+1).
$$

将 Green 恒等式用在 $\{r>\varepsilon\}$ 与紧支撑试验函数上，内圆周项涉及 $r^2\log r^2$ 和其径向导数 $4r\log r+2r$。乘圆周长度 $2\pi\varepsilon$ 后，两类项都趋于零。因此第一次 $\Delta$ 在分布意义下仍得到同一局部可积函数 $8(\log r+1)$。

再对 $\log r$ 作同样的分部积分，利用 $\Delta\log r=0$ 对 $r>0$ 成立。内圆周的外法向为 $-e_r$，因此

$$
\int_{\{r>\varepsilon\}}\log r\,\Delta\phi\,dx
=\int_{r=\varepsilon}
   \left(-\log\varepsilon\,\partial_r\phi+\frac{\phi}{\varepsilon}\right)ds.
$$

第一项随 $\varepsilon|\log\varepsilon|\to0$ 消失，第二项趋于 $2\pi\phi(0)$。故 $\Delta\log r=2\pi\delta_0$。合并两次 $\Delta$ 及前面的系数 $1/(16\pi)$，恰得 $\delta_0$。$\square$

## 2.2 如何同时消去边界上的两个读数

对 $x,y\in D$，记

$$
q=|x-y|^2,\qquad b=(1-|x|^2)(1-|y|^2),\qquad Q=q+b .
$$

这里 $b>0$ 且 $Q>0$。两点不重合时，定义圆盘夹持 Green 核

$$
G(x,y)=\frac{b-q\log(1+b/q)}{16\pi}.
\tag{2.1}
$$

在 $x=y$ 时用连续值，即 $G(y,y)=(1-|y|^2)^2/(16\pi)$。这是圆盘显式双调和核的一种写法。历史公式及其积分形式见 [Gazzola、Grunau 与 Sweers，《Polyharmonic Boundary Value Problems》，式 (1.20)](https://gazzola.faculty.polimi.it/book_GGS.pdf#page=24)。

<a id="biharmonic-disk-clamped-green-function"></a>

**定理 2.2（核的点源、边界与符号）。** 固定任意 $y\in D$，$G(\cdot,y)$ 在 $\overline D\setminus\{y\}$ 光滑，且在 $D$ 内满足分布等式 $\Delta_x^2 G(x,y)=\delta_y$。对 $x\in\partial D$，有 $G(x,y)=\partial_{\nu_x}G(x,y)=0$。核在 $D\times D$ 上对称且严格为正。

**证明。** 为核对方程，把分子重写成

$$
b-q\log Q+q\log q .
$$

最后一项除以 $16\pi$ 就是引理 2.1 平移到 $y$ 的基本解。$b$ 关于 $x$ 是二次多项式，故被 $\Delta_x^2$ 消去。若 $y=0$，则 $Q=1$。若 $y\ne0$，

$$
Q=1-2x\cdot y+|x|^2|y|^2
=|y|^2\left|x-\frac{y}{|y|^2}\right|^2.
$$

反演点 $y/|y|^2$ 在 $\overline D$ 的外面，所以 $h(x)=\log Q$ 在 $\overline D$ 的一个邻域光滑并且调和。用 $\Delta q=4$ 和 $\nabla q=2(x-y)$ 得

$$
\Delta_x(qh)=4h+4(x-y)\cdot\nabla h .
$$

右侧还是调和的，因为 $\Delta((x-y)\cdot\nabla h)=2\Delta h+(x-y)\cdot\nabla\Delta h=0$。因此 $q\log Q$ 对 $\Delta_x^2$ 的贡献为零，点源只由 $q\log q$ 给出。

为核对边界，对固定 $y$ 在圆周上有 $q>0$、$b=0$。令 $B(q,b)=b-q\log(1+b/q)$，则

$$
B(q,0)=0,\qquad
\partial_b B(q,b)=\frac{b}{q+b},\qquad
\partial_q B(q,b)=-\log(1+b/q)+\frac{b}{q+b}.
$$

两个偏导在 $b=0$ 都是零，所以 $x$ 梯度在圆周也为零，尤其法向导数为零。对内部的 $x\ne y$，因为 $\log(1+s)<s$ 对 $s>0$ 成立，取 $s=b/q$ 即得 $G>0$。对角值也严格为正。$q,b$ 对调 $x,y$ 均不变，核因而对称。$\square$

例如载荷点在原点时，$q=r^2$、$b=1-r^2$，式 (2.1) 变成

$$
G(x,0)=\frac{1-r^2+r^2\log r^2}{16\pi}.
$$

外圆上的常数项与 $r^2$ 项互相抵消，径向导数为 $2r\log r^2/(16\pi)$，它也在 $r=1$ 消失。点源并不要求位移本身无穷大，在这里奇性出现在更高阶导数里。

## 2.3 从单点响应拼成普通载荷的解

<a id="biharmonic-disk-green-superposition"></a>

**定理 2.3（Green 表示与非负载荷）。** 若 $f\in C_c^\infty(D)$，则

$$
u(x)=\int_D G(x,y)f(y)\,dy
\tag{2.2}
$$

属于 $C^\infty(\overline D)$，且是第一章的唯一夹持弱解。若 $f\ge0$ 且 $f$ 不恒为零，则 $u(x)>0$ 对每个 $x\in D$ 成立。

**证明。** 将 $f$ 零延拓到平面，仍为光滑紧支撑函数。在 (2.2) 中，将 $G$ 分成 $E(x-y)$ 和由 $b-q\log Q$ 组成的修正。第一项换元 $z=x-y$ 后成为 $\int_{\mathbb R^2} E(z)f(x-z)\,dz$。在 $x$ 的任意有界邻域，$z$ 的有效范围一致有界。各阶导数可以作用在光滑函数 $f(x-z)$ 上，并用局部可积的 $|E(z)|$ 作支配，因此这项在整个平面光滑。对修正项，因为 $y$ 留在 $f$ 的紧支撑中，$Q$ 在 $x$ 属于 $\overline D$ 的稍大邻域中统一远离零。事实上对 $|x|\le1$ 和 $|y|\le r_0<1$，有 $Q\ge(1-r_0)^2$，再用连续性扩大邻域。于是修正项对 $x$ 的各阶导数均可在积分号下计算。这给出 $u$ 在 $\overline D$ 的光滑性。

固定 $x\in\partial D$ 时，$y$ 的支撑也与 $x$ 相隔正距离，所以可在边界直接积分核与法向导数。两者皆零，故 $u=\partial_\nu u=0$。再以 $\phi\in C_c^\infty(D)$ 测试，局部可积的基本解与光滑修正允许在有限区域上换序。定理 2.2 给出

$$
\int_D u(x)\Delta^2\phi(x)\,dx
=\int_D f(y)\left(\int_D G(x,y)\Delta^2\phi(x)\,dx\right)dy
=\int_D f(y)\phi(y)\,dy.
$$

由于 $u$ 光滑，这就是点态方程 $\Delta^2u=f$。第一章的边界截断证明给出 $u\in H_0^2(D)$，再经两次分部积分与闭包即可验证弱式 (1.2)。由能量定理，解唯一。最后，若 $f$ 非负且在某个非空开集为正，则核严格为正的结论使 (2.2) 在每个内点都正。$\square$

这里的正性来自圆盘核的显式不等式。换了区域，边界修正就要随区域重建，点源归一化只能校准其中的奇性。

## 习题

<div data-mb-exercise="biharmonic-02-centered-pole">

**2.1** 从式 (2.1) 求 $G(x,0)$ 及其对角值。对 $0<r<1$ 直接求 $\Delta_xG(x,0)$，并核对它的第二次 Laplace 运算在穿孔圆盘内为零。

</div>

<div data-mb-exercise="biharmonic-02-harmonic-correction">

**2.2** 取 $y=(1/2,0)$。写出 $Q$ 的反演点形式，解释 $\log Q$ 在 $\overline D$ 邻域调和，并用乘积公式计算 $\Delta_x^2(q\log Q)$。

</div>

<div data-mb-exercise="biharmonic-02-boundary-quadratic">

**2.3** 固定 $y\in D$ 和边界点 $x_0\in\partial D$，证明 $x\to x_0$ 且 $x\in D$ 时，

$$
\frac{G(x,y)}{(1-|x|^2)^2}\longrightarrow
\frac{(1-|y|^2)^2}{32\pi |x_0-y|^2}.
$$

</div>

<div data-mb-exercise="biharmonic-02-center-load-integral">

**2.4** 用极坐标计算 $\int_D G(0,y)\,dy$，与第一章均匀载荷下的夹持解在圆心的值比较。直接验证这一积分，不需要把定理 2.3 应用于非紧支撑载荷。

</div>

<div data-mb-exercise="biharmonic-02-radius-scaling">

**2.5** 对半径 $R>0$ 的圆盘 $D_R=\{x:|x|<R\}$，证明 $G_R(x,y)=R^2G(x/R,y/R)$ 满足单位点源和夹持边界条件，并给出其在极点 $x=y=0$ 的值。

</div>
