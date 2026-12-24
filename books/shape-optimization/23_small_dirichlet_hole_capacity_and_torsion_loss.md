# 第二十三章　平面小孔的相对容量与扭转刚度损失

圆环的精确公式说明，一个趋于零的内圆边界能带来远大于面积损失的刚度变化。现在不要求外边界是圆，也不要求小孔位于某个对称中心。我们首先把挖孔后的扭转解理解为原解的一次能量正交投影，再用相对容量刻画为新边界强迫解降低所需的最小梯度能量。这种做法给出一般光滑平面区域内一个小圆孔的对数首项。

## 23.1 相对容量的变分定义

设 $\Omega\subset\mathbb R^2$ 是有界连通光滑区域，$x_0\in\Omega$。固定 $R_-,R_+>0$，使

$$
\overline{B(x_0,R_-)}\subset\Omega,\qquad
\overline\Omega\subset B(x_0,R_+).
$$

讨论 $0<a<R_-/2$；记 $K_a=\overline{B(x_0,a)}$，挖孔区域为 $\Omega_a=\Omega\setminus K_a$。在实 Hilbert 空间 $H_0^1(\Omega)$ 中采用梯度能量范数

$$
\|v\|_\nabla^2=\int_\Omega|\nabla v|^2\,dx,
$$

由 Poincaré 不等式，这是一个完备的等价范数。定义孔相对于外域的容量

$$
\operatorname{cap}_\Omega(K_a)=
\inf\left\{\|v\|_\nabla^2:v\in H_0^1(\Omega),\
v=1\ \text{几乎处处于 }B(x_0,a)\right\}.
$$

这是本章使用的容量归一化，没有除以 $2\pi$。可行函数存在，例如一个支撑于 $B(x_0,R_-)$ 且在 $K_a$ 为一的光滑截断函数。约束 $v=1$ 在孔内是闭的仿射条件：梯度范数收敛通过 Poincaré 也推出 $L^2$ 收敛。故 Hilbert 空间投影定理保证能量最小者 $h_a$ 唯一存在。

对任意在孔内为零的 $H_0^1(\Omega)$ 测试函数 $\varphi$，$h_a+t\varphi$ 对实数 $t$ 仍可行。对能量求导得到 $\int\nabla h_a\cdot\nabla\varphi=0$，所以 $h_a$ 在 $\Omega_a$ 弱调和。把 $h_a$ 截断到 $[0,1]$ 不增加梯度能量，仍满足孔内约束，由唯一性 $0\le h_a\le1$。这里用到 Sobolev 函数的 Lipschitz 截断链式法则。$h_a$ 就是内边界为一、外边界为零的调和函数的孔内常值延拓。

## 23.2 用圆环夹住一般外域

**定理 23.1（精确圆盘容量及对数首项）。** 对外圆盘 $B(x_0,R)$ 与内圆 $K_a$，$R>a>0$，

$$
\operatorname{cap}_{B(x_0,R)}(K_a)=\frac{2\pi}{\log(R/a)}.
$$

并且一般外域满足

$$
\frac{2\pi}{\log(R_+/a)}
\le \operatorname{cap}_\Omega(K_a)
\le \frac{2\pi}{\log(R_-/a)}.
$$

因此以固定参考长度 $R_-$ 定义 $\ell_a=\log(R_-/a)$ 时，

$$
\lim_{a\to0^+}\ell_a\operatorname{cap}_\Omega(K_a)=2\pi.
$$

**证明。** 在圆环中取

$$
h(r)=\frac{\log(R/r)}{\log(R/a)}\quad (a<r<R),
$$

在 $r\le a$ 上取一。它是具有相应零外边界的 $H^1$ 函数，且在环内调和。对于孔内为零的 $H_0^1(B_R)$ 测试函数，其在环内的限制属于 $H_0^1(B_R\setminus K_a)$：两条边界的 Sobolev 迹均为零。这里使用光滑区域的基本迹定理，即 $H^1$ 函数属于 $H_0^1$ 当且仅当它的边界迹为零。故对任意上述测试函数，$\int\nabla h\cdot\nabla\varphi=0$。将能量在 $h$ 处展开，交叉项消失，说明 $h$ 是唯一最小者。计算

$$
\int_a^R 2\pi r|h'(r)|^2\,dr
=\frac{2\pi}{\log(R/a)^2}\int_a^R\frac{dr}{r}
=\frac{2\pi}{\log(R/a)}.
$$

对同一内孔，外域越大，容量越小：小域中的可行函数零延拓到大域，能量保持。用两个包含关系夹住原域即得容量上下界。最后，

$$
\log(R_+/a)=\ell_a+\log(R_+/R_-),
$$

两端乘 $\ell_a$ 后都趋到 $2\pi$，得所需极限。$\square$

这说明容量的主项与所选的固定参考长度无关，因为改变参考长度只会给对数增加一个有限常数。这里不需要假定圆孔和原域具有共同的对称中心。

## 23.3 刚度损失是一个正交投影误差

令 $u$、$u_a$ 分别是 $\Omega$ 和 $\Omega_a$ 的扭转函数，均在各自所有边界满足零条件。将 $u_a$ 零延拓到 $\Omega$，记为 $\widetilde u_a$，并定义

$$
w_a=u-\widetilde u_a.
$$

在原孔内，$w_a=u$。对于孔内为零的任何 $v\in H_0^1(\Omega)$，其在 $\Omega_a$ 上的限制属于 $H_0^1(\Omega_a)$，由前节所述迹定理；反过来该空间的函数零延拓也属于此子空间。因此两域的弱方程相减给出

$$
\int_\Omega\nabla w_a\cdot\nabla v\,dx=0.
$$

即 $w_a$ 与所有孔内为零的测试函数梯度正交。

**命题 23.2（损失的精确变分表示）。** 有

$$
\mathcal T(\Omega)-\mathcal T(\Omega_a)
=\|w_a\|_\nabla^2
=\min\left\{\|v\|_\nabla^2:v\in H_0^1(\Omega),\
v=u\ \text{几乎处处于 }B(x_0,a)\right\}.
$$

**证明。** 第一式由正交性和第八章的能量恒等式得到：取 $v=\widetilde u_a$，于是

$$
\|\nabla u\|_2^2=\|\nabla\widetilde u_a\|_2^2+\|\nabla w_a\|_2^2.
$$

前两项分别为两域的刚度。对任意后面最小化问题的可行函数 $v$，差 $v-w_a$ 在孔内为零，故正交性给 $\|v\|_\nabla^2=\|w_a\|_\nabla^2+\|v-w_a\|_\nabla^2$。因此最小值由 $w_a$ 唯一取得。$\square$

与容量问题相比，这里的孔内约束不是常数一，而是原扭转函数 $u$。若孔很小，这个函数局部接近常数 $u(x_0)$。以下定量说明这种替代对最小能量的影响。

## 23.4 小孔损失的一般首项

原解 $u$ 由内部光滑性可在 $x_0$ 附近作为 $C^1$ 函数使用。最大值原理给出 $u(x_0)>0$。记 $U=u(x_0)$，以及孔容量 $\gamma_a=\operatorname{cap}_\Omega(K_a)$。

**定理 23.3（一个小内圆孔的刚度亏量）。** 在上述固定外域及固定内点的条件下，

$$
\mathcal T(\Omega)-\mathcal T(\Omega_a)
=U^2\gamma_a+O(a\sqrt{\gamma_a}+a^2)
\sim\frac{2\pi u(x_0)^2}{\log(R_-/a)}.
$$

大 $O$ 常数可以依赖 $\Omega,x_0$ 及固定参考尺度，但不依赖足够小的 $a$。

**证明。** 首先令 $m_a=\min_{K_a}u$。当 $a$ 足够小时，$m_a=U+O(a)>0$。函数 $w_a/m_a$ 在孔内至少为一，将其截断为不超过一（取 $\min(w_a/m_a,1)$）后进入容量的可行集合，且梯度能量不增加。所以

$$
\|w_a\|_\nabla^2\ge m_a^2\gamma_a\ge U^2\gamma_a-O(a\gamma_a).
$$

为给出上界，取一个固定光滑截断 $\chi:\mathbb R^2\to[0,1]$，在单位圆盘为一、在半径二的圆盘外为零，记

$$
\eta_a(x)=\chi((x-x_0)/a)\,(u(x)-U).
$$

在孔内这一项恰好是 $u-U$。而在其支撑内，$|u(x)-U|\le C a$，$|\nabla u|\le C$，截断函数的梯度量级是 $1/a$。因此 $|\nabla\eta_a|\le C'$，支撑面积至多 $4\pi a^2$，从而

$$
\|\eta_a\|_\nabla\le C'' a.
$$

利用 $Uh_a+\eta_a$ 作为命题23.2 最小化中的可行函数，三角不等式及容量定义得到

$$
\|w_a\|_\nabla^2
\le(U\sqrt{\gamma_a}+C''a)^2
=U^2\gamma_a+O(a\sqrt{\gamma_a}+a^2).
$$

由于容量趋于零，$a\gamma_a\le a\sqrt{\gamma_a}$ 对足够小 $a$ 成立，故上下界合成第一个结论。又由 $\ell_a\gamma_a\to2\pi$，有

$$
\frac{a}{\sqrt{\gamma_a}}=O(a\sqrt{\ell_a})\to0,\qquad
\frac{a^2}{\gamma_a}=O(a^2\ell_a)\to0.
$$

故所有误差项均小于 $\gamma_a$ 的首阶，得到所需对数等价式。$\square$

对于原外域是圆盘且孔位于原中心，$U=R^2/4$，于是首项恰为 $\pi R^4/(8\log(R/a))$，和上一章的精确闭式一致。若把孔移到固定的另一内点，主项系数变成该点原扭转函数值的平方；这说明相同面积的小孔对不同位置的刚度影响不同。这里没有处理孔的位置随 $a$ 接近原边界的情况；此时固定内点假设和容量夹逼中的固定内半径都可能失效，不能直接把上述首项当成统一的移动孔估计。

## 习题

<div data-mb-exercise="ch23-ex01">

直接计算圆环调和函数 $h(r)=\log(R/r)/\log(R/a)$ 的梯度能量。若外半径从 $R$ 变为 $R^2/a$，内孔不变，容量如何变化？

</div>

<div data-mb-exercise="ch23-ex02">

设 $B(x_0,1)\subset\Omega\subset B(x_0,4)$，且第一包含关系的闭包仍在 $\Omega$ 内。写出 $\operatorname{cap}_\Omega(K_a)$ 的上下界，并求乘 $\log(1/a)$ 后的极限。

</div>

<div data-mb-exercise="ch23-ex03">

在半径 $R$ 的原圆盘中，于固定内点 $x_0$ 挖半径为 $a$ 的圆孔。令 $|x_0|=\lambda R$，$0\le\lambda<1$，求对数首项系数。与原中心挖同样的小孔比较，在 $\lambda=1/2$ 时系数之比是多少？

</div>

<div data-mb-exercise="ch23-ex04">

证明 $w_a=u-\widetilde u_a$ 不仅满足最小能量表示，而且 $w_a$ 本身在穿孔域内调和。再说明为何不应取穿孔域上原扭转函数的简单限制作为穿孔问题的弱解。

</div>

<div data-mb-exercise="ch23-ex05">

设原域面积为 $A_0>0$，挖小孔后将穿孔域整体等比放大，使面积恢复到 $A_0$。证明这种等面积比较的刚度亏量仍具有定理23.3 的相同首项。

</div>
