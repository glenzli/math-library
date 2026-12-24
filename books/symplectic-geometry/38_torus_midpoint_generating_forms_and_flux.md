# 第三十八章　近恒等的辛变换，为什么可以用中点上的闭一形式来表示

在余切丛里，闭一形式的图像是 Lagrange 子流形。对于一次接近恒等的辛变换，我们也可以把初始点和终点的图像看成 Lagrange 子流形，只是这次需要在两者之间选择适合的坐标。取中点和位移恰好把辛条件改写为一形式的闭性。在平坦环面上，这个坐标还有明确的全局通量读数，因此能区分哪些小辛变换的生成一形式是正合的、哪些虽闭却留下环路面积。

## 38.1 用中点给近恒等图选择一张全局坐标

在标准辛环面 $T^{2n}=\mathbb R^{2n}/\mathbb Z^{2n}$ 上用 $\omega_0=\sum_i dq_i\wedge dp_i$。设一光滑微分同胚 $\phi$ 有周期性位移提升

$$
\widetilde\phi(x)=x+u(x),\qquad u(x+z)=u(x)\quad(z\in\mathbb Z^{2n}),
$$

且在平直 Euclidean 范数下 $\|u\|_\infty<1$、$\|Du\|_\infty<1$。中点坐标为 $m=x+\tfrac12u(x)$。这个映射在覆盖空间 $\mathbb R^{2n}$ 为全局微分同胚：给任意 $m$，方程 $x=m-u(x)/2$ 的右侧为全空间的压缩映射，所以有唯一解；Jacobian $I+Du/2$ 可逆，逆映射光滑。它与格子平移相容，故在环面上同样为微分同胚。

现在令 $w(m)=u(x(m))$，则初、终点用中点重写为

$$
x=m-\frac12w(m),\qquad
y=m+\frac12w(m).
\tag{38.1}
$$

此处 $w$ 是全局周期实向量值函数，$\|w\|_\infty=\|u\|_\infty<1$；由导数链式法则与逆范数估计，

$$
\|Dw\|_\infty
\le\frac{\|Du\|_\infty}{1-\|Du\|_\infty/2}<2.
$$

反过来，任意光滑周期 $w$ 若 $\|Dw\|_\infty<2$，同样的压缩映射论证可知 $m\mapsto m\pm w(m)/2$ 都为环面微分同胚。将二者复合（后者复合前者的逆）便得到一个中点图描述的环面变换。这一逆构造本身不需要再检查所得位移导数是否严格小于一。

## 38.2 辛图条件恰好是位移收缩一形式闭合

在两份环面的乘积空间上，图坐标使用辛形式 $\Omega=-\omega_0\oplus\omega_0$。与[基本辛图条件](08_generating_functions_for_symplectic_maps.md)一样，$\phi$ 保辛当且仅当其图为 Lagrange 子流形。定义中点上的一形式

$$
\boxed{\alpha_m(v)=\omega_0(w(m),v).}
\tag{38.2}
$$

在图的两个切向量 $v,z$ 下，从 (38.1) 直接计算图上的乘积辛形式为

$$
\begin{aligned}
&-\omega_0(v-Dw\,v/2,z-Dw\,z/2)
+\omega_0(v+Dw\,v/2,z+Dw\,z/2)\\
&=\omega_0(Dw\,v,z)+\omega_0(v,Dw\,z).
\end{aligned}
$$

因为 $\omega_0$ 为常系数，上式恰是 $d\alpha(v,z)$（先取局部常坐标向量核对即可）。因此

$$
\boxed{\phi\text{ 保辛}\quad\Longleftrightarrow\quad d\alpha=0.}
\tag{38.3}
$$

反方向给了一个完全显式的构造：从任意闭一形式 $\alpha$ 先通过 (38.2) 求其唯一向量 $w$，若 $\|Dw\|_\infty<2$，用 (38.1) 得到一张辛图。若 $\alpha=dF$ 为正合一形式，$F$ 就是此中点图的一个全局实值生成函数（差一个加法常数不改变图）。在标准 $(q,p)$ 坐标，这相当于 $w=(F_p,-F_q)$，与本文的收缩约定直接相符。

不能将“闭”自动替换为“正合”，例如常平移 $u=w$ 对应常系数闭一形式，一般会在坐标圆上有非零周期。

## 38.3 将中点位移逐渐放大，精确读出这条同位的通量

假设 $d\alpha=0,\|Dw\|_\infty<2$。对 $0\le s\le1$ 定义

$$
x_s(m)=m-\frac s2 w(m),\qquad y_s(m)=m+\frac s2 w(m),\qquad
\phi_s=y_s\circ x_s^{-1}.
$$

两个坐标映射在每个 $s$ 为微分同胚，图一形式为 $s\alpha$ 仍闭，故 $\phi_s$ 是从恒等到 $\phi$ 的光滑保辛同位。设瞬时速度场为 $X_s=\dot\phi_s\circ\phi_s^{-1}$，我们证明

$$
x_s^*\phi_s^*(\iota_{X_s}\omega_0)=\alpha.
\tag{38.4}
$$

在固定初始 $x=x_s(m)$ 下，记 $m$ 随 $s$ 的变化率为 $\dot m$。微分初始关系得

$$
\bigl(I-\tfrac s2 Dw\bigr)\dot m=w/2 .
$$

终点变化率为 $\dot y=2\dot m=(I-\tfrac s2 Dw)^{-1}w$。另一方面，相对于 $m$ 的终点导数为 $I+\tfrac s2 Dw$。令 $B=sDw/2$；由 $d\alpha=0$，$B$ 是无穷小辛矩阵，即 $\omega_0(Bv,z)+\omega_0(v,Bz)=0$。因此

$$
\omega_0((I-B)^{-1}w,(I+B)v)=\omega_0(w,v),
$$

因为 $\omega_0((I-B)a,v)=\omega_0(a,(I+B)v)$。代入上述终点速度和空间导数，恰得 (38.4)。

由于 $x_s$ 和 $\phi_s$ 都与恒等同伦，闭形式的上同调类在这些拉回下保持。故每刻收缩形式 $\iota_{X_s}\omega_0$ 的类恰为 $[\alpha]$。按[通量定义](12_symplectic_isotopies_and_flux.md)积分一单位时间，

$$
\boxed{\operatorname{Flux}(\phi_s)=[\alpha].}
\tag{38.5}
$$

特别地，若 $\alpha$ 正合，则该同位每刻的速度收缩形式均正合，所以此路径是 Hamilton 同位。若 $\alpha$ 闭但不正合，这条路径本身就不是 Hamilton 同位。还须进一步区分它的终点是否可能由别的 Hamilton 路径到达。

## 38.4 小位移保证正合性恰是 Hamilton 终点条件

由[标准环面的通量格与终点判据](13_flat_torus_flux_lattice_and_hamiltonian_endpoints.md)，一个保辛同位的终点为 Hamilton 微分同胚，当且仅当通量类在坐标闭一形式整周期格 $\Lambda$ 中。对上述 $\phi_s$，通量恰为 $[\alpha]$。若再要求 $\|w\|_\infty<1$，则 $\alpha$ 在所有标准坐标圆上的周期绝对值都小于一：对单位坐标切向量 $v$，$|\omega_0(w,v)|\le\|w\|$，沿单位长度坐标圆积分即可。因此若这些周期是整数，只能全为零，闭一形式就正合。

所以在本文的小图条件下，

$$
\boxed{\phi\in\operatorname{Ham}(T^{2n},\omega_0)
\quad\Longleftrightarrow\quad \alpha=dF
\text{ 是全局正合一形式}.}
\tag{38.6}
$$

这个判据必须注明小位移条件及环面格子的归一化。若从恒等映射另选一个非零整数的常位移提升，例如 $w=(1,0,\ldots,0)$，仍表示恒等终点，但是缩放此位移得到的保辛环路通量具有非零整数周期，未必正合。它违反了 $\|w\|_\infty<1$；因此不构成对小图判据的反例。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 在标准二维环面上取常位移 $w=(1/3,-1/4)$，求中点一形式与缩放同位的通量，判断终点是否为 Hamilton 微分同胚。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 设二维 $w(q,p)=(a\sin(2\pi p),0)$，$|a|<1/\pi$。证明它满足中点图的小导数条件、求一个全局生成函数，并写出所得辛变换的初终关系。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 在二维环面上设 $w(q,p)=(a\sin(2\pi q),0)$、$0<|a|<1/\pi$。求 $d\alpha$，判断该中点图构造是否为保辛变换。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 令 $B$ 为满足 $\omega_0(Bv,z)+\omega_0(v,Bz)=0$ 的矩阵，且 $I-B$ 可逆。证明第 38.3 节使用的恒等式，并进一步证明 $(I+B)(I-B)^{-1}$ 是辛矩阵。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 恒等环面映射分别选零位移提升及常整位移提升 $w=(1,0)$（二维）。计算两种缩放路径的通量、模格读数及 Hamilton 路径判据，并指出为何不能将第二种提升用于 (38.6)。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
