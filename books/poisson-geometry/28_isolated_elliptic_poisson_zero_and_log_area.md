# 第二十八章　孤立二次零点为何只留下一个面积系数

在[第二十一章](21_poisson_linearization_surfaces_and_semisimple_germs.md)，一个简单零点的局部模型是 $\{x,y\}=x$，零集是一条曲线。如果括号只在原点消失，而且领头的二次项正定，就没有可以沿着走的零曲线。此时线性括号完全为零，但穿孔邻域依然是一张辛叶，靠近原点时它的面积以对数速度发散。我们将证明：不仅这个对数系数没法换坐标消掉，它还是这种孤立零点唯一的局部参数。

## 28.1 先把二次项写圆，不把坐标面积当成不变量

在定向曲面的正向坐标里写
$$
\pi=f(x,y)\,\partial_x\wedge\partial_y,\qquad
f(0)=0,\quad df(0)=0,\quad
f(x,y)=(x,y)Q(x,y)^{\mathsf T}+O(r^3),
\tag{28.1}
$$
其中 $Q$ 是对称正定矩阵，$r=\sqrt{x^2+y^2}$。曲面上任意双向量都是 Poisson 张量；此处原点是零维叶，缩小后的穿孔圆盘连通、秩为二，是局部的二维叶。沿用[第二章](02_regular_poisson_and_symplectic_leaves.md)的叶形式符号，在穿孔圆盘上
$$
\omega=\frac{dx\wedge dy}{f(x,y)} .
$$
例如按 $X_H(g)=\{H,g\}$，这确实满足 $\iota_{X_H}\omega=-dH$。

若换成正向坐标 $u=\psi(x,y)$，在线性部分令 $L=D\psi(0)$，则新二次系数矩阵为
$$
Q'=(\det L)L^{-\mathsf T}QL^{-1},\qquad
\det Q'=\det Q .
\tag{28.2}
$$
第一式来自双向量系数要乘 Jacobian，而自变量要换成旧坐标斜率 $L^{-1}$；由于 $f$ 没有常数项和一次项，只保留这两个变换各自的领头部分就够了。第二式利用维数恰为二。注意即便把 $f$ 当成标量函数写圆，双向量仍会带进 Jacobian，不能据此直接把 $\pi$ 变为 $(u^2+v^2)\partial_u\wedge\partial_v$。

**命题 28.1（正向的标量 Morse 坐标）。** 存在光滑正向坐标，使标量函数 $f$ 等于坐标半径平方。若在新坐标取 $x,y$ 为名，叶形式则写成
$$
\omega=a(x,y)\frac{dx\wedge dy}{r^2},\qquad
a>0,\qquad a(0)=c=\frac1{\sqrt{\det Q}} .
\tag{28.3}
$$

**证明。** 以列向量 $z$ 记旧坐标，沿从零到 $z$ 的直线使用 Taylor 积分余项，
$$
f(z)=z^{\mathsf T}B(z)z,\qquad B(z)=\int_0^1(1-s)D^2f(sz)\,ds .
$$
$B(0)=Q$，在充分小邻域上 $B(z)$ 正定。用光滑的上三角 Cholesky 分解 $B(z)=C(z)^{\mathsf T}C(z)$，取对角为正；在二维，这只要对正数 $B_{11}$ 与 $B_{22}-B_{12}^2/B_{11}$ 开平方，再用 $B_{12}/\sqrt{B_{11}}$ 填入非对角项。因此 $z\mapsto C(z)z$ 光滑，原点微分是可逆且正行列式的 $C(0)$。由逆函数定理给正向坐标，在其中 $f$ 的标量值就是 $r^2$。旧面积拉到新坐标系时乘正密度 $a$，且其在原点的值为 $\det(C(0)^{-1})=1/\sqrt{\det Q}$。这样得到的是 (28.3)，而非把 $a$ 直接扔掉。

## 28.2 径向 Moser 场在零点仍光滑

在穿孔圆盘上令 $R=x\partial_x+y\partial_y$，并令
$$
d\theta=\frac{x\,dy-y\,dx}{r^2},\qquad
\frac{dx\wedge dy}{r^2}=d(\log r)\wedge d\theta .
$$
这里 $d\theta$ 是全局的一形式，不假定角坐标是单值函数。沿射线的导数由 $R$ 给出，因此若 $\chi$ 光滑，则 $d(\chi\,d\theta)=R(\chi)\,d(\log r)\wedge d\theta$。

**定理 28.2（孤立正定二次零的正规形）。** (28.1) 在保定向的局部微分同胚下等价于
$$
\pi_{\rm nf}=\sqrt{\det Q}\,(x^2+y^2)\,\partial_x\wedge\partial_y .
\tag{28.4}
$$
而 $\det Q$ 相同的两个这样的零点局部等价，且 $\det Q$ 不同则不等价。

**证明。** 在 (28.3) 的坐标中令 $a_t=(1-t)c+ta$、$\omega_t=a_t\,d(\log r)\wedge d\theta$。取
$$
\chi(z)=\int_0^1\frac{a(sz)-c}{s}\,ds .
$$
式中 $s=0$ 的除法是可去的：分子除以 $s$ 等于 $\int_0^1 da(\tau sz)[z]\,d\tau$，对 $z,s$ 光滑。于是 $\chi$ 光滑且在原点为零。沿径向求导后，用微积分基本定理可化为 $R\chi=a-c$。故在穿孔邻域有 $\partial_t\omega_t=d(\chi\,d\theta)$。取
$$
X_t=-\frac{\chi}{a_t}\,R
$$
就满足 $\iota_{X_t}\omega_t=-\chi\,d\theta$。虽然这个方程使用了奇异的一形式，$X_t$ 在原点是光滑的，且为 $O(r^2)$。取原点附近足够小的初值，常微分方程的估计保证它的流 $\Phi_t$ 定义到 $t=1$；固定零点，并因 $DX_t(0)=0$ 有 $D\Phi_t(0)=I$。由含时拉回公式，在穿孔邻域
$$
\frac{d}{dt}\Phi_t^*\omega_t
=\Phi_t^*\bigl(d(\chi\,d\theta)+d\iota_{X_t}\omega_t\bigr)=0.
$$
于是 $\Phi_1^*\omega=c\,dx\wedge dy/r^2$。取对应的 Poisson 张量，所得关系也在原点成立，因为两边都是光滑张量，已经在稠密的穿孔邻域相等。最后由 (28.2) 可知 $\det Q$ 不变；同值时两边有相同正规形。

## 28.3 在面积里如何读出同一个参数

固定一个充分小的外半径 $r_0$，在 (28.3) 的坐标中，
$$
\int_{\varepsilon<r<r_0}\omega
=2\pi c\log\left(\frac{r_0}{\varepsilon}\right)+O(1)
\qquad(\varepsilon\downarrow0).
\tag{28.5}
$$
因为 $a(z)-c=O(r)$，故它乘 $dr/r\,d\theta$ 后的误差在原点附近可积，积分一致有界。换一个正向光滑坐标后，小圆盘像的内边界被夹在两个半径分别为常数倍 $\varepsilon$ 的小圆之间；这是坐标映射和逆映射在原点附近的导数都一致有界的结果。外边界固定后，再改一次外边界只加一个有限量，并且两个内圆之间的辛面积一致有界。因此 (28.5) 的对数系数不只是某一张坐标图的读数，而是该孤立零点的内在读数。

例如 $\pi=(2x^2+3y^2)\partial_x\wedge\partial_y$ 的正常系数是 $\sqrt6$，正则叶的环带面积按 $2\pi/\sqrt6$ 的斜率增长。它和 $(x^2+y^2)\partial_x\wedge\partial_y$ 的零集、秩层次与线性部分都一样，实际的 Poisson 胚却不等价。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 取 $f(x,y)=2x^2+2xy+3y^2+x^3$。求正规形系数和环带面积的对数增长系数。再用坐标 $(u,v)=(2x,y)$ 直接核对新二次矩阵与其行列式。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 若 (28.3) 的 $a(x,y)=1+\alpha x+\beta y+\gamma r^2$，求定理 28.2 的 $\chi$ 与 $X_t$。不用求出完整流，证明时间一映射在零点的一阶部分是恒等。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 对 $\omega=(c+\kappa r^2)\,dr/r\wedge d\theta$（$c>0$），直接找一个保持角度的换半径 $r\mapsto R(r)$，使 $\omega$ 成为 $c\,dR/R\wedge d\theta$。要求该换元能光滑地延伸成原点附近的平面微分同胚。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 在 (28.4) 写 $\lambda=\sqrt{\det Q}$，取 $H=(x^2+y^2)/2$。求每条小圆轨道的周期，并把它与以两条能量圆为边界的环带面积对能量上端的导数比较。说明为什么圆的几何长度趋零时，周期仍可发散。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 比较 $\pi=(x^2-y^2)\partial_x\wedge\partial_y$ 与正定二次模型。只看零集和秩二部分的连通性，说明为什么一个光滑换元不能把前者变成后者，尽管二者在原点的线性部分都为零。

</div>
