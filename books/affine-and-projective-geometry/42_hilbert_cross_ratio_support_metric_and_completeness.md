# 第四十二章　把交比放进任意有界凸域，为什么仍得到一套完整的度量

第十一章在圆盘中利用弦的两个边界点，把交比改写成距离。这一构造并不依赖圆形边界：任何有界开凸域中，从一点沿直线走向另一点，两端都能找到边界点。真正需要解释的是，不同的直线给出的交比能否满足三角不等式，以及边界在这个新距离下离内部究竟有多远。本章通过支撑仿射函数把三角不等式从一条线上的公式推广至整个凸域，并证明所得度量具有原来的局部拓扑、却把边界推到了无穷远。

## 42.1 弦的边界与交比距离

设 $\Omega\subset\mathbb R^n$ 是非空有界开凸集，$n\ge1$，记 $K=\overline\Omega$。这里 $\Omega=\operatorname{int}K$：固定内点 $q$ 及含于 $\Omega$ 的小球 $B(q,r)$，若 $w\in K$，则对 $0\le\lambda<1$，点 $(1-\lambda)q+\lambda w$ 在 $\Omega$ 中。确实，用 $w_j\in\Omega$ 逼近 $w$，凸性给以 $(1-\lambda)q+\lambda w_j$ 为心、半径 $(1-\lambda)r$ 的球均在 $\Omega$ 中，故极限球心也在其中。对 $z\in\operatorname{int}K$ 且 $z\ne q$，把从 $q$ 到 $z$ 的线段稍向前延伸至 $w\in K$，便由前一结论知 $z\in\Omega$；$z=q$ 不需论证。对不同的 $x,y\in\Omega$，包含二者的直线与 $\Omega$ 的交是一个非空有界开区间，设其两个端点为 $a,b$，排成 $a,x,y,b$。定义 Hilbert 距离

$$
d_\Omega(x,y)=\frac12\log\frac{|a-y||b-x|}{|a-x||b-y|},\qquad
d_\Omega(x,x)=0.
\tag{42.1}
$$

其中长度取任意 Euclidean 范数在线性坐标中的距离；同一直线上的四段共享相同的尺度因子，故所得比值与 Euclidean 长度单位无关。这个约定与[第十一章的 Klein 圆盘](11_cross_ratio_and_the_klein_disk.md)相同。交换 $x,y$ 时必须同时交换两端点；代入即得到对称性。若 $x\ne y$，分子中的两段分别比对应分母段长，故距离严格为正。

在射影空间中，如果一个射影变换把此凸域送到另一个有界开凸域，则它把弦及其两个端点送到对应弦及其端点。由于两域均有界，它们在各自仿射坐标中的闭包也是射影闭包；端点不会消失在目标仿射无穷远处。由[第三章的交比不变性](03_cross_ratio_and_projective_invariance.md)，式 (42.1) 的正值不变（目标直线若换向，同时交换两端）。因此任意这类射影变换限制为 Hilbert 等距映射。这里没有声称所有 Hilbert 等距映射一定由射影变换给出。

## 42.2 每个距离都是两组支撑比值的极大值

定义仿射函数族

$$
\mathcal L_K=\{\ell:\mathbb R^n\to\mathbb R:\
\ell\text{ 为仿射函数},\ \ell\ge0\text{ 于 }K,\ \ell\not\equiv0\}.
$$

每个 $\ell$ 在 $\Omega$ 内严格为正：若在内点为零，则一个以该点为中心的小球均应非负，仿射函数的线性部分只能为零，进而 $\ell\equiv0$，矛盾。常值正函数也属于此族。

还需要知道边界点 $a\in\partial K$ 可找到某个 $\ell\in\mathcal L_K$，使 $\ell(a)=0$。证明如下：取 $z_j\notin K$ 且 $z_j\to a$，在紧凸集 $K$ 上取最近点 $w_j$。因沿 $w_j$ 到任一点 $z\in K$ 的线段的一阶单边距离导数非负，得到

$$
\langle z_j-w_j,z-w_j\rangle\le0.
$$

又有 $|z_j-w_j|\le |z_j-a|$，故 $w_j\to a$。沿子列取单位方向 $v_j=(z_j-w_j)/|z_j-w_j|$ 的极限 $v$，则 $|v|=1$ 且 $\langle v,z-a\rangle\le0$ 对每个 $z\in K$ 成立。取 $\ell(z)=\langle v,a-z\rangle$ 就是所求的非零支撑函数。这个论证不要求边界光滑，也涵盖多面体的棱角。

令

$$
M(x,y)=\sup_{\ell\in\mathcal L_K}\frac{\ell(y)}{\ell(x)}.
\tag{42.2}
$$

**定理 42.1（支撑比值表示）。** 若 $a,x,y,b$ 顺序如上，则

$$
M(x,y)=\frac{|a-y|}{|a-x|},\qquad
M(y,x)=\frac{|b-x|}{|b-y|}.
\tag{42.3}
$$

两个上确界均取得。特别地，

$$
\boxed{d_\Omega(x,y)=\frac12\log\bigl(M(x,y)M(y,x)\bigr).}
\tag{42.4}
$$

**证明。** 写 $x=(1-t)a+ty$，其中 $t=|a-x|/|a-y|\in(0,1)$。由于 $\ell(a)\ge0$，有 $\ell(x)\ge t\ell(y)$，所以 $\ell(y)/\ell(x)\le1/t$。支撑于 $a$ 的函数使等号成立。这同时给出一个等号判据：一个 $\ell$ 取得此极大值，当且仅当 $\ell(a)=0$，因为 $1-t>0$。反向用 $y$ 在线段 $xb$ 上作相同论证。若 $x=y$，两极大值均为一，(42.4) 仍成立。$\square$

在任意三个点 $x,y,z\in\Omega$ 上，对每个 $\ell$ 有

$$
\frac{\ell(z)}{\ell(x)}=\frac{\ell(y)}{\ell(x)}\frac{\ell(z)}{\ell(y)}
\le M(x,y)M(y,z).
$$

故 $M(x,z)\le M(x,y)M(y,z)$，反向也成立。将两不等式相乘后取对数、除二，得到

$$
d_\Omega(x,z)\le d_\Omega(x,y)+d_\Omega(y,z).
\tag{42.5}
$$

此为 Hilbert 距离的三角不等式。只比较一条弦时，交比的乘法结构已经显现；支撑函数族使不同弦可以通过同一套比值相接，因而真正控制了二维及更高维的三角形。

## 42.3 每条弦都是一条完整测地线

固定一条穿过 $\Omega$ 的直线，交区间端点为 $a,b$。以弦上的仿射坐标 $s=|a-x|/|a-b|\in(0,1)$ 表示点 $x$。式 (42.1) 化为

$$
d_\Omega(s,t)=|\eta(s)-\eta(t)|,\qquad
\eta(s)=\frac12\log\frac{s}{1-s}.
\tag{42.6}
$$

函数 $\eta$ 严格递增，端点极限分别为负无穷与正无穷，故为从 $(0,1)$ 到整条实线的光滑微分同胚。沿弦以 $\eta$ 参数化便是等距的完整测地线。因此任意两内点之间至少存在一条测地线段，而无须先假设边界有曲率或严格凸性。对按顺序排列在一条弦上的三个点，(42.5) 取等号。

若 $\Omega$ 严格凸，即其闭包的边界不含非平凡线段，则这也是唯一的测地线段。为了严格证明，考虑不同的 $x,y,z$，假设 (42.5) 取等号。由于两方向的 $M$ 不等式均为正值不等式，它们乘积取等号意味着各自取等号。取一个实现 $M(x,z)$ 的 $\ell$，则

$$
\frac{\ell(z)}{\ell(x)}
=M(x,z)=M(x,y)M(y,z).
$$

两个因子分别不超过对应的 $M$，故同一 $\ell$ 同时实现 $M(x,y)$ 与 $M(y,z)$。由 (42.3) 的等号判据，$\ell$ 在直线 $xy$ 上位于 $x$ 后方的边界点、以及直线 $yz$ 上位于 $y$ 后方的边界点都为零。$\{\ell=0\}\cap K$ 是凸集且全在边界（内点上 $\ell>0$），严格凸性迫使它至多是一个点。于是两个边界点相同，两条直线共含这个点和 $y$，因该点不等于 $y$，直线一致。由 (42.6)，三角等号再迫使 $y$ 位于 $xz$ 的普通线段内。因此严格凸域中度量测地段的每个中间点都在唯一弦段上，而其参数由 (42.6) 唯一确定。这个结论只要求严格凸，不要求边界光滑。

## 42.4 拓扑一致，边界无穷远

记 $D=\operatorname{diam}K>0$。若 $h=|x-y|$，由 (42.1) 的顺序可见 $\lvert a-y\rvert=\lvert a-x\rvert+h$，$\lvert b-x\rvert=\lvert b-y\rvert+h$。因此

$$
d_\Omega(x,y)\ge\log(1+h/D).
\tag{42.7}
$$

反过来固定 $x\in\Omega$，令 $\delta$ 为从 $x$ 到边界的 Euclidean 距离。当 $h<\delta/2$ 时有 $\lvert a-x\rvert\ge\delta$、$\lvert b-y\rvert\ge\delta-h>\delta/2$，由同一公式得 $d_\Omega(x,y)\le\log(1+2h/\delta)$。二者说明 Hilbert 度量诱导原 Euclidean 拓扑。

**定理 42.2（完备性与紧闭球）。** 空间 $(\Omega,d_\Omega)$ 完备，且其每个闭有界球均紧。

**证明。** 对固定内点 $x$，若 $y_j\in\Omega$ 在 Euclidean 坐标中趋于边界点 $a$，取支撑于 $a$ 的 $\ell$，有 $\ell(y_j)\to0$ 而 $\ell(x)>0$。由 (42.2) 与常函数给出的 $M(x,y_j)\ge1$，得到

$$
d_\Omega(x,y_j)\ge\frac12\log\frac{\ell(x)}{\ell(y_j)}
\longrightarrow+\infty.
\tag{42.8}
$$

因而任意有界距离序列不会 Euclidean 收敛到边界；又因 $K$ 紧，每个闭度量球内的序列都有 Euclidean 收敛子列，且极限仍在 $\Omega$，由拓扑一致性得度量收敛，并且极限留在闭球中。闭球序列紧，故紧。任一 Cauchy 序列包含在某个闭有界球内，于是存在收敛子列；Cauchy 性使整个序列收敛。$\square$

尤其 Euclidean 面积有限的凸域，在 Hilbert 度量下可以有无限直径。下一章将考察极端的边界形状：单形 Hilbert 几何实际上等距于一块赋范向量空间，多面体则能通过其各个面的对数支撑高度进入同一类范数。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 在开区间 $(0,6)$ 中，计算 $d(1,2)$、$d(2,3)$、$d(1,3)$，并验证三角等号。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 在开正方形 $(0,1)^2$ 中，取 $x=(1/4,1/2)$、$y=(3/4,1/2)$。求两方向 $M$，分别指出一个取得极大值的仿射函数。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 在开单位圆盘中，取 $x=0$ 与 $y=(1/2,0)$。找出支撑于两弦端点的显式仿射函数，计算距离，并说明为什么不是每个非负仿射函数都取得极大值。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 求开区间 $(0,1)$ 上度量 $d$ 从 $1/2$ 出发半径为 $R>0$ 的闭球的两个端点，并求 $R\to\infty$ 时两端点离边界的渐近尺度。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 设 $\Omega$ 严格凸，证明任意区间 $[0,1]$ 上以恒定距离速度连接不同 $x,z\in\Omega$ 的测地参数，在普通弦坐标 $s$ 中必满足 $\eta(s(u))=(1-u)\eta(s(x))+u\eta(s(z))$，其中 $\eta$ 为 (42.6) 的函数。

</div>

[查看本章题解](SOLUTIONS.md#第四十二章)
