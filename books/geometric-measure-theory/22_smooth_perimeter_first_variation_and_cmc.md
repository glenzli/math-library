# 第二十二章　周长的第一变分与常平均曲率

上一章比较了所有给定体积的集合，得出球有最小周长。这一章改问一个局部问题：把一片光滑边界轻推一下，周长和体积各改变多少？第一变分会得到平均曲率，但必须分清“体积的一阶导数为零”和“沿整条路径体积保持不变”。先从面积矩阵证明变分式，再构造实际保体积的路径，便能说明常平均曲率恰是光滑驻点条件，却还不保证极小。

## 22.1　同一个速度有两种读数

令 $E\subset\mathbb R^d$（$d\ge2$）为有非空紧光滑嵌入边界的有界开集，不要求连通。在边界的光滑局部坐标中，$E$ 占边界的一侧。写 $\Sigma=\partial E$，$dA$ 为 $\Sigma$ 的诱导面积测度，$\nu$ 为外单位法向。第十四章的分布周长在这个情形正好等于 $\int_\Sigma1\,dA$：散度定理给上界；把 $\nu$ 在管状邻域内延拓成长度至多一的场并截断，给出相反不等式。记周长为 $P(E)$，体积为 $V(E)$。本章取形算子为 $B=d\nu|_{T\Sigma}$，并取
$$
H=\operatorname{tr}B=\operatorname{div}_\Sigma\nu .
$$
因此半径 $R$ 的球面，外法向下的 $H$ 是 $(d-1)/R$，没有再除以维数，也不采用形算子带负号的约定。

给紧支光滑向量场 $X$，设 $\Phi_t$ 为其流，$E_t=\Phi_t(E)$，$f=X\cdot\nu$ 为边界上的法向速度。则
$$
\left.\frac{d}{dt}V(E_t)\right|_{0}=\int_\Sigma f\,dA,\qquad
\left.\frac{d}{dt}P(E_t)\right|_{0}=\int_\Sigma H f\,dA .
\tag{22.1}
$$

**证明。** 对体积，变换积分域得到 $\int_E\det D\Phi_t$，在零点的导数是 $\int_E\operatorname{div}X$，再用散度定理得到第一式。对面积，在每个点取一组切正交基 $e_1,\ldots,e_{d-1}$。施加 $D\Phi_t$ 后的 Gram 矩阵在零点为恒等，面积倍率是它行列式的平方根；其导数正是
$$
\frac12\sum_{i=1}^{d-1}
       \big(\langle D_{e_i}X,e_i\rangle+\langle e_i,D_{e_i}X\rangle\big)
=\operatorname{div}_\Sigma X .
$$
有限坐标覆盖和紧性允许对面积积分逐项求导。沿边界分解 $X=X^\top+f\nu$，则 $\operatorname{div}_\Sigma(f\nu)=fH$，因为 $e_i(f)\nu$ 和 $e_i$ 正交。闭曲面上的切向散度积分为零，故得到第二式。$\square$

切向速度未必让每个面元的面积读数不变，但在闭边界上它的总贡献是散度积分，恰为零。式 (22.1) 只由零时速度决定，也适用于给定速度的其他光滑变化族，不要求它们全程是同一个自治流。

## 22.2　怎样把允许的速度补成定体积路径

**定理 22.1。** 对上述光滑 $E$，所有保持体积的光滑变化在 $t=0$ 的周长导数均为零，当且仅当 $H$ 在整个 $\Sigma$ 上是同一个常数。尤其当边界有多个连通分支而只固定总体积时，每个分支分别是常数仍不够：这些常数必须相等。

**证明。** 若 $H\equiv H_0$，由 (22.1)，保持体积的路径周长导数为 $H_0$ 乘体积导数，故为零。

反向的关键是每个满足 $\int_\Sigma f\,dA=0$ 的光滑 $f$ 都能实现成精确保体积的法向速度。由紧光滑边界的管状邻域，$p+s\nu(p)$ 在足够小的双侧距离内给出坐标。把边界改成法向高度 $t f(p)+b$ 的图，记新开集为 $E_{t,b}$。这是光滑的两参数变化：在管状坐标中可将 $s$ 换成 $s+\chi(s)(t f(p)+b)$，其中 $\chi=1$ 在零附近、在较远处为零。参数足够小时，对 $s$ 的导数为正，所以该变换向内外光滑拼到恒等。设 $G(t,b)=V(E_{t,b})$。由第一变分，$\partial_bG(0,0)=P(E)>0$、$\partial_tG(0,0)=\int f=0$。隐函数定理给出 $b(0)=0$、$G(t,b(t))=V(E)$，并得 $b'(0)=0$。因此修正只从高于一阶的项开始，不改法向速度 $f$。

于是驻点条件使 $\int_\Sigma H f\,dA=0$ 对每个均值为零的光滑 $f$ 成立。令 $\overline H=P(E)^{-1}\int_\Sigma H\,dA$，取 $f=H-\overline H$（或对正则性较低的边界用光滑逼近）；便有 $\int_\Sigma(H-\overline H)^2\,dA=0$。连续性进一步给出各点相等。$\square$

若两个不同半径的球互不相交，可同时从一个分量挪体积到另一个。它们各自是常平均曲率曲面，但整体并非定总体积的驻点。若半径改为相同，第一变分已无法辨认这种体积转移；周长仍能减小，下一章会说明是第二变分检测到了这个方向。

## 22.3　权函数改变的是边界上的哪一项

给光滑正密度 $\rho$，定义 $V_\rho(E)=\int_E\rho\,dx$、$P_\rho(E)=\int_\Sigma\rho\,dA$，这里体积与周长用的是**同一**密度。仍沿 $\Phi_t$ 求导。体积分里出现 $\operatorname{div}(\rho X)$，所以
$$
V_\rho'(0)=\int_\Sigma\rho f\,dA .
$$
周长积分中已有面积倍率，还要加上移动取点时的 $X\cdot\nabla\rho$。其切向部分与 $\rho\operatorname{div}_\Sigma X^\top$ 合在一起，是 $\operatorname{div}_\Sigma(\rho X^\top)$；积分为零。留下
$$
P_\rho'(0)=\int_\Sigma(\rho H+\partial_\nu\rho)f\,dA
=\int_\Sigma \rho\big(H+\partial_\nu\log\rho\big)f\,dA.
\tag{22.2}
$$
把定理 22.1 的隐函数证明中的 $V$ 换成 $V_\rho$，常量方向的体积导数是 $\int_\Sigma\rho>0$，便得到带权版本：保持带权体积的周长驻点恰满足 $H+\partial_\nu\log\rho$ 为同一常数。对正密度，用其加权平均代替普通平均，平方积分为零仍推出逐点等式。这只是一阶驻点结论，不是任何密度下的极小解分类。变分中多出的密度导数也可参看 [Morgan 的原作者笔记：面积与体积密度的变分](https://sites.williams.edu/Morgan/2010/06/22/variation-formulae-for-perimeter-and-volume-densities/)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 在 $\mathbb R^3$ 把半径 $R$ 的球作法向速度为一的膨胀。用显式体积、面积求两种导数，再用 (22.1) 核对 $H$ 的符号与倍数。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 两个互不相交的球半径为 $R_1<R_2$。令第一球的 $R_1^d$ 减少 $t$、第二球的 $R_2^d$ 增加 $t$，保持中心不动。证明总体积严格不变，并算出周长在 $t=0$ 的导数及符号。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 令 $\rho(x)=e^{-c|x|^2}$，$c>0$。判断同样半径 $R$ 的球，球心在原点和球心不在原点时，是否都是定带权体积的周长驻点。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 用一个在 $\overline E$ 邻域等于 $X(x)=x$ 的紧支场证明 $\int_\Sigma x\cdot\nu\,dA=dV(E)$ 与 $\int_\Sigma H(x\cdot\nu)\,dA=(d-1)P(E)$。若 $H$ 恒定，求这个常数。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 用两个等半径球的体积转移路径构造一个严格定总体积、周长一阶导数为零且周长确实下降的例子。说明为什么这不是对定理 22.1 的反例。

</div>
