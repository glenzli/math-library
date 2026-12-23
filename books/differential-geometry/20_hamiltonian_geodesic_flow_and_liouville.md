# 第二十章　让整束测地线一起走，哪种体积不变

单独一条测地线可以由起点和初速度确定。但若同时放出许多条测地线，经过一定时间后，某处的起点可能散开，方向也可能重新聚在一起。只统计基点，当然看不出这些变化怎样抵消；要同时记录位置与方向。本章先把初速度换成余切向量，把第九章的测地线方程改写成 Hamilton 方程，再将守恒量限制到单位速度壳上。这样得到的密度既能用接触形式写出，也恰是基点的黎曼体积乘上每点的单位方向球面积。

## 20.1 一张不用选度量就能写下的一形式

设 $M$ 是 $n\ge2$ 维光滑流形，$\pi:T^*M\to M$ 是余切丛投影。对余切丛上的点 $(x,p)$ 以及它的一个切向量 $\zeta$，定义
$$
\lambda_{(x,p)}(\zeta)=p(d\pi_{(x,p)}\zeta).
$$
这称为余切丛的**典范一形式**。这个定义只用到余切向量作用在切向量上，不用先选内积。若基点坐标记为 $x^i$，余切分量为 $p_i$，则 $\lambda=\sum_i p_i\,dx^i$。取
$$
\Omega=-d\lambda=\sum_i dx^i\wedge dp_i .
$$
它闭，且一个向量和所有坐标方向的 $\Omega$ 配对皆零时，位置、余切两个分量都为零，所以 $\Omega$ 非退化。约定能量 $H$ 的 Hamilton 场满足 $\iota_{X_H}\Omega=dH$；换一种辛形式的符号约定时需同步改这条定义。

现在给 $M$ 选黎曼度量 $g$。用逆矩阵 $(g^{ij})$ 表示余切内积，令
$$
H(x,p)=\tfrac12 g^{ij}(x)p_i p_j.
$$
以下成对重复的坐标上下标求和；余切坐标 $p_i$ 和切分量 $v^i$ 通过 $p_i=g_{ij}v^j$ 对应。

**命题 20.1（动能的 Hamilton 流就是测地流）。** 在度量给出的切丛与余切丛识别下，$X_H$ 的积分曲线恰是测地线连同其速度。能量壳 $H=1/2$ 对应单位速度测地线。

**证明。** 将 $\iota_{X_H}\Omega=dH$ 按 $dx^i,dp_i$ 的系数展开，给
$$
\dot x^i=g^{ij}p_j,\qquad
\dot p_i=-\tfrac12(\partial_i g^{jk})p_jp_k.
$$
由 $g^{-1}g=I$ 求导得 $\partial_i g^{jk}=-g^{ja}(\partial_i g_{ab})g^{bk}$，第二式遂成为 $\dot p_i=\tfrac12(\partial_i g_{ab})\dot x^a\dot x^b$。另一方面 $p_i=g_{ij}\dot x^j$，对时间求导再用 $g^{ki}$ 消去度量矩阵，得到
$$
\ddot x^k+\tfrac12 g^{ki}
\bigl(\partial_a g_{ib}+\partial_b g_{ia}-\partial_i g_{ab}\bigr)\dot x^a\dot x^b=0.
$$
括号中的系数正是[第九章](09_geodesic_equation_in_coordinates.md)的 Levi–Civita 测地线方程。上述代数变换均可逆，所以每条测地线连同余切形式的速度也解 Hamilton 方程。最后 $X_H(H)=\Omega(X_H,X_H)=0$，故能量守恒。代入 $p_i=g_{ij}\dot x^j$ 得 $2H=g(\dot x,\dot x)$，于是壳上的速度正等于一。

## 20.2 在能量壳上用接触形式读守恒

记 $\Sigma=H^{-1}(1/2)$，将 $\lambda$ 限制到 $\Sigma$ 得一形式 $\alpha$。纤维径向场 $Z=\sum_i p_i\partial_{p_i}$ 满足 $dH(Z)=2H=1$ 在壳上，所以横截于 $\Sigma$。由 $d\lambda=\sum_i dp_i\wedge dx^i$ 得 $\iota_Z d\lambda=\lambda$，进而
$$
\iota_Z\bigl((d\lambda)^n\bigr)=n\,\lambda\wedge (d\lambda)^{n-1}.
$$
左边是全空间体积形式与横向量的收缩，限制到壳处处非零。因此 $\alpha\wedge(d\alpha)^{n-1}$ 非零，$\alpha$ 是一个**接触形式**。对接触形式，Reeb 场定义为同时满足 $\alpha(R)=1$、$\iota_Rd\alpha=0$ 的场；它唯一，因为 $d\alpha$ 限制到 $\ker\alpha$ 非退化，这也可从上述顶次形式非零读出。

**命题 20.2（单位速度与 Reeb 场）。** $X_H$ 在 $\Sigma$ 上是 $\alpha$ 的 Reeb 场；它的流保持 $\alpha$ 和密度
$$
d\mu=\frac{1}{(n-1)!}\left|\alpha\wedge(d\alpha)^{n-1}\right|.
\tag{20.1}
$$

**证明。** $X_H$ 保持 $H$，所以切于 $\Sigma$。壳上 $\alpha(X_H)=p_i g^{ij}p_j=1$；而 $\iota_{X_H}d\lambda=-dH$ 在壳的切向量上为零。由 Reeb 场的唯一性得第一句。Cartan 公式给 $\mathcal L_{X_H}\alpha=d(\alpha(X_H))+\iota_{X_H}d\alpha=0$，故流还保持 $d\alpha$ 与 (20.1)。绝对值把顶次形式看成密度，不要求先给基流形选一个全局取向。若 $M$ 紧且无边界，则 $\Sigma$ 紧，这个光滑场的流对所有时间有定义；一般流形上结论适用于流存在的时段。

## 20.3 同一个密度也可以直接按基点和方向积分

记 $SM$ 为单位切丛，用度量同构将 $\Sigma$ 与 $SM$ 识别。每个 $x$ 的单位方向球 $S_xM$ 带由内积给出的球面面积密度 $dS_x(v)$，基点体积密度写作 $d\operatorname{vol}_g(x)$。

**定理 20.3（Liouville 密度的乘积分解）。** 在单位切丛上，(20.1) 对应
$$
d\mu=d\operatorname{vol}_g(x)\,dS_x(v).
\tag{20.2}
$$

**证明。** 在给定 $x$ 取法坐标，使度量在该点为单位矩阵且一阶导数为零，再作正交坐标变换使余切单位方向为最后一个坐标方向。此时壳的切方程是 $dp_n=0$，因为 $dH=dp_n$。在壳的切空间上 $\alpha=dx^n$，且 $d\alpha=\sum_{i<n}dp_i\wedge dx^i$。将 $d\alpha$ 作 $n-1$ 次外积，只有使用全部 $n-1$ 对的项非零，而两个二形式可以交换；于是得到因子 $(n-1)!$。去掉绝对值内的排列符号，(20.1) 给出的坐标密度正是
$$
|dx^1\cdots dx^n\,dp_1\cdots dp_{n-1}|.
$$
前一份是 $x$ 处的黎曼密度，后一份就是单位方向球在所取方向的正交切坐标密度；度量识别保这两个单位球的度量。每一点和方向都可这样检验，故等式全局成立。

(20.2) 让守恒密度可直接用于几何积分；“乘积”是按基点对纤维逐个积分，而不是说单位切丛一定同胚于 $M\times S^{n-1}$。[下一章](21_santalo_formula_and_boundary_flux.md)会把同一密度改写成“入射位置、入射方向、经过时间”的乘积。

## 习题

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 设 $M$ 是欧氏单位球面，给定 $x,v$ 满足 $|x|=|v|=1$、$x\cdot v=0$。验证曲线 $\gamma(t)=x\cos t+v\sin t$ 是该初值的测地线。写出单位切丛流的显式公式，并求每条有向单位速度轨道的最小正周期。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 在标准平坦二维环面上用角度 $\theta$ 表示单位方向。写出 $\alpha$、$d\alpha$ 与 $\alpha\wedge d\alpha$，从两条 Reeb 条件核对测地流的速度和乘积分解的密度。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 用 $g_c=c^2g$ 替换 $g$，其中 $c>0$。用余切映射 $(x,p)\mapsto(x,cp)$ 比较两条能量壳，求接触形式、Reeb 时间和 Liouville 密度的缩放比例。核对基点与方向球两部分的缩放是否一致。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 对机械能 $H(x,p)=\frac12|p|_g^2+V(x)$，取能量 $E>\sup_M V$。证明这个能量壳上的 $\lambda$ 仍给接触形式，求其 Reeb 场与 $X_H$ 的比例。解释为什么两者走同一条相线，却通常不按相同的时间走。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 在带周期坐标 $x,y$ 的环面上给度量 $dx^2+a(x)^2dy^2$，其中 $a$ 是正的光滑周期函数。求 $H$，指出一个守恒的余切分量，并使用 $H=1/2$ 给出单位轨道能到达的 $x$ 位置的必要条件。若该守恒量为零，轨道如何运动？

</div>

[查看本章题解](SOLUTIONS.md#第二十章)
