# 第二章　同一角模怎样在两个圆之间传递

若把内圆的电势给成一条正弦，外圆也可能承担同频率的电荷。由于两圆同心，角频率不会串到别的模式里，但同一个频率在两条边之间确实耦合。本章求出环内外法向导数对两端电势的矩阵，再接上圆盘和外部的调和解，得到真实的两边界单层矩量方程，并用它核对截断近似的能量误差。

## 2.1　环域内从两端电势读出外法向导数

沿用[第一章](01_annular_mean_potential_and_flux.md)的 $t\in[0,\mu]$ 与角坐标。先去掉已处理的平均分支，记 $\widehat f(m)=\overline{f(\theta)e^{-im\theta}}$。对一个 $m\ne0$，设 $n=|m|$，记 $G_a=\widehat{g_a}(m)$、$G_b=\widehat{g_b}(m)$。由 (1.1)，角模的竖直系数 $U_m(t)$ 满足 $U_m''-n^2U_m=0$。把两个端点值插入，得到

$$
U_m(t)=G_a\frac{\sinh(n(\mu-t))}{\sinh(n\mu)}
+G_b\frac{\sinh(nt)}{\sinh(n\mu)}.
\tag{2.1}
$$

令 $\mathbf G_m=(G_a,G_b)^{\mathsf T}$。由第一章的两个外法向符号，$\mathbf J_m=(-U_m'(0),U_m'(\mu))^{\mathsf T}$。从 (2.1) 求导，

$$
\mathbf J_m=D_n^{\mathrm{ann}}\mathbf G_m,\qquad
D_n^{\mathrm{ann}}=n\begin{pmatrix}
\coth(n\mu)&-\operatorname{csch}(n\mu)\\
-\operatorname{csch}(n\mu)&\coth(n\mu)
\end{pmatrix},
\tag{2.2}
$$

其中 $\operatorname{csch}x=1/\sinh x$。这是按角度密度表示的环内 Dirichlet-to-Neumann 映射，也就是把电势迹变成环域两端的外法向势导数。对同向和反向端点向量 $(1,1)^{\mathsf T}$、$(1,-1)^{\mathsf T}$，(2.2) 的特征值分别为 $n\tanh(n\mu/2)$ 和 $n\coth(n\mu/2)$。

## 2.2　接上内圆盘和外部，得到双端矩量矩阵

**定理 2.1（同心圆的非零模单层矩阵）。** 令 $\rho=a/b=e^{-\mu}$，记 $\mathbf Q_m=(\widehat q_a(m),\widehat q_b(m))^{\mathsf T}$ 为角电荷的两个系数。假定环域以外也调和，内圆盘的解在原点有界且外部非零模向远处衰减。则

$$
\mathbf G_m=S_n\mathbf Q_m,\qquad
S_n=\frac1{2n}
\begin{pmatrix}1&\rho^n\\ \rho^n&1\end{pmatrix}.
\tag{2.3}
$$

因此同向、反向电荷向量给出的电势乘子分别是 $(1+\rho^n)/(2n)$ 与 $(1-\rho^n)/(2n)$，对 $a<b$ 都严格为正。

**证明。** 在 $t<0$ 的内圆盘，角模有界的延拓为 $G_a e^{nt}$。在 $t>\mu$ 的外部，衰减的延拓为 $G_b e^{-n(t-\mu)}$。由 (1.5)，两圆角电荷各取其径向导数的内侧减外侧；换成 $t$ 导数后得到

$$
\mathbf Q_m=(D_n^{\mathrm{ann}}+nI)\mathbf G_m.
$$

记 $w=e^{-n\mu}=\rho^n$。有 $\coth(n\mu)=(1+w^2)/(1-w^2)$、$\operatorname{csch}(n\mu)=2w/(1-w^2)$，所以

$$
D_n^{\mathrm{ann}}+nI=\frac{2n}{1-w^2}
\begin{pmatrix}1&-w\\-w&1\end{pmatrix}.
$$

求逆便得到 (2.3)。代入同向、反向向量即得两个正特征值。$\square$

这个计算用的是角密度 $q_R=R\sigma_R$，因此从一圆送到另一圆的两项在矩阵中互为转置。若输入用弧密度，两列还要分别乘上 $a,b$。

## 2.3　两个边界上的 Fourier 矩量与能量

对每个非零角模，环内的能量积分 $\int_0^\mu(|U_m'|^2+n^2|U_m|^2)\,dt$ 可把被积式写成 $\operatorname{Re}(\overline{U_m}U_m')'$，从而等于 $\mathbf G_m^*D_n^{\mathrm{ann}}\mathbf G_m$。圆盘内与外部的指数解各再给 $n|G_a|^2$ 与 $n|G_b|^2$，所以整平面中这个模式的能量为

$$
\mathbf G_m^*(D_n^{\mathrm{ann}}+nI)\mathbf G_m
=\mathbf Q_m^*S_n\mathbf Q_m .
\tag{2.4}
$$

$*$ 表示共轭转置。对有限组模式取和，得到对应电荷对的能量范数 $\|\mathbf q\|_S^2=\sum_{m\ne0}\mathbf Q_m^*S_{|m|}\mathbf Q_m$，其完备空间可由右边的平方可和条件定义。由于 $0<\rho<1$，它与权 $1/(2|m|)$ 的双边界平方和等价，两个比较常数分别是 $1-\rho$ 与 $1+\rho$。

实际的有限 Fourier 矩量方程在两个圆上分别检验 $0<|m|\le N$ 的迹系数，并限制电荷为同一组 Fourier 模式。于是每个保留模式按 (2.3) 求解，得到的 $\mathbf q_N$ 恰好是全解的截断。对具有有限能量的解，

$$
\|\mathbf q-\mathbf q_N\|_S^2
=\sum_{|m|>N}\mathbf Q_m^*S_{|m|}\mathbf Q_m .
\tag{2.5}
$$

如果换成任何只含保留模式的电荷对，尾项仍一样，还会在保留模式中加上非负能量。因此 $\mathbf q_N$ 在这些有限 Fourier 电荷对中具有最小能量误差。块的特征值严格为正，但它们的比例可以很大；[第三章](03_thin_annulus_limits_and_bandwidth.md)刻画两个圆靠近时的变化。

## 习题

<div data-mb-exercise="annular-dtn-and-charge-for-one-cosine">

**2.1　内圆放一个余弦，外圆迹取零。** 取 $a=1,b=2$，$g_a=\cos\theta,\ g_b=0$。分别求两端的环域外通量密度 $j_a,j_b$ 和两个圆的角电荷密度 $q_a,q_b$。

</div>

<div data-mb-exercise="opposite-charge-mode-energy">

**2.2　一对反向角电荷的迹与能量。** 取 $a=1,b=2$，$q_a=4\cos(2\theta)$、$q_b=-4\cos(2\theta)$。用 (2.3) 求两端电势，用 (2.4) 求归一化总能量。

</div>

<div data-mb-exercise="matching-endpoints-annular-and-total-energy">

**2.3　同向端点迹时的环内和全平面能量。** 对单个复模式 $e^{im\theta}$，设两端迹系数都是 $G$。求环内能量及三个区域加在一起的能量，并比较两项的来源。

</div>

<div data-mb-exercise="two-mode-galerkin-energy-error">

**2.4　删去一个反向模式，误差是多少。** 取 $a=1,b=2$，$g_a=\cos\theta+\cos(2\theta)$、$g_b=\cos\theta-\cos(2\theta)$。求精确电荷对与只保留 $|m|\le1$ 的电荷对，再求能量误差平方。

</div>

<div data-mb-exercise="same-sign-annular-neumann-mode">

**2.5　从环域外通量倒求边界电势。** 取 $a=1,b=2$，给定 $j_a=j_b=\cos\theta$。零平均的两个边界电势分别是什么？说明这组数据也满足第一章的平均通量条件。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
