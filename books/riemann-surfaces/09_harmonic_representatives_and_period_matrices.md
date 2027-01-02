# 第九章　调和代表、全纯微分维数与周期矩阵

上一章可以先指定每条基环路上的实积分，再造一条光滑闭形式实现这些读数。但造出的形式可能集中在若干条窄环带内，远不是最自然的分布。要把它变得平顺，能做的改动是加减一个全局函数的微分；这样不会改变任何闭路读数。我们用能量在同一组周期的代表中选出唯一的最优者。二维里这个最优条件正好和 Cauchy–Riemann 方程接上，于是能从实周期的 $2g$ 个自由度，真正得到 $g$ 维的全纯微分空间，而不是停在上一章的维数上界。

## 9.1 共形坐标下的 Hodge 星算子与能量

选一个与复结构相容的光滑黎曼度量 $g_X$。存在性可由分片单位把各个复坐标里的欧氏度量加权粘合：换复坐标时，它们在同一点相差正因子，所以加权和仍与复结构相容。写
$$
g_X=\varrho(z)(\mathrm dx^2+\mathrm dy^2),\qquad
\mathrm dV=\varrho(z)\,\mathrm dx\wedge\mathrm dy,\qquad z=x+iy .
$$
对实一形式定义 Hodge 星号 $\star$，使 $\eta\wedge\star\theta=\langle\eta,\theta\rangle_{g_X}\mathrm dV$。由局部公式，
$$
\star\,\mathrm dx=\mathrm dy,\qquad \star\,\mathrm dy=-\mathrm dx .
\tag{9.1}
$$
共形因子在余切内积中除一次，在体积中乘一次，恰好消去。故在一形式上的 $\star$ 与所选共形度量无关。在二形式上，规定 $\star\mathrm dV=1$，定义一形式的余微分 $\delta\eta=-\star\,\mathrm d\star\eta$。

**命题 9.1（余微分的分部积分）。** 对光滑实函数 $u$ 与实一形式 $\eta$，有
$$
\int_X\langle\mathrm du,\eta\rangle_{g_X}\,\mathrm dV=\int_X u\,\delta\eta\,\mathrm dV.
\tag{9.2}
$$
因此 $\int_X\delta\eta\,\mathrm dV=0$；对函数，$\delta\mathrm du$ 的局部表达式是 $-\varrho^{-1}(u_{xx}+u_{yy})$。

**证明。** 左侧为 $\int_X\mathrm du\wedge\star\eta$。用 $\mathrm d(u\star\eta)=\mathrm du\wedge\star\eta+u\,\mathrm d\star\eta$，并利用闭曲面上全微分积分为零，左侧变为 $-\int_Xu\,\mathrm d\star\eta$，即右边。取 $u=1$ 给积分为零。最后由 (9.1)，$\star\mathrm du=u_x\,\mathrm dy-u_y\,\mathrm dx$，求外微分后除以体积密度 $\varrho$ 再取负，得到局部 Laplace 表达式，与非负的 $\delta\mathrm d$ 号数相符。

称实一形式 $\eta$ **调和**，若 $\mathrm d\eta=0$、$\mathrm d\star\eta=0$。第二条等价于 $\delta\eta=0$。由 (9.1)，这组条件不依赖共形度量的局部因子。以下只需要一形式的这个定义，不预设任意次数的 Hodge 分解定理。

## 9.2 标量 Poisson 方程与调和代表

**定理 9.2（实周期的调和代表）。** 任一光滑实闭一形式 $\eta$ 与唯一实调和一形式 $\eta_{\rm h}$ 有相同周期。两者相差一个全局光滑函数的微分，$\eta_{\rm h}$ 是该实周期类中能量 $\int_X|\eta|_{g_X}^2\mathrm dV$ 的唯一极小者。

**证明。** 先令 $f=-\delta\eta$，由 (9.2) 其积分为零。调用《谱几何》第十一章的闭流形标量 Poisson 可解性：对于平均为零的 $L^2$ 右端，存在唯一平均为零的 $u\in H^1$ 使
$$
\int_X\langle\mathrm du,\mathrm dv\rangle_{g_X}\mathrm dV
=\int_X f v\,\mathrm dV\qquad(v\in H^1(X)).
\tag{9.3}
$$
它由正 Laplace 模态除以其本征值构造；零模态正由右端平均为零排除。这里还要说明弱解实际是光滑的，不把这一步混同于 $H^1$ 存在。

在任意复坐标圆盘中，由共形因子在左侧抵消，(9.3) 是分布方程 $-\Delta_{\mathbb R^2}u=\varrho f$。在更小的圆盘上取等于一的光滑截断，将 $\varrho f$ 变成全平面上的光滑紧支撑函数，再与基本解 $-(2\pi)^{-1}\log|z|$ 卷积，构造在小圆盘满足同一方程的光滑函数 $u_*$。基本解公式可在去掉半径 $r$ 小圆盘后分部积分验证：小圆的法向导数积分给单位质量，而带 $r\log r$ 的项趋零。卷积的导数可转移到光滑紧支撑的右端，故 $u_*$ 光滑。

现在 $u-u_*$ 在小圆盘内分布调和。将它用光滑近似恒等核平滑，所得函数在内部更小的圆盘上经典调和。固定一个足够小的光滑径向平均核；由调和函数的圆周平均性质，每个平滑后的函数在更小圆盘等于与这个**固定**径向核的卷积。让原平滑尺度趋零，在分布意义下得到 $u-u_*$ 本身也等于与固定光滑核的卷积，故在该内圆光滑。这一论证可在任一点做，故 $u$ 全局光滑。

令 $\eta_{\rm h}=\eta+\mathrm du$。它闭、周期不变，且 $\delta\eta_{\rm h}=\delta\eta+f=0$，故调和。任取另一个具有相同周期的闭形式，由命题 8.1 可写成 $\eta_{\rm h}+\mathrm dw$。由 (9.2) 和 $\delta\eta_{\rm h}=0$，其能量为
$$
\|\eta_{\rm h}+\mathrm dw\|_2^2
=\|\eta_{\rm h}\|_2^2+\|\mathrm dw\|_2^2.
$$
所以 $\eta_{\rm h}$ 唯一极小；若另一个代表也调和，把二者相减得到 $\mathrm dw$ 余闭，再用 (9.2) 得 $\|\mathrm dw\|_2^2=0$，二者相同。

## 9.3 实调和形式与全纯微分

**定理 9.3（全纯一微分的维数）。** 任一实调和一形式 $\eta$ 都唯一给出以它为实部的全纯一微分
$$
\omega=\eta+i\star\eta .
\tag{9.4}
$$
反过来，全纯一微分的实部必调和。因此紧连通亏格 $g$ 的黎曼曲面上的全纯一微分空间，复维数恰为 $g$。

**证明。** 在局部把 $\eta=a\,\mathrm dx+b\,\mathrm dy$，则 $\star\eta=-b\,\mathrm dx+a\,\mathrm dy$。式 (9.4) 写为 $(a-ib)\,\mathrm dz$。闭与余闭分别给
$$
b_x-a_y=0,\qquad a_x+b_y=0 .
$$
这恰是 $a-ib$ 的 Cauchy–Riemann 方程，故 (9.4) 全纯。反向，任一 $f\,\mathrm dz$ 的实部给出同样的实系数 $a,b$，全纯条件确保两条方程，且由实部唯一恢复整个 $f\,\mathrm dz$。这些关系由 $\star$ 与复坐标兼容，故不依赖所选坐标。命题 8.3 和定理 9.2 给出实调和形式在周期坐标下的实维数 $2g$；取实部是从全纯一微分空间到该空间的实线性同构，所以其复维数为 $g$。这也完成了推论 8.4 中维数上界的反向。

这里还有一个能量换算。对 $\omega=\eta+i\star\eta$，用一形式楔积反对称性，
$$
\frac i2\,\omega\wedge\overline\omega=\eta\wedge\star\eta .
\tag{9.5}
$$
因此上一章的正性积分，正是这个实部的调和能量。

## 9.4 归一周期矩阵的对称性与正定性

**命题 9.4（归一基、对称性与正定性）。** 若 $g\ge1$，存在唯一一组全纯微分基 $\omega_1,\ldots,\omega_g$，使
$$
\int_{a_i}\omega_j=\delta_{ij}.
$$
定义 $\Pi_{ij}=\int_{b_i}\omega_j$（行标记环路，列标记微分）。则 $\Pi^{\mathsf T}=\Pi$，而矩阵 $\operatorname{Im}\Pi$ 为实对称正定矩阵。

**证明。** 把全纯一微分送到 $A$ 周期向量的线性映射，由推论 8.4 单射；定义域和陪域现在均为复维数 $g$，故它是同构。以标准基为目标取逆，得到唯一的归一微分基。对 $\omega_j,\omega_k$ 用 (8.3)，得 $\Pi_{jk}-\Pi_{kj}=0$。再对 $\omega=\sum_jv_j\omega_j$，它的 $A$ 向量是 $v$，$B$ 向量是 $\Pi v$。由 (8.4)，对任何 $v\ne0$，
$$
0<\operatorname{Im}(\overline v^{\mathsf T}\Pi v)
=\overline v^{\mathsf T}(\operatorname{Im}\Pi)v.
$$
最后一步使用 $\operatorname{Re}\Pi,\operatorname{Im}\Pi$ 都是实对称矩阵，因此它们的复二次配对为实。取实向量即给所求实对称正定性。

**例 9.5（复环面是标量情形）。** 在 $\mathbb C/(\mathbb Z+\tau\mathbb Z)$ 上，用 $1$ 和 $\tau$ 的绕行作为基。第七章证明全纯微分由 $\mathrm dz$ 生成，且它的 $A$ 周期恰是 $1$，所以归一基就是 $\mathrm dz$，周期矩阵为 $[\tau]$。要求虚部为正就是熟悉的上半平面条件。换基虽会改变这个数，但不允许把它当作在同一有向交叉结构下任填的复数；一般亏格也如此，本章只证明必要的对称性与正性，不声称每个对称、虚部正定的矩阵都来自某个曲面。

关于实调和形式和周期矩阵，可对照 [Rainer 的黎曼曲面讲义第 18 节](https://www.mat.univie.ac.at/~armin/lect/Riemann_surfaces.pdf) 与 [Schlag 的黎曼曲面讲义](https://www.math.purdue.edu/~eremenko/Pdf/schlag.pdf)。本章用的是标量 Poisson 和局部共形坐标，没有把一般流形上的高阶 Hodge 理论作为前提。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 在一个复坐标盘内、任意共形因子下，检查 $\eta=y\,\mathrm dx+x\,\mathrm dy$ 是否调和，写出 $\eta+i\star\eta$。再对 $\theta=x\,\mathrm dx+y\,\mathrm dy$ 做同样的检查，说明“恰当”在局部是否足以推出“调和”。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 在 $\mathbb C/(\mathbb Z+\tau\mathbb Z)$ 上写 $z=s+\tau t$。给定实 $A,B$ 周期，求唯一实调和代表在 $\mathrm dx,\mathrm dy$ 中的表达式并计算能量。取 $\tau=1/2+2i$、$A=2,B=3$ 给具体值，解释任意共形因子都不改变这个读数。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 对矩形复环面 $\tau=ia$（$a>0$），取一个实调和形式 $\eta$，以及 $u(s,t)=\sin(2\pi s)+\cos(2\pi t)$。求 $\eta+\mathrm du$ 与 $\eta$ 的能量之差。为什么不需要知道 $\eta$ 的两个周期数值？

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 在亏格一上取归一全纯微分的周期为 $(1,\tau)$。若有向同调基换成 $a'=m a+n b,\ b'=p a+q b$，其中整数 $m,n,p,q$ 满足 $mq-np=1$，求新归一微分的 $b'$ 周期，推导其虚部与 $\operatorname{Im}\tau$ 的关系，并核对交换为 $(b,-a)$ 的情形。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 设一个已给定的归一周期矩阵为 $\Pi=P+iQ$，$P,Q$ 为实对称且 $Q$ 正定。给定实周期向量 $(A,B)$，求使 $\operatorname{Re}(\sum_jv_j\omega_j)$ 具有这些周期的复系数向量 $v$，并将该实调和形式的能量写成 $P,Q,A,B$ 的公式。对
$$
P=\begin{pmatrix}0&1/2\\1/2&1\end{pmatrix},\quad
Q=\begin{pmatrix}2&1\\1&2\end{pmatrix},\quad A=(1,0)^{\mathsf T},\quad B=(0,1)^{\mathsf T}
$$
算出这一代数读数；不要求验证所给矩阵是否来自某张曲面。

</div>
