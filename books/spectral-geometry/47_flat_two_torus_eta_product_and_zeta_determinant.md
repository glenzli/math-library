# 第四十七章　二维平直环面的谱行列式，为什么能化成一个指数收敛的复乘积

上一章的 Epstein 函数给出了任意维平直环面的 ζ 正规化行列式及其尺度律。但是实积分公式还不直接揭示二维环面的形状参数怎样进入行列式。本章选取复平面的两个周期，把其中一个格坐标作一维 Poisson 求和，再将余项化成可逐项求导的指数收敛级数。最终所得乘积就是 Dedekind eta 函数的绝对值四次方，并且可以准确追溯面积因子、常数项以及每一项的来源。

## 47.1 复形状参数与正谱 ζ 函数

任取 $\tau=x+iy$，$y>0$，在复平面取格 $L_\tau=\mathbb Z+\tau\mathbb Z$，商环面 $T_\tau=\mathbb C/L_\tau$ 使用 Euclidean 度量，面积为 $y$。其格基矩阵为 $\begin{pmatrix}1&x\\0&y\end{pmatrix}$，故对偶格频率向量为 $(m,(n-mx)/y)$，其中 $m,n\in\mathbb Z$。按第 43、46 章的非负 Laplace 约定，谱值为

$$
\lambda_{m,n}=\frac{4\pi^2}{y^2}\bigl((n-mx)^2+m^2y^2\bigr).
$$

排除零模，对 $\operatorname{Re}s>1$ 有绝对收敛的谱 ζ 函数

$$
Z_\tau(s)=\left(\frac y{2\pi}\right)^{2s}
\sum_{(m,n)\ne(0,0)}
\bigl((n-mx)^2+m^2y^2\bigr)^{-s}.
\tag{47.1}
$$

由上一章已知其亚纯延拓存在，在 $s=0$ 全纯且 $Z_\tau(0)=-1$。下面另行求 $Z_\tau'(0)$ 的显式表达。

## 47.2 对其中一个格坐标进行一维 Poisson 求和

分离 $m=0$ 的项，其贡献为

$$
Z_0(s)=2(y/2\pi)^{2s}\zeta_R(2s).
$$

这里 $\zeta_R$ 表示 Riemann ζ 函数。使用它的经典特殊值 $\zeta_R(0)=-1/2,\ \zeta_R'(0)=-\frac12\log(2\pi),\ \zeta_R(-1)=-1/12$ 作为已知的一维 ζ 函数结论。对每个固定 $m\ne0$，用 Gamma 积分

$$
((n-mx)^2+m^2y^2)^{-s}
=\Gamma(s)^{-1}\int_0^\infty
t^{s-1}e^{-t((n-mx)^2+m^2y^2)}\,dt
$$

和一维 Gaussian 的 Poisson 公式

$$
\sum_{n\in\mathbb Z}e^{-t(n-mx)^2}
=\sqrt{\pi/t}\sum_{k\in\mathbb Z} e^{-\pi^2k^2/t}e^{-2\pi i kmx}
$$

得到展开。这里第一式在 $\operatorname{Re}s>0$ 对固定项成立；对原和的交换在 $\operatorname{Re}s>1$ 由绝对收敛支持。取 Poisson 和中的 $k=0$ 部分，其 $m$ 总和为

$$
Z_1(s)=\left(\frac y{2\pi}\right)^{2s}
\frac{2\sqrt\pi\,\Gamma(s-1/2)}{\Gamma(s)}
y^{1-2s}\zeta_R(2s-1).
\tag{47.2}
$$

其余 $m,k$ 均非零，余项为

$$
Z_2(s)=\left(\frac y{2\pi}\right)^{2s}
\frac{\sqrt\pi}{\Gamma(s)}
\sum_{m\ne0,\,k\ne0}e^{-2\pi i kmx}
\int_0^\infty t^{s-3/2}e^{-(my)^2t-\pi^2k^2/t}dt .
\tag{47.3}
$$

这部分是计算中最需要注意的级数：虽然原谱和在零点不收敛，但 (47.3) 中去掉因子 $1/\Gamma(s)$ 后的积分和在任意有界 $s$ 邻域都正常收敛。确实，

$$
e^{-(my)^2t-\pi^2k^2/t}
\le e^{-\pi |mk|y} e^{-y^2t/2-\pi^2/(2t)}.
\tag{47.4}
$$

因为指数的一半按算术几何平均界给 $e^{-\pi |mk|y}$，另一半利用 $|m|,|k|\ge1$。最后的积分因子在零和无穷处均指数衰减；$e^{-\pi|mk|y}$ 对两个非零整数的总和有限（$mk\ge(m+k)/2$ 对正整数成立），故积分与和的正常收敛可由 Weierstrass 判别法得到。任意有限次 $s$ 导数只增对数因子，不破坏一致可积支配。因此 (47.3) 的相应积分和为整函数，而前因子亦为整函数。结合 (47.2) 和 $Z_0$ 的亚纯表达，原等式 $Z_\tau=Z_0+Z_1+Z_2$ 从初始半平面按解析延拓唯一性延伸到零点邻域。

## 47.3 三个零点导数与 Gaussian 积分

对第一部分直接求导，用上述特殊值：

$$
Z_0'(0)=4\log(y/2\pi)\zeta_R(0)+4\zeta_R'(0)=-2\log y .
$$

对第二部分，$1/\Gamma(s)=s+O(s^2)$、$\Gamma(-1/2)=-2\sqrt\pi$，故

$$
Z_1'(0)=2\sqrt\pi(-2\sqrt\pi)y\,\zeta_R(-1)=\frac{\pi y}{3}.
\tag{47.5}
$$

第三部分因其积分和在零点全纯且倒数 Gamma 的零点为单零点，只需计算 $s=0$ 时的积分：

$$
\int_0^\infty t^{-3/2}e^{-a^2t-b^2/t}\,dt
=\frac{\sqrt\pi}{b}e^{-2ab}\quad(a,b>0).
\tag{47.6}
$$

为完整证明，将 $z=b/\sqrt t$ 代入，左端成 $2b^{-1}\int_0^\infty e^{-z^2-(ab)^2/z^2}dz$。记 $J(c)=\int_0^\infty e^{-z^2-c^2/z^2}dz$。对 $c>0$ 求导（局部有指数支配），再用 $z=c/w$ 代换，得到

$$
J'(c)=-2c\int_0^\infty z^{-2}e^{-z^2-c^2/z^2}dz=-2J(c).
$$

又由支配收敛，$J(c)\to\sqrt\pi/2$ 当 $c\downarrow0$，因此 $J(c)=\sqrt\pi e^{-2c}/2$，即 (47.6)。

在 (47.3) 取 $a=|m|y,b=\pi|k|$。结合 (47.6)、四象限对称性，得到

$$
\begin{aligned}
Z_2'(0)
&=\sum_{m\ne0,k\ne0}\frac{e^{-2\pi|mk|y}e^{-2\pi i kmx}}{|k|}\\
&=4\sum_{m,k\ge1}\frac{e^{-2\pi mky}\cos(2\pi mkx)}{k}\\
&=-4\sum_{m\ge1}\log|1-e^{2\pi i m\tau}|.
\end{aligned}
\tag{47.7}
$$

最后使用 $|q|<1$ 下的全纯幂级数 $\log(1-q)=-\sum_{k\ge1}q^k/k$ 的实部，绝对收敛由指数界已保证。这里无须为复对数选跨越分支的路径，因为每个因子都在以一为中心的小圆盘内，绝对值的对数本身无歧义。

## 47.4 Dedekind eta 乘积与归一化行列式

定义上半平面中的 Dedekind eta 函数

$$
\eta(\tau)=e^{\pi i\tau/12}\prod_{m=1}^{\infty}(1-e^{2\pi i m\tau}).
$$

因 $|e^{2\pi i\tau}|=e^{-2\pi y}<1$，该乘积在上半平面紧子集上正常收敛且非零。在此只需其绝对值，

$$
\log|\eta(\tau)|=-\pi y/12+\sum_{m\ge1}\log|1-e^{2\pi i m\tau}|.
$$

**定理 47.1（二维平直环面 ζ 行列式的 eta 公式）。** 在格 $L_\tau=\mathbb Z+\tau\mathbb Z$ 上，

$$
\boxed{\det{}'\Delta_{T_\tau}=y^2|\eta(\tau)|^4.}
\tag{47.8}
$$

对于面积归一化为一的相似环面，其行列式为

$$
\boxed{\mathcal D(\tau)=y|\eta(\tau)|^4.}
\tag{47.9}
$$

**证明。** 由三部分导数相加，

$$
-Z_\tau'(0)=2\log y-\pi y/3+
4\sum_{m\ge1}\log|1-e^{2\pi i m\tau}|.
$$

取指数即为 (47.8)。面积归一化需整体线性缩放 $y^{-1/2}$，第 46 章尺度律使行列式乘 $y^{-1}$，故得到 (47.9)。$\square$

这就是从谱 ζ 计算得到的 eta 乘积公式，和 Epstein ζ 函数在特殊点的 Kronecker 极限公式相联系。本章证明直接在一维 Fourier-Poisson 和上进行，不把发散的各频率行列式相乘，也没有在零点逐项微分未延拓的原谱级数。

从 (47.8) 还可得可控制的数值截断：设 $q=e^{-2\pi y}$，用 $\log(1-z)$ 幂级数知 $|\log|1-z||\le -\log(1-|z|)\le |z|/(1-|z|)$。所以对任意整数 $M\ge0$，

$$
\left|\log|\eta(\tau)|+\pi y/12-
\sum_{m=1}^M\log|1-e^{2\pi i m\tau}|\right|
\le\frac{q^{M+1}}{(1-q)(1-q^{M+1})}.
\tag{47.10}
$$

当 $y$ 大或在某固定正下界以上，指数尾具有统一快速收敛性；若环面退化使 $y\downarrow0$，则这项简单截断界不再有效统一，下一章的模变换可先改变周期基恢复良好的形状区域。

## 习题

<div data-mb-exercise="ch47-ex01">

**练习 47.1。** 写出 $\tau=1/2+2i$ 的对偶格特征值公式，并说明格面积与面积一正规化的缩放因子。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2。** 对 $Z_0(s)=2(y/2\pi)^{2s}\zeta_R(2s)$ 和 (47.2)，分别求它们在零点的值，并求和核对 $Z_\tau(0)$。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3。** 由 (47.6) 求 $\int_0^\infty t^{-3/2}e^{-4t-\pi^2/t}dt$ 的精确值，并说明其中 $\pi k$ 的绝对值为何必须保留。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4。** 对正方形环面 $\tau=i$，写出其面积一行列式的前三个正因子截断式，并给出其对数尾误差的显式界。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5。** 对矩形形状 $\tau=iy$ 当 $y\to\infty$，证明 $\log\mathcal D(iy)=\log y-\pi y/3+O(e^{-2\pi y})$ 并推论面积一的行列式趋零。

</div>

[查看本章题解](SOLUTIONS.md#第四十七章)
