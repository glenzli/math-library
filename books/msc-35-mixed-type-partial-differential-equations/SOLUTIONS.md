# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 现在主二次型为 $\eta^2-y\xi^2$。当 $y<0$，两个平方项的系数都正，故为椭圆型。$y>0$ 时符号相反，故为双曲型。$y=0$ 时仍为秩一。双曲侧的条件为 $F_y^2=yF_x^2$，因此取 $t_*(y)=2y^{3/2}/3$，有 $t_*'=\sqrt y$，两族特征为 $x+t_*(y)=\mathrm{const}$ 和 $x-t_*(y)=\mathrm{const}$。交换 $u_{xx}$ 系数的符号就交换了二次型不定的一侧。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** $u_{yy}=u_{xx}=0$，故 $Lu=0$。由 $y=\pm(3t/2)^{2/3}$，两侧得到

$$
v^\pm(x,t)=a\pm b(3t/2)^{2/3}, \qquad
t^{1/3}v^\pm_t=\pm b(2/3)^{1/3}.
$$

加权读数的和为零。再乘上从各自正 $t$ 方向换回同一个正 $y$ 方向的因子 $\pm(3/2)^{1/3}$，两边都得到 $u_y=b$，所以确实相容。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 两函数在接口都有值 $0$，但左导数为零，右导数为 $c$，故法向导数迹不匹配。拼接函数为 $u=c\max(y,0)$。它与 $x$ 无关，因而 $y u_{xx}=0$。分布的一阶 $y$ 导数是 $c\mathbf1_{(0,\infty)}(y)$；对跨线条带内的任意光滑紧支测试函数 $\varphi$，再求导给出

$$
\langle Lu,\varphi\rangle=-c\int_{\mathbb T}\int_0^\infty\partial_y\varphi(x,y)\,dy\,d\mu(x)
=c\int_{\mathbb T}\varphi(x,0)\,d\mu(x).
$$

积分中的测试函数在条带外延为零。这是集中在 $y=0$ 的分布 $c\delta_0(y)$，沿 $x$ 方向为常数，故拼接后的函数甚至不满足齐次分布方程。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 由 (1.3) 和 $\int v_t^2\,d\mu\le2E(t)$，得 $E'(t)\ge-2E(t)/(3t)$。所以

$$
\frac{d}{dt}\bigl(t^{2/3}E(t)\bigr)\ge0,
$$

从 $t_0$ 积分到 $t$ 即得所需下界。对 $v=t^{2/3}$，时间导数为 $(2/3)t^{-1/3}$，切向导数为零，且该函数满足双曲侧方程。归一化圆周积分给 $E(t)=(2/9)t^{-2/3}$，恰好达到下界。若把指数改成小于 $2/3$ 的数，当 $t>t_0$ 时将要求这个例子的能量严格更大，故不能改小。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 原方程在零处立即给 $u_{yy}(x,0)=0$。对等式在 $y$ 上求导，得 $u_{yyy}+u_{xx}+y u_{xxy}=0$，所以 $u_{yyy}(x,0)=-u_{xx}(x,0)$。当共同迹为 $\cos(kx)$，其切向二阶导数为 $-k^2\cos(kx)$。故 $u_{yy}(x,0)=0$、$u_{yyy}(x,0)=k^2\cos(kx)$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** $A_0$ 的非零系数下标为 $0,3,6,\ldots$，$A_1$ 的为 $1,4,7,\ldots$。依 (2.2)，

$$
A_0(s)=1+\frac{s^3}{6}+\frac{s^6}{180}+\cdots,\qquad
A_1(s)=s+\frac{s^4}{12}+\frac{s^7}{504}+\cdots.
$$

因此 $A_0(0)A_1'(0)-A_0'(0)A_1(0)=1$。对朗斯基行列式求导，混合一阶项相消，余下 $A_0 A_1''-A_0'' A_1=A_0 s A_1-s A_0 A_1=0$。故它处处等于一。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** $f$ 的均值为一，$g$ 的均值为零，零模因此恒为一。余弦的频率绝对值为二，只由初始值决定，故系数乘 $A_0(2^{2/3}y)$。正弦的频率绝对值为一，只由初始斜率决定，缩放因子 $\rho_1=1$，故系数乘 $A_1(y)$。合并得到

$$
u(x,y)=1+A_0(2^{2/3}y)\cos(2x)+3 A_1(y)\sin x.
$$

由 Airy 方程，两项分别满足 $u_n''=4yu_n$ 与 $u_n''=yu_n$。在 $y=0$，$A_0=1$、$A_0'=0$、$A_1=0$、$A_1'=1$，所以 $u$ 和 $u_y$ 的迹分别是给定的 $f,g$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 令 $\rho=n^{2/3}$，用 $A_1(0)=0$ 与 $A_1(\rho b)>0$，得到

$$
u(x,y)=\frac{A_1(\rho y)}{A_1(\rho b)}\cos(nx),
\qquad
u_y(x,0)=\frac{\rho}{A_1(\rho b)}\cos(nx).
$$

前式满足 (2.1) 及两端值，由命题 2.3 唯一。初始值零排除了 $A_0$ 分量，而 $A_1$ 的系数由上端 $y=b$ 的余弦值归一化，因此法向斜率由两条 Dirichlet 数据确定。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 固定 $k\ge0$，$f^{(N)}$ 的第 $j$ 阶导数的一致范数至多为 $N^j e^{-c_bN/2}$，对 $0\le j\le k$ 都趋于零，且 $g^{(N)}$ 恒零。由 (2.3)，相应解为 $e^{-c_b N/2}A_0(N^{2/3}y)\cos(Nx)$。定理 2.2 的下界给出 $A_0(N^{2/3}b)\ge\cosh(c_bN)\ge e^{c_bN}/2$。因此 $y=b$ 处一致范数至少为 $e^{c_bN/2}/2$，趋于无穷。这是在每组数据都有经典解的情况下，对 Cauchy 数据连续依赖的反例。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 令 $m(y)=\int_{\mathbb T}u(x,y)\,d\mu(x)$。由 (2.1) 的零模方程，$m''(y)=0$，所以 $m(y)=cy+d$。在整个实轴上 $m\ge0$，仿射函数若斜率非零，必在一个方向最终为负，故 $c=0$。若 $m(0)=0$，则每个 $y$ 上的非负连续圆周函数 $u(\cdot,y)$ 都有零平均。有任何一点严格为正就会在一个开弧上严格为正，与零平均矛盾。因此 $u$ 在每个圆周都恒为零。

</div>
