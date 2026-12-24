# 第四十六章　无穷多个正频率的乘积如何正规化，平直环面整体缩放为什么只留下平方因子

有限维正矩阵的行列式是所有特征值的乘积，也可以由特征值负幂和在零点的导数得到。当 Laplace 算子有无穷多个频率时，普通乘积发散，但是上一章已经证明，对平直环面的负幂和可借助 Theta 求和解析延拓到零点。因此可以在严格的延拓意义下定义一个有限的正规化行列式。我们将说明零模必须怎样处理、整体缩放因子为何与环面维数不再呈简单线性关系，并给出一个由指数收敛积分计算正规化行列式的公式。最后在一维圆周上利用格的对偶函数方程计算完整的精确值。

## 46.1 Laplace 谱 ζ 函数与零模扣除

设 $L$ 为 $d$ 维满秩周期格，$T_L=\mathbb R^d/L$ 配备欧氏诱导度量。由第四十三章，非负 Laplace 算子 $\Delta$ 的特征值为 $4\pi^2|\xi|^2$，其中 $\xi\in L^*$；零频率仅对应常函数。定义排除零模后的谱 ζ 函数

$$
 \zeta_{T_L}(s)=\sum_{\xi\in L^*,\,\xi\ne0}(4\pi^2|\xi|^2)^{-s}
 =(4\pi^2)^{-s}E_{L^*}(s),\qquad \operatorname{Re}s>d/2.
 \tag{46.1}
$$

使用[上一章](45_epstein_zeta_mellin_poisson_and_functional_equation.md)的亚纯延拓给左端同样定义到全复平面。其唯一极点在 $s=d/2=a$，留数为

$$
 \operatorname{Res}_{s=a}\zeta_{T_L}(s)
 =\frac{V_L}{(4\pi)^a\Gamma(a)}.
 \tag{46.2}
$$

这里使用 $V_{L^*}=1/V_L$ 并代入 (45.7)。特别地，$\zeta_{T_L}$ 在零点全纯，$\zeta_{T_L}(0)=-1$。

**定义 46.1（去零模的 ζ 正规化行列式）。** 定义

$$
 \det{}'\Delta_{T_L}=\exp(-\zeta_{T_L}'(0)).
 \tag{46.3}
$$

对任意有限列表正数 $\lambda_1,\ldots,\lambda_N$，若 $\zeta_N(s)=\sum_j\lambda_j^{-s}$，则 $-\zeta_N'(0)=\sum_j\log\lambda_j$，指数确实等于普通行列式乘积。这里 $\det{}'$ 则用解析延拓替代发散和。由于初始半平面内的 ζ 函数满足实共轭对称性，延拓后仍满足，故零点导数为实数，(46.3) 为严格正实数。

不可把 $\lambda=0$ 纳入 $\lambda^{-s}$；普通行列式若含一个零模便为零。在这里必须先精确扣除零谱再定义 (46.3)。这与加一个正质量常数后进行另一种正规化并不自动相同。

## 46.2 尺度变换的精确因子

**定理 46.2（平直环面行列式的尺度律）。** 对任意 $r>0$，

$$
 \boxed{\det{}'\Delta_{T_{rL}}=r^2\,\det{}'\Delta_{T_L}.}
 \tag{46.4}
$$

**证明。** 拉长周期格 $L\mapsto rL$ 后，对偶格变成 $r^{-1}L^*$，所以所有正谱值乘以 $r^{-2}$。在初始收敛区域，

$$
 \zeta_{T_{rL}}(s)=r^{2s}\zeta_{T_L}(s).
$$

由亚纯延拓唯一性，这一等式在零点邻域成立。求导并用 $\zeta_{T_L}(0)=-1$ 得

$$
 \zeta_{T_{rL}}'(0)=2\log r\,\zeta_{T_L}(0)+\zeta_{T_L}'(0)
 =\zeta_{T_L}'(0)-2\log r.
$$

将负导数取指数即得 (46.4)。证毕。

这里尺度指数为二，不直接依赖 $d$；原因在于正规化负幂和零点的值为 $-1$。因此

$$
 \mathcal D(L)=\frac{\det{}'\Delta_{T_L}}{V_L^{2/d}}
 \tag{46.5}
$$

对整体相似缩放不变。对固定维数比较格形状时可使用这个无量纲量，而不是让不同周期尺度掩盖差别。若两个平直环面等谱（包含重数），初始谱 ζ 函数相等，因延拓唯一性，其正规化行列式及归一量完全相等，所以该量不能区分前一章中那些等谱非等距的例子。

## 46.3 由指数尾积分求零点导数

记 $M=L^*$、$V_M=V_L^{-1}$、$a=d/2$。由 (45.5) 在 $s=0$ 附近展开，

$$
 \Lambda_M(s)=-\frac1s+C_M+O(s),\qquad
 C_M=I_M(0)+V_M^{-1}I_{M^*}(a)-\frac{V_M^{-1}}a .
 \tag{46.6}
$$

利用 Gamma 函数的 Laurent 展开 $\Gamma(s)=1/s-\gamma+O(s)$，其倒数为 $s+\gamma s^2+O(s^3)$，所以

$$
 E_M(s)=\frac{\pi^s\Lambda_M(s)}{\Gamma(s)}
 =-1+(C_M-\gamma-\log\pi)s+O(s^2).
$$

由 (46.1)，

$$
 \zeta_{T_L}'(0)=C_M-\gamma-\log\pi+\log(4\pi^2)
 =C_M-\gamma+\log(4\pi).
$$

于是得到实积分公式

$$
 \boxed{\log\det{}'\Delta_{T_L}
 =\gamma-\log(4\pi)-I_{L^*}(0)-V_L I_L(a)+\frac{V_L}{a}.}
 \tag{46.7}
$$

这里两个 $I$ 都只从 $1$ 积分到无穷，并含去零模的 Theta 和，故 integrand 在无穷有指数衰减。这一表达式不要求对发散的乘积逐项取对数，也不要求把靠近零点的时间积分直接延长。

**命题 46.3（指数尾部的截断控制）。** 对固定格 $M$ 与固定实数 $b$，存在依赖于 $M,b$ 的正数 $C,c$，使任意 $T\ge1$，

$$
 \left|\int_T^\infty t^{b-1}(\vartheta_M(t)-1)\,dt\right|
 \le Ce^{-cT}.
 \tag{46.8}
$$

**证明。** 上一章已有 $\vartheta_M(t)-1\le C_0e^{-c_0t}$。对 $t\ge1$，$t^{b-1}e^{-c_0t/2}$ 有界，故 integrand 绝对值不超过某常数乘 $e^{-c_0t/2}$。直接积分得到所需界。证毕。

这个界针对固定格；若格退化、最短向量趋零，指数常数可能趋零，不能无条件使用同样的截断范围。

## 46.4 圆周的行列式精确值

一维圆周的长度为 $\ell$，周期格为 $\ell\mathbb Z$。其正频率可写为 $(2\pi n/\ell)^2\ (n\in\mathbb Z\setminus\{0\})$，所以

$$
 \zeta_{T_{\ell\mathbb Z}}(s)
 =2\left(\frac{\ell}{2\pi}\right)^{2s}\zeta_{\mathbb R}(2s),
 \tag{46.9}
$$

这里用 $\zeta_{\mathbb R}(z)$ 表示 Riemann ζ 函数 $\sum_{n\ge1}n^{-z}$ 的亚纯延拓。为自洽地算出零点导数，取一维格 $\mathbb Z$，有 $E_{\mathbb Z}(s)=2\zeta_{\mathbb R}(2s)$。由 (45.6) 自对偶关系，$\Lambda_{\mathbb Z}(s)=\Lambda_{\mathbb Z}(1/2-s)$。

我们使用两个经典初等展开：

$$
 \zeta_{\mathbb R}(1+z)=\frac1z+\gamma+O(z),\qquad
 \Gamma(1/2-s)=\sqrt\pi(1-\psi(1/2)s+O(s^2)),
$$

其中 $\psi=\Gamma'/\Gamma$。第一个展开可由 $\zeta_{\mathbb R}(z)-1/(z-1)$ 在一附近写成

$$
 \sum_{n\ge1}\left(n^{-z}-\int_n^{n+1}x^{-z}\,dx\right)
$$

来核实：局部一致收敛由每项 $O(n^{-\operatorname{Re}z-1})$ 控制，在 $z=1$ 的值为 $\lim_{N\to\infty}(\sum_{n=1}^N1/n-\log(N+1))=\gamma$。第二个展开由 Gamma 在 $1/2$ 处 Taylor 展开。再用 Gamma 倍增恒等式 $\Gamma(z)\Gamma(z+1/2)=2^{1-2z}\sqrt\pi\Gamma(2z)$，在 $z=1/2$ 取对数导数，得到
$\psi(1/2)+\psi(1)=-2\log2+2\psi(1)$，又 $\psi(1)=-\gamma$，故 $\psi(1/2)=-\gamma-2\log2$。

由 $\Lambda_{\mathbb Z}(s)=\Lambda_{\mathbb Z}(1/2-s)$，写 $g=E_{\mathbb Z}'(0)$。左端展开为

$$
 \pi^{-s}\Gamma(s)(-1+gs+O(s^2))
 =-\frac1s+g+\gamma+\log\pi+O(s).
$$

右端为

$$
 \pi^{-1/2+s}\Gamma(1/2-s)\,2\zeta_{\mathbb R}(1-2s)
 =-\frac1s+2\gamma-\log\pi+\psi(1/2)+O(s).
$$

比较常数项，得 $g=-2\log(2\pi)$，即熟知的 $\zeta_{\mathbb R}'(0)=-\frac12\log(2\pi)$。

**定理 46.4（圆周 ζ 行列式）。** 长度 $\ell>0$ 的平直圆周的去零模行列式为

$$
 \boxed{\det{}'\Delta_{T_{\ell\mathbb Z}}=\ell^2.}
 \tag{46.10}
$$

**证明。** 由 (45.8)，$\zeta_{\mathbb R}(0)=-1/2$。对 (46.9) 求导，

$$
 \zeta_{T_{\ell\mathbb Z}}'(0)
 =4\log(\ell/(2\pi))\zeta_{\mathbb R}(0)+4\zeta_{\mathbb R}'(0)
 =-2\log\ell.
$$

代入 (46.3) 得 (46.10)。证毕。

该结果正好核对尺度律 (46.4)：周期为一时行列式是 $1$，长度拉长 $\ell$ 倍行列式乘 $\ell^2$。对于二维及更高维，归一指标通常还取决于格的形状，不能把一维结论无条件沿用。

## 习题

<div data-mb-exercise="ch46-ex01">

**练习 46.1。** 若二维平直环面的周期格整体拉长三倍，计算热迹时间参数、谱 ζ 在零点的值及去零模行列式的变化倍数。

</div>

<div data-mb-exercise="ch46-ex02">

**练习 46.2。** 证明对于同一格 $L$，$\log\det{}'\Delta_{T_{rL}}=-\zeta_{T_{rL}}'(0)$ 关于 $\log r$ 的导数恒为二；归一量 (46.5) 的对数导数是多少？

</div>

<div data-mb-exercise="ch46-ex03">

**练习 46.3。** 设 $L$ 为基本体积一且与自身对偶格正交等价的 $d$ 维格，利用 (46.7) 将行列式的对数写成同一格的两个尾积分。

</div>

<div data-mb-exercise="ch46-ex04">

**练习 46.4。** 圆周长度为 $2\pi$ 时，直接由谱 $(n^2)$、$n\ne0$ 求 ζ 行列式；长度为 $3$ 时再用定理 46.4 核对。

</div>

<div data-mb-exercise="ch46-ex05">

**练习 46.5。** 若两个同维平直环面完全等谱，证明二者的体积与正规化行列式均相等。仅知道行列式相同，是否可用本章证明反推出完全等谱？

</div>
