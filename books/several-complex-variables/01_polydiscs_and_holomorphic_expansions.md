# 第一章　多复变量、圆盘积与局部幂级数

把 $1/(1-z)$ 写成 $1+z+z^2+\cdots$ 后，靠近原点时只取前几项，就能看出函数怎样随 $z$ 改变。现在把分母换成 $1-z-w$。先令 $w=0$，再令 $z=0$，两次都得到熟悉的一元函数。但如果给原函数加上一项 $2zw$，这两次计算的结果一点也不变。两条轴上的信息能告诉我们每个变量单独怎样起作用，却看不见两个变量怎样一起起作用。

不妨把切片做得更密一些：不只把另一个变量固定为零，而是让它取遍附近的值。这样得到许多一元函数，每个都可以单独使用柯西公式。问题在于，怎样把这些一元公式合成一个同时含有 $z$ 和 $w$ 的公式？又怎样保证，在两个变量一起移动时，截去的那一部分仍然足够小？圆盘积为这两步计算提供了一个共同的范围。

## 1.1 一次只改变一个变量

在 $\mathbb C^n$ 中，固定其余坐标，只让第 $j$ 个坐标变化，就得到一条与第 $j$ 根坐标轴平行的复直线。这条直线与给定开集相交后，允许第 $j$ 个坐标取值的范围未必是一个圆盘，甚至未必连通。

**定义 1.1（分别全纯与全纯）。** 设 $n\ge 1$，$U\subset\mathbb C^n$ 为开集，$f:U\to\mathbb C$。对每个 $j\in\{1,\ldots,n\}$ 和每组固定坐标 $b=(b_k)_{k\ne j}$，令
$$
U_{j,b}=\{\xi\in\mathbb C:(b_1,\ldots,b_{j-1},\xi,b_{j+1},\ldots,b_n)\in U\}.
$$
插入坐标的映射是连续的，所以 $U_{j,b}$ 是开集。若对每个这样的 $j,b$，切片函数
$$
\xi\longmapsto f(b_1,\ldots,b_{j-1},\xi,b_{j+1},\ldots,b_n)
$$
在 $U_{j,b}$ 的每一点都复可微，就称 $f$ **分别全纯**。空切片不提出条件；当 $n=1$ 时，没有其余坐标要固定。

本章称 $f$ 在 $U$ 上**全纯**，是指它分别全纯，并且在 $\mathbb C^n$ 的通常欧氏距离下连续。后一个条件是**联合连续**：各坐标可以同时变化。这里把它列为假设，不使用从分别全纯推出联合连续的 Hartogs 定理。

**反例 1.2（在一点有复偏导还不够）。** 函数 $G(z,w)=z+|w|^2$ 在 $\mathbb C^2$ 上联合连续，在每个 $(z,0)$ 处沿两个坐标方向都复可微，却不在任何非空开集上全纯。

**证明。** 联合连续来自 $|w|^2=w\overline w$。固定 $w$ 后，$z$ 的切片是一次多项式。固定 $z$ 后，$w$ 的差商为
$$
\frac{G(z,w_0+h)-G(z,w_0)}{h}
=\overline{w_0}+w_0\frac{\overline h}{h}+\overline h,
\qquad h\ne 0.
$$
若 $w_0=0$，差商趋于零；若 $w_0\ne 0$，沿实数增量和纯虚数增量所得的极限分别为 $\overline{w_0}+w_0$ 和 $\overline{w_0}-w_0$，两者不同。任何非空开集都含有 $w_0\ne 0$ 的点，因而不满足定义 1.1 的切片条件。

## 1.2 把积分圆周放进开集

逐个移动坐标时，我们希望每个坐标都有自己的活动半径，而且无论怎样组合这些移动，所得的点都还在函数的定义域里。

**定义 1.3（圆盘积）。** 设 $a=(a_1,\ldots,a_n)\in\mathbb C^n$，$\mathbf R=(R_1,\ldots,R_n)$，其中每个 $R_j>0$。以 $a$ 为中心的开圆盘积和闭圆盘积分别是
$$
\begin{aligned}
P(a;\mathbf R)&=\{z\in\mathbb C^n:|z_j-a_j|<R_j\text{ 对每个 }j\text{ 成立}\},\\
\overline P(a;\mathbf R)&=\{z\in\mathbb C^n:|z_j-a_j|\le R_j\text{ 对每个 }j\text{ 成立}\}.
\end{aligned}
$$

闭圆盘积确实是开圆盘积的闭包：它本身是闭集，其中每个 $z$ 又可由开圆盘积内的点 $a+t(z-a)$ 在 $t\uparrow 1$ 时逼近。它在有限维欧氏空间中闭且有界，因而紧。每个开集 $U$ 中的点 $a$ 都有一个包含在 $U$ 内的闭圆盘积：若以 $a$ 为中心、半径 $\varepsilon$ 的欧氏开球包含在 $U$ 中，就取 $R_j=\varepsilon/(2\sqrt n)$。此时闭圆盘积内各点到 $a$ 的欧氏距离至多为 $\varepsilon/2$。

接下来积分用的是圆周积 $T=C_1\times\cdots\times C_n$，其中 $C_j$ 是 $|\zeta_j-a_j|=R_j$ 的逆时针圆周。这里每个坐标都在自己的圆周上。若 $n\ge 2$，这不是圆盘积的整个边界。例如，$(a_1+R_1,a_2,\ldots,a_n)$ 在边界上，却不在 $T$ 上。

**外部输入 1.4（柯西积分公式）。** 本章使用《复分析》第三章定理 3.7 的一元结论：若 $h$ 在包含闭圆盘 $\{|\zeta-b|\le R\}$ 的开集上全纯，且 $R>0$，则对每个 $|u-b|<R$，
$$
h(u)=\frac{1}{2\pi i}\int_{|\zeta-b|=R}\frac{h(\zeta)}{\zeta-u}\,\mathrm d\zeta,
$$
圆周按逆时针方向积分。

**命题 1.5（圆盘积上的柯西公式）。** 设 $U\subset\mathbb C^n$ 为开集，$f:U\to\mathbb C$ 联合连续且分别全纯。若 $\overline P(a;\mathbf R)\subset U$，其中每个 $R_j>0$，则对每个 $z\in P(a;\mathbf R)$，
$$
f(z)=\frac{1}{(2\pi i)^n}
\int_{C_1}\cdots\int_{C_n}
\frac{f(\zeta_1,\ldots,\zeta_n)}
{\prod_{j=1}^n(\zeta_j-z_j)}
\,\mathrm d\zeta_n\cdots\mathrm d\zeta_1.
\tag{1.1}
$$
这里 $C_j$ 如上定向，最先进行的是 $C_n$ 上的积分。

**证明。** 先看 $n=2$。固定 $z_2$，对第一坐标应用公式 1.4，得到 $C_1$ 上的积分。现在固定其中任意一个 $\zeta_1\in C_1$。虽然 $\zeta_1$ 已经在第一张圆盘的边缘，第二坐标的整个闭圆盘仍处于切片的定义域内，因为闭圆盘积包含在 $U$ 中。依定义 1.1，这个切片在包含该闭圆盘的开集上全纯。再用一次公式 1.4，代入外层积分，便得到
$$
f(z_1,z_2)=\frac{1}{2\pi i}\int_{C_1}
\frac{1}{\zeta_1-z_1}
\left(\frac{1}{2\pi i}\int_{C_2}
\frac{f(\zeta_1,\zeta_2)}{\zeta_2-z_2}\,\mathrm d\zeta_2\right)
\,\mathrm d\zeta_1.
$$

一般地，在前 $k-1$ 个坐标已换成圆周变量 $\zeta_1,\ldots,\zeta_{k-1}$ 后，把它们和 $z_{k+1},\ldots,z_n$ 都固定。第 $k$ 个切片仍在包含对应闭圆盘的开集上全纯。对它用公式 1.4，就把积分式分子中的 $z_k$ 换成 $\zeta_k$，并添上一层 $C_k$ 上的积分及柯西核 $1/(\zeta_k-z_k)$。从 $k=1$ 做到 $k=n$ 即得式 (1.1)。

每一步出现的积分都可以用 $\zeta_j=a_j+R_je^{it_j}$ 参数化。由 $f$ 的联合连续性和各核的分母不为零，参数化后的被积函数在紧参数长方体上连续，因而一致连续。对最内层参数积分后，所得函数仍随外层参数连续，这就保证了迭代积分的存在。不需要交换积分次序。

## 1.3 从有限几何展开到幂级数

式 (1.1) 中，每个 $z_j$ 只出现在自己的柯西核里。这些核都可以用几何和来近似。关键不是对某个固定圆周点算出极限，而是在圆周点和 $z$ 同时变化时，用同一个界控制误差。

记 $\mathbb N_0=\{0,1,2,\ldots\}$。对多重指数 $\alpha=(\alpha_1,\ldots,\alpha_n)\in\mathbb N_0^n$，写
$$
(z-a)^\alpha=\prod_{j=1}^n(z_j-a_j)^{\alpha_j},
\qquad
|\alpha|=\sum_{j=1}^n\alpha_j,
$$
其中零次幂取 $1$，$|\alpha|$ 称为总次数。

**定理 1.6（局部幂级数展开）。** 设 $U\subset\mathbb C^n$ 为开集，$f:U\to\mathbb C$ 联合连续且分别全纯。若 $\overline P(a;\mathbf R)\subset U$，其中每个 $R_j>0$，则对每个 $z\in P(a;\mathbf R)$，
$$
f(z)=\sum_{\alpha\in\mathbb N_0^n}c_\alpha(z-a)^\alpha.
$$
对任意满足 $0<r_j<R_j$ 的 $\mathbf r=(r_1,\ldots,r_n)$，此级数在 $\overline P(a;\mathbf r)$ 上绝对且一致收敛。对每个 $\alpha\in\mathbb N_0^n$，其系数为
$$
c_\alpha=\frac{1}{(2\pi i)^n}
\int_{C_1}\cdots\int_{C_n}
\frac{f(\zeta_1,\ldots,\zeta_n)}
{\prod_{j=1}^n(\zeta_j-a_j)^{\alpha_j+1}}
\,\mathrm d\zeta_n\cdots\mathrm d\zeta_1.
\tag{1.2}
$$
圆周及积分次序同命题 1.5。若 $M=\max_{\zeta\in T}|f(\zeta)|$，则
$$
|c_\alpha|\le M\prod_{j=1}^n R_j^{-\alpha_j}.
\tag{1.3}
$$

**证明。** 固定一组较小半径 $\mathbf r$，令 $q_j=r_j/R_j<1$。对 $z\in\overline P(a;\mathbf r)$、$\zeta\in T$ 和整数 $N\ge 0$，把第 $j$ 个核及其有限和记作
$$
K_j=\frac{1}{\zeta_j-z_j},
\qquad
S_{j,N}=\sum_{m=0}^N\frac{(z_j-a_j)^m}{(\zeta_j-a_j)^{m+1}}.
$$
把有限几何和公式用在比值 $(z_j-a_j)/(\zeta_j-a_j)$ 上，得到精确的余项
$$
K_j-S_{j,N}
=\left(\frac{z_j-a_j}{\zeta_j-a_j}\right)^{N+1}\frac{1}{\zeta_j-z_j}.
$$
由于 $|\zeta_j-z_j|\ge R_j-r_j$，令 $L_j=1/(R_j-r_j)$，便有
$$
|K_j|\le L_j,\qquad
|S_{j,N}|\le \frac{1}{R_j}\sum_{m=0}^N q_j^m\le L_j,\qquad
|K_j-S_{j,N}|\le L_j q_j^{N+1}.
$$
这些界与圆周点和内层圆盘积中的点无关。

现在在乘积 $K_1\cdots K_n$ 中从左到右逐个替换因子。每次替换的差相加，给出
$$
\prod_{j=1}^n K_j-\prod_{j=1}^n S_{j,N}
=\sum_{j=1}^n
\left(\prod_{k<j}S_{k,N}\right)(K_j-S_{j,N})
\left(\prod_{k>j}K_k\right).
$$
空乘积取 $1$。因此乘积之差的模至多为 $(\prod_j L_j)\sum_j q_j^{N+1}$。这一步把多个核的误差归结为有限个单核误差。

由命题 1.5，在式 (1.1) 中将核乘积换成 $\prod_j S_{j,N}$，再展开这个有限乘积，所得积分恰好是
$$
F_N(z)=\sum_{\alpha\in\{0,\ldots,N\}^n} c_\alpha(z-a)^\alpha,
$$
其中每项的系数都由式 (1.2) 给出。$T$ 紧而 $f$ 连续，所以 $M$ 有限。每层积分可用圆周长 $2\pi R_j$ 乘上被积函数的模上界来估计，结合乘积余项界，得到
$$
\sup_{z\in\overline P(a;\mathbf r)}|f(z)-F_N(z)|
\le M\left(\prod_{j=1}^n\frac{1}{1-q_j}\right)
\sum_{j=1}^n q_j^{N+1}.
$$
因为 $n$ 有限且每个 $q_j<1$，右端趋于零。这证明了按各指数同时截到 $N$ 时的一致收敛。

再对式 (1.2) 使用同样的圆周长估计，分母中第 $j$ 个因子的模为 $R_j^{\alpha_j+1}$，于是得到式 (1.3)。故
$$
\sum_{\alpha\in\mathbb N_0^n}
\sup_{z\in\overline P(a;\mathbf r)}|c_\alpha(z-a)^\alpha|
\le M\prod_{j=1}^n\frac{1}{1-q_j}.
$$
这里可以先在 $\{0,\ldots,N\}^n$ 内求和，把右侧的有限和拆成 $n$ 个几何和，再令 $N$ 增大。每个有限项集都包含在某个这样的截断中，所以绝对值上界可求和；改用总次数等次序求和也不改变结果。最后，$P(a;\mathbf R)$ 内每个点都落在某个较小的闭圆盘积内，故展开式在整个 $P(a;\mathbf R)$ 上成立。

按定义 1.3 后的半径选法，每个 $a\in U$ 都可以作为定理 1.6 的展开中心。因此，切片上的全纯性和联合连续性给出的不只是许多条一元展开，而是同一个邻域里的一份多重幂级数。

## 1.4 算出混合项，再看边界

**例题 1.7（分母里有两个变量）。** 设 $U=\{(z,w)\in\mathbb C^2:z+w\ne 1\}$，$F(z,w)=1/(1-z-w)$。求 $F$ 在原点展开中总次数不超过 $2$ 的各项，并在 $|z|+|w|\le s<1$ 时估计余项。

**解。** $F$ 在 $U$ 上联合连续；固定一个变量后，它在分母不为零处由一元商法则全纯。可取 $R_1=R_2=1/3$，因为闭圆盘积上 $|z+w|\le 2/3$，所以定理 1.6 适用。

手算时，把 $z+w$ 整体放进有限几何和即可。对 $(z,w)\in U$，
$$
F(z,w)=1+z+w+z^2+2zw+w^2+\frac{(z+w)^3}{1-z-w}.
$$
若 $0\le s<1$ 且 $|z|+|w|\le s$，最后一项的模至多为 $(|z|+|w|)^3/(1-s)$。把有限几何和延长到任意次数，再按二项式展开每一项，就得到幂级数：第 $m$ 层单项式的绝对值之和是 $(|z|+|w|)^m$，所以在 $|z|+|w|<1$ 时可以这样求和。混合项 $2zw$ 来自 $(z+w)^2$；在任一坐标轴上，它都不留下痕迹。

**反例 1.8（只包含开圆盘积，不保证边界收敛）。** 在 $U=P(0;(1,1))$ 上，$g(z,w)=1/(1-z)$ 全纯，且在 $U$ 内等于 $\sum_{k=0}^{\infty}z^k$。但这个展开不保证在边界上收敛，也不能把单位圆周直接当成命题 1.5 的积分圆周。

**证明。** 在 $U$ 内分母不为零，联合连续与分别全纯分别来自商的连续性和一元商法则，展开来自几何和公式。可是在边界点 $(1,0)$，沿实数 $t\uparrow 1$ 有 $g(t,0)\to+\infty$，连连续延伸都不存在。另一个边界点 $(-1,0)$ 附近虽可继续使用有理式，级数在该点的项却是 $(-1)^k$，不趋于零。这里 $\overline P(0;(1,1))$ 并不包含在 $U$ 中，不能用只含开圆盘积的条件替代命题 1.5 的闭圆盘积假设。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 设 $B=\{(z,w)\in\mathbb C^2:|z|^2+|w|^2<1\}$，$a=(a_1,a_2)\in B$，且 $R,S>0$。证明 $\overline P(a;(R,S))\subset B$ 当且仅当 $(|a_1|+R)^2+(|a_2|+S)^2<1$。若左侧的平方和等于 $1$，开圆盘积是否仍包含在 $B$ 中？

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 设 $H(z,w)=z\overline w$。验证 $H$ 联合连续且在两条坐标轴上的限制都是一元全纯函数。分别考察固定 $z$ 和固定 $w$ 的切片，说明为什么 $H$ 不在原点的任何开邻域上全纯。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 设 $U=\{(z,w)\in\mathbb C^2:zw\ne 1\}$，$Q(z,w)=(1+w)/(1-zw)$。求所有使 $\overline P(0;(R,S))\subset U$ 的正半径 $R,S$。写出 $Q$ 在原点的幂级数，列出所有非零系数；对这样的 $R,S$，估计在闭圆盘积上用 $(1+w)\sum_{k=0}^N(zw)^k$ 近似 $Q$ 的统一误差。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 设 $g(z)=\sum_{\alpha\in\mathbb N_0^n}b_\alpha(z-a)^\alpha$ 在 $P(a;\boldsymbol\rho)$ 上成立，且按各指数同时截到 $N$ 的部分和在每个较小闭圆盘积上一致收敛。证明：对每个 $\beta\in\mathbb N_0^n$，在任意一组半径 $0<r_j<\rho_j$ 的圆周上做式 (1.2) 的积分（以 $g$ 代替 $f$，以 $\beta$ 代替 $\alpha$），所得恰为 $b_\beta$。据此说明，定理 1.6 中采用两组不同的合格积分半径，求出的系数仍相同。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 设 $f:\mathbb C^n\to\mathbb C$ 联合连续且分别全纯。假设存在 $C\ge 0$ 和整数 $m\ge 0$，使所有 $z\in\mathbb C^n$ 都满足
$$
|f(z)|\le C\bigl(1+\max_{1\le j\le n}|z_j|\bigr)^m.
$$
用系数估计证明 $f$ 是一个不含总次数大于 $m$ 的项的多项式。

</div>
