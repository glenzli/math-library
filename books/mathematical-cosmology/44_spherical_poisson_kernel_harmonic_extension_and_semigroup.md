# 第四十四章　球面信号怎样向球体内部调和延拓：Poisson 核、球谐衰减与半群

前两章建立球面轴对称积分核的 Funk–Hecke 乘子和球面热核，显示球谐分解如何把积分和平滑变换化为逐次乘法。本章进一步研究另一个显式核：由单位球内部的调和函数边界问题产生的 Poisson 核。它的球谐乘子并不是热核的 $e^{-t\ell(\ell+1)}$，而是半径的 $\ell$ 次幂。通过 Legendre 多项式的生成函数，我们得到闭式非负积分核，再从核的质量集中和固体球谐多项式证明连续边界值的唯一调和延拓。整个讨论是纯球谐分析，不依赖具体物理模型。

## 44.1　球谐投影与 Legendre 生成函数

在单位球面 $S^2$ 上使用规范化面积测度 $\sigma$，$\sigma(S^2)=1$。沿用第四十二章的球谐分解

$$
 L^2(S^2,\sigma)=\bigoplus_{\ell=0}^\infty\mathcal H_\ell ,
$$

其中 $\mathcal H_\ell$ 为 $\ell$ 次球谐空间，维数 $2\ell+1$，对应 Laplace–Beltrami 特征值 $-\ell(\ell+1)$。记 $\Pi_\ell$ 为到该空间的正交投影。由球谐加法公式，

$$
 (\Pi_\ell f)(x)=(2\ell+1)\int_{S^2}
                        P_\ell(x\cdot y)f(y)\,d\sigma(y),
 \tag{44.1}
$$

其中 $P_\ell$ 是规范化 $P_\ell(1)=1$ 的 Legendre 多项式。特别 $|P_\ell(u)|\le1$ 对 $u\in[-1,1]$ 成立，可由加法公式的两点核 Cauchy–Schwarz 估计得到（两对角值均为 $2\ell+1$）。

对 $u\in[-1,1]$ 及 $0\le r<1$，Legendre 生成函数为

$$
 \sum_{\ell=0}^\infty P_\ell(u)r^\ell
                 =(1-2ru+r^2)^{-1/2}.
 \tag{44.2}
$$

可从标准三项递推
$(\ell+1)P_{\ell+1}(u)=(2\ell+1)uP_\ell(u)-\ell P_{\ell-1}(u)$、初值 $P_0=1,P_1=u$ 推出。具体设右侧函数为 $F(r)$，它满足

$$
 (1-2ru+r^2)F'(r)=(u-r)F(r),\qquad F(0)=1.
$$

对 $r=0$ 的幂级数逐项比较，常数项给一、一阶系数给 $u$，一般递推正好是上述三项递推。因此系数等于 $P_\ell(u)$。对于固定 $u\in[-1,1]$，二次多项式的复零点在单位圆上，根号在开单位圆内可选取 $r=0$ 为一的全纯分支，所以幂展开在 $|r|<1$ 收敛；同样由 $|P_\ell|\le1$ 给对 $u$ 的统一绝对收敛。由此在固定 $r<1$ 合法逐项微分，得到

$$
 \begin{aligned}
 \sum_{\ell\ge0}(2\ell+1)r^\ell P_\ell(u)
 &= F(r)+2r F'(r)\\
 &=\frac{1-r^2}{(1-2ru+r^2)^{3/2}} .
 \end{aligned}
 \tag{44.3}
$$

这一步将投影核按几何衰减权重求和，得到一个完全显式的积分核。

## 44.2　Poisson 核的正性、归一质量与谱乘子

对 $x,y\in S^2$、$0\le r<1$，定义

$$
 K_r(x,y)=
      \frac{1-r^2}{(1-2r\,x\cdot y+r^2)^{3/2}}
   =\frac{1-r^2}{[(1-r)^2+r\|x-y\|^2]^{3/2}} .
 \tag{44.4}
$$

其正性是直接的：分子严格正，分母因 $r<1$ 严格正。对固定 $r$ 它是有界连续函数。由 (44.3) 及 (44.1)，其积分算子

$$
 (\mathcal P_r f)(x)=\int_{S^2}K_r(x,y) f(y)\,d\sigma(y)
 \tag{44.5}
$$

满足

$$
 \mathcal P_r f=\sum_{\ell\ge0}r^\ell\Pi_\ell f .
 \tag{44.6}
$$

对平方可积 $f$，因为规范化球面测度有限，$f\in L^1$；核级数由 $\sum_\ell(2\ell+1)r^\ell<\infty$ 一致绝对收敛，故可逐项积分，且在 $L^2$ 中所得展开与谱定义一致。常数函数只具有零次分量，因此 $\mathcal P_r1=1$，即 $\int K_r(x,y)d\sigma(y)=1$。与以通常面积 $dS$ 积分的 Poisson 核相比，式 (44.4) 因采用 $d\sigma=dS/(4\pi)$ 而没有额外的 $1/(4\pi)$。

于是每个 $K_r(x,\cdot)d\sigma$ 都是概率测度。对实值有界 $f$，$\mathcal P_r f$ 位于原函数最小、最大值之间；对 $L^p$ 函数，$1\le p<\infty$，由 Jensen 不等式

$$
 |\mathcal P_r f(x)|^p
 \le\int K_r(x,y)|f(y)|^p\,d\sigma(y).
$$

再积分并用核对称及归一质量，得到 $\|\mathcal P_r f\|_p\le\|f\|_p$，$p=\infty$ 直接由均值界得到。谱式 (44.6) 也显示 $L^2$ 上它是非负自伴收缩算子。

## 44.3　向单位球面靠近时的均匀逼近

当 $r\uparrow1$ 时，核的质量在对应方向附近集中。给定 $0<\varepsilon\le2$，若 $\|x-y\|\ge\varepsilon$ 且 $r\ge1/2$，由 (44.4) 及球面总质量一，

$$
 \int_{\{\|x-y\|\ge\varepsilon\}}K_r(x,y)\,d\sigma(y)
 \le\frac{1-r^2}{(r\varepsilon^2)^{3/2}}
 \longrightarrow0 .
 \tag{44.7}
$$

此界与中心 $x$ 无关。

**定理 44.1（连续函数的 Poisson 一致逼近）。** 对任意连续函数 $f:S^2\to\mathbb C$，

$$
 \lim_{r\uparrow1}\|\mathcal P_r f-f\|_\infty=0 .
 \tag{44.8}
$$

**证明。** 定义一致连续模
$\omega_f(\varepsilon)=\sup_{\|x-y\|\le\varepsilon}|f(x)-f(y)|$。利用核质量为一，

$$
 |\mathcal P_r f(x)-f(x)|\le
     \int |f(y)-f(x)|K_r(x,y)\,d\sigma(y).
$$

把积分分为 $\|x-y\|<\varepsilon$ 与其补集。在前者，函数差至多 $\omega_f(\varepsilon)$；在后者至多 $2\|f\|_\infty$，核质量由 (44.7) 控制。因此

$$
 \|\mathcal P_r f-f\|_\infty
    \le\omega_f(\varepsilon)+
      2\|f\|_\infty\frac{1-r^2}{r^{3/2}\varepsilon^3},
                      \qquad r\ge1/2 .
 \tag{44.9}
$$

给定误差要求，先利用紧球面上的一致连续性选小的 $\varepsilon$，再取 $r$ 接近一使第二项趋零，即得结论。证毕。

这个证明只用到连续性，甚至不要求平方可积导数。而对于一般 $f\in L^2$，由 (44.6)、各层正交与 $r^\ell\to1$，直接用平方可和系数的支配收敛即可得到 $\|\mathcal P_r f-f\|_2\to0$，不应在没有连续代表时声称一致收敛。

## 44.4　单位球体中的调和延拓

记开单位球体 $\mathbb B^3=\{z\in\mathbb R^3:\|z\|<1\}$，设 $f$ 连续定义于球面。对球体内点写 $z=rx$，$0\le r<1,x\in S^2$。定义

$$
 U(z)=U(rx)=\mathcal P_r f(x)
       =\int_{S^2}\frac{1-\|z\|^2}{\|z-y\|^3}
                                 f(y)\,d\sigma(y).
 \tag{44.10}
$$

在 $z=0$ 时该式与 $x$ 无关，因为 $K_0=1$，给 $U(0)=\int f$。

**定理 44.2（单位球的调和 Dirichlet 解）。** 式 (44.10) 在开球中调和，在闭球上连续延拓为给定边界函数 $f$；它是这一边值问题的唯一解。

**证明。** 每个 $\Pi_\ell f$ 属于 $\mathcal H_\ell$，即某个 $\ell$ 次齐次调和多项式在单位球面上的限制。故 $r^\ell\Pi_\ell f(x)$ 正是该多项式在 $rx$ 的取值（$\ell=0$ 为常数）。由 (44.1) 的 $|P_\ell|\le1$，

$$
 \|\Pi_\ell f\|_\infty\le (2\ell+1)\|f\|_\infty .
$$

于是对任意 $0<R<1$，在闭球 $\|z\|\le R$ 上，级数 (44.6) 的固体球谐展开绝对一致收敛，因为
$\sum_\ell(2\ell+1)R^\ell<\infty$。每个部分和调和，局部一致极限仍调和：可直接对任意内球的均值性质取极限，或使用调和函数的局部一致收敛定理。故开球内 $U$ 调和。

当 $z=rx$ 接近边界点 $x_0$ 时，$r\uparrow1$、$x\to x_0$，由 (44.8)，

$$
 |U(rx)-f(x_0)|\le
    \|\mathcal P_r f-f\|_\infty+|f(x)-f(x_0)|\longrightarrow0.
$$

因此在闭球边界连续且取规定值。若另有调和、连续的解，二者之差的实部和虚部均在边界为零，分别由最大最小原理得它们在整个球体为零。故解唯一。证毕。

这个延拓表示说明半径越小，高次球谐衰减越强。例如纯 $\ell=2$ 的连续球面函数，沿同一方向半径 $r$ 处值正好是边界值的 $r^2$；不同次数不会在调和延拓中互相混合。沿半径的衰减由固体调和多项式的次数而来，而不是热扩散方程的 Laplace 特征值。

## 44.5　乘法半群与时间参数化

对 $0\le r_1,r_2<1$，由投影相互正交及谱式 (44.6)，

$$
 \mathcal P_{r_1}\mathcal P_{r_2}
                 =\mathcal P_{r_1r_2}.
 \tag{44.11}
$$

在 $L^2$ 上令 $\mathcal P_1=I$；这是前述强收敛的自然端点扩张。再用时间 $\tau=-\log r$，定义 $T_\tau=\mathcal P_{e^{-\tau}}$、$\tau\ge0$，则

$$
 T_\tau f=\sum_{\ell\ge0}e^{-\tau\ell}\Pi_\ell f .
 \tag{44.12}
$$

由 (44.11) 变为加法半群 $T_{\tau_1+\tau_2}=T_{\tau_1}T_{\tau_2}$，且 $T_0=I$，强连续性由 $L^2$ 正交展开得到。正性、常数保持性与收缩性已经由 Poisson 核证明，所以它也是球面上的 Markov 半群。与第43章的热半群 $\exp(t\Delta_{S^2})$ 相比，这里指数对高次模式是 $\tau\ell$ 而非 $t\ell(\ell+1)$。两者均平滑，却具有不同的谱尺度和生成算子；下一章将解释这个生成算子的边界能量意义。

**小结。** Poisson 核可由 Legendre 生成函数显式求和，非负且归一，给每个球谐次数赋予 $r^\ell$ 的倍率。核集中证明连续边界函数的一致延拓，固体球谐多项式和最大原理确立调和解唯一。Poisson 算子在半径参数下乘法组合，在负对数半径下成为具有线性次数指数衰减的 Markov 半群。

## 习题

<div data-mb-exercise="ch44-ex01">

由 Legendre 生成函数 (44.2) 求 $\sum_{\ell\ge0}(2\ell+1)r^\ell P_\ell(1)$，并核查 Poisson 核 $K_r(x,x)$ 的值。

</div>

<div data-mb-exercise="ch44-ex02">

设球面函数 $f(x)=2+x_3$。求其调和延拓 $U(rx)$，并写成球体坐标 $z$ 的表达式。

</div>

<div data-mb-exercise="ch44-ex03">

对 $f\in\mathcal H_3$，求 $\mathcal P_{1/2}\mathcal P_{1/3}f$，并与 $\mathcal P_{1/6}f$ 比较。

</div>

<div data-mb-exercise="ch44-ex04">

假设 $f$ 为 Lipschitz 常数 $L$ 的球面函数（关于弦距），由 (44.9) 在 $r\ge1/2$ 时选 $\varepsilon=(1-r)^{1/4}$，求一个明确的 $O((1-r)^{1/4})$ 一致误差上界。

</div>

<div data-mb-exercise="ch44-ex05">

设 $f\in L^2$ 且均值为零，使用 (44.6) 证明 $\|\mathcal P_r f\|_2\le r\|f\|_2$，并确定 $0<r<1$ 时的等号情形。

</div>
