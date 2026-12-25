# 第五十一章　单纯形上 Funk 球的体积怎样变成对数盒子，Hilbert 范数的极体又怎样被精确计数

上一章得到了球形域 Funk 正向球的指数型 HT 体积增长。本章改用单纯形，先以第四十三章的极体积公式得到 HT 密度，再通过对数重心坐标把各角落附近的密度积分化为普通体积。在同一对数空间内，Hilbert 度量是平移不变的振幅范数，故还能精确求出其 BH、HT 球体积以及它们同 Funk 球渐近系数的区别。

## 51.1 单纯形上 HT 密度

设 $P=\operatorname{conv}(v_0,\ldots,v_d)$ 为满维单纯形，$\Omega=\operatorname{int}P$，点 $x$ 的重心坐标 $(\lambda_0,\ldots,\lambda_d)$ 满足 $\lambda_i>0,\sum_i\lambda_i=1$。用 $\lambda_1,\ldots,\lambda_d$ 为独立坐标，Euclidean 体积元为 $|\det B|\,d\lambda_1\cdots d\lambda_d$，其中 $B$ 的列为 $v_j-v_0$。第四十三章 (43.3) 给

$$
 |(P-x)^\circ|=\frac{1}{d!|\det B|\prod_{i=0}^d\lambda_i}.
$$

因此由 (50.2)，Funk 的 HT 体积元为

$$
 \boxed{dV_{\rm HT,F}=
 \frac{1}{d!\kappa_d}
     \frac{d\lambda_1\cdots d\lambda_d}{\lambda_0\lambda_1\cdots\lambda_d}.}
 \tag{51.1}
$$

仿射形状的行列式恰消去。任意其它独立重心坐标也可取代这 $d$ 个，因为在仿射超平面 $\sum_i\lambda_i=1$ 上，换掉被省去的一个坐标的 Jacobian 绝对值为一。

固定中心 $o$ 的重心坐标 $\alpha_i>0$。由 (50.3)，半径 $R$ 的正向球恰是所有坐标满足

$$
 \lambda_i>e^{-R}\alpha_i\quad(0\le i\le d),\qquad
 \sum_i\lambda_i=1
 \tag{51.2}
$$

的截小单纯形。它的 Euclidean 体积按同一个比例缩小，但 (51.1) 的分母意味着靠近各面的体积权重快速增大。

## 51.2 对数坐标把密度完全消去

按哪个重心坐标最大把单纯形划分成 $d+1$ 个区域（相等处是零体积集合）。在第 $i$ 区域定义

$$
 t_j=\log(\lambda_i/\lambda_j)\ge0\quad(j\ne i),\qquad
 \lambda_i=\frac{1}{1+\sum_{j\ne i}e^{-t_j}},
 \quad \lambda_j=\lambda_i e^{-t_j}.
 \tag{51.3}
$$

这个区域恰对应非负象限，边界可忽略。以 $j\ne i$ 为独立重心坐标，直接求导：

$$
 \partial_{t_k}\lambda_j=-\lambda_j\delta_{jk}+\lambda_j\lambda_k .
$$

Jacobian 矩阵为负的对角矩阵加秩一矩阵，行列式引理给

$$
 \left|\det\frac{\partial(\lambda_j)_{j\ne i}}
                       {\partial(t_k)_{k\ne i}}\right|
 =\left(\prod_{j\ne i}\lambda_j\right)
                      \left(1-\sum_{j\ne i}\lambda_j\right)
 =\prod_{j=0}^d\lambda_j.
 \tag{51.4}
$$

(51.1) 的所有分母因此消掉：每个区域中的 Funk HT 体积元为常数 $1/(d!\kappa_d)$ 乘 $d$ 维 Euclidean 对数坐标体积元。

## 51.3 正向球的多项式增长与准确首项

**定理 51.1。** 任意满维 $d$ 维单纯形及固定内点为中心的 Funk 正向 HT 球满足

$$
 \boxed{V_{\rm HT,F}(R)=\frac{d+1}{d!\kappa_d}R^d+O(R^{d-1}),
                        \qquad R\to\infty.}
 \tag{51.5}
$$

**证明。** 在第 $i$ 区域中 $1/(d+1)\le\lambda_i\le1$，故
$-\log(d+1)\le\log\lambda_i\le0$。当 $R$ 充分大，条件 $\lambda_i>e^{-R}\alpha_i$ 自动成立；对其余 $j$，(51.2) 变为

$$
 t_j<R-\log\alpha_j+\log\lambda_i.
$$

尽管各坐标的上限依赖其它坐标，但利用 $\log\lambda_i$ 的两边界可以给两个对数盒子。实际区域包含长边分别为 $R-\log\alpha_j-\log(d+1)$ 的非负矩形盒的内部，且包含于长边 $R-\log\alpha_j$ 的盒；充分大时所有长度正。由于每个长度都是 $R$ 加固定常数，两盒的体积均为 $R^d+O(R^{d-1})$。由夹逼和 (51.4)，这一角落区域的 HT 球体积为 $(R^d+O(R^{d-1}))/(d!\kappa_d)$。最后共有 $d+1$ 个互不重叠的区域（零测边界不计），相加即得 (51.5)。证毕。

常数项的误差可以依赖中心，但领先项不依赖。Funk 正向 HT 体积指数 $\lim_{R\to\infty}R^{-1}\log V_{\rm HT,F}(R)$ 因此为零，而球形域在 $d\ge2$ 时该指数为 $(d-1)/2$。这一区别来自边界几何通过极体积产生的密度，并不来自 BH 体积：上一章证明任何有界凸域 Funk 正向 BH 体积均趋 $\kappa_d$。

## 51.4 Hilbert 对数坐标、单位范数球与极体

现在采用覆盖整个单纯形的坐标 $u_j=\log(\lambda_j/\lambda_0)$，$1\le j\le d$，并约定 $u_0=0$。这是从内域到 $\mathbb R^d$ 的微分同胚，逆映射为 $\lambda_j=e^{u_j}/(1+\sum e^{u_k}),\lambda_0=1/(1+\sum e^{u_k})$。第八章的交比公式给

$$
 d_H(u,v)=N(u-v),\qquad
 N(z)=\tfrac12(\max_{0\le i\le d}z_i-\min_{0\le i\le d}z_i),\quad z_0=0 .
 \tag{51.6}
$$

令 $e_1,\ldots,e_d$ 为标准基向量，另置 $e_0=0$。则 $N(z)=\max_{i,j}(e_i-e_j)\cdot z/2$。因此若 $K=\{z:N(z)\le1\}$，由分离定理或双极定理，

$$
 K^\circ=\tfrac12\operatorname{conv}
                \{e_i-e_j:0\le i,j\le d\}.
 \tag{51.7}
$$

先算 $|K|$。按 $z_i$ 最大的指标 $i$ 划分 $K$（零测边界忽略）。在该区域用 $t_j=z_i-z_j$（$j\ne i$）作线性坐标，$0\le t_j\le2$。当 $i=0$ 时即为反号原坐标；当 $i>0$ 时 $t_0=z_i$、$z_j=t_0-t_j$，且此变换和逆变换都是整数系数，所以行列式绝对值一。各区域故有体积 $2^d$，相加得到

$$
 |K|=(d+1)2^d .
 \tag{51.8}
$$

再算极体。记 $Q=\operatorname{conv}\{e_i-e_j\}$，它恰等于满足

$$
 \sum_{k=1}^d y_k^+\le1,\qquad
 \sum_{k=1}^d y_k^-\le1
 \tag{51.9}
$$

的向量集合，其中 $y_k^+=\max(y_k,0)$、$y_k^-=\max(-y_k,0)$。一方面右侧是凸集合且所有生成差向量满足条件，故包含 $Q$。反过来，写 $y=y^+-y^-$，由两和均不超过一，两非负向量都在标准单纯形 $\operatorname{conv}\{e_0,\ldots,e_d\}$ 中，设对应两组凸组合系数为 $a_i,b_j$；则 $y=\sum_{i,j}a_ib_j(e_i-e_j)$ 为所需凸组合。

固定有 $k$ 个正坐标的符号象限，(51.9) 的区域是两个独立标准单纯形的积，体积为 $1/(k!(d-k)!)$（零维取一）。按 $k$ 求和，再利用 Vandermonde 恒等式，

$$
 |Q|=\sum_{k=0}^d\binom dk\frac{1}{k!(d-k)!}
       =\frac1{d!}\sum_{k=0}^d\binom dk^2
       =\frac{\binom{2d}{d}}{d!}.
$$

所以

$$
 \boxed{|K^\circ|=\frac{\binom{2d}{d}}{2^d d!}.}
 \tag{51.10}
$$

## 51.5 Hilbert 球的精确体积

(51.6) 为 Minkowski 范数模型，所以每个度量球在对数坐标中都是 $RK$ 的平移；BH 密度为 $\kappa_d/|K|$，HT 密度为 $|K^\circ|/\kappa_d$。由 (51.8)、(51.10) 得

$$
 \boxed{
 V_{\rm BH,H}(R)=\kappa_d R^d,\qquad
 V_{\rm HT,H}(R)=\frac{(d+1)\binom{2d}{d}}{d!\kappa_d}R^d .}
 \tag{51.11}
$$

与 (51.5) 比较，Hilbert HT 球的多项式领先系数是 Funk HT 正向球的 $\binom{2d}{d}$ 倍。这同时涉及单位范数和球的不同形状，不能仅将其解释为密度倍数。事实上全局 $u$ 坐标与 (51.3) 对数坐标的 Jacobian 都是整数单模变换的绝对值一（对最大坐标区域的同一线性变换），所以 Funk HT 密度在 $u$ 中为 $1/(d!\kappa_d)$，而 Hilbert HT 密度为 $\binom{2d}{d}/(2^d d!\kappa_d)$。密度之比仅为 $\binom{2d}{d}/2^d$。另外的 $2^d$ 来自两种半径读数的对数盒尺度。此章只研究单纯形，不能由这个精确公式断言任意凸域的 Hilbert 球都是 Minkowski 平移。

## 习题

<div data-mb-exercise="ch51-ex01">

**练习 51.1。** 对一维单纯形（开区间），用 (51.5) 求 Funk HT 球线性首项，并对照上一章的确切公式。

</div>

<div data-mb-exercise="ch51-ex02">

**练习 51.2。** 对三角形，以普通重心为中心，写出第 $i$ 个最大坐标区域中 (51.2) 的具体对数盒上下界，求领先 HT 面积系数。

</div>

<div data-mb-exercise="ch51-ex03">

**练习 51.3。** 在 $d=2$ 时显式列出 (51.7) 极六边形的非零顶点，并由多边形面积公式核对 (51.10)。

</div>

<div data-mb-exercise="ch51-ex04">

**练习 51.4。** 在 $d=3$ 时计算 $|K|,|K^\circ|$ 以及 Hilbert BH/HT 球体积之比。与同维 Funk HT 正向球领先系数相比，Hilbert HT 的系数大多少倍？

</div>

<div data-mb-exercise="ch51-ex05">

**练习 51.5。** 证明 $u_j=\log(\lambda_j/\lambda_0)$ 与最大坐标区域中的 $t_j$ 之间的线性变换行列式绝对值一。求二维单纯形在 $u$ 坐标下 Hilbert HT 对 Funk HT 的密度比。

</div>

[查看本章题解](SOLUTIONS.md#第五十一章)
