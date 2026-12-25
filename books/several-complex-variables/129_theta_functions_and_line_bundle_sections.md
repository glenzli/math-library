# 第一百二十九章　theta 级数与极化线丛的截面

前面用正曲率证明了足够高的线丛幂存在大量全纯截面，却没有具体写出它们。对带主极化的复环面，可把截面看成满足格平移条件的整函数，再用 Fourier 展开精确求出其空间维数。本章给出 theta 线丛的一套明确平移因子，并推导其每个正张量幂的截面基。

## 129.1　一个可直接用于 Fourier 展开的线丛

固定 $\Omega\in\mathfrak H_g$，$Y=\operatorname{Im}\Omega$，$\Lambda=\mathbb Z^g+\Omega\mathbb Z^g$，每个格向量唯一写为 $m+\Omega n$，$m,n\in\mathbb Z^g$。令
$$
               a_{m,n}(z)=\exp(-\pi i n^{\mathsf T}\Omega n
                                               -2\pi i n^{\mathsf T}z).
\tag{129.1}
$$
用 $(z,u)\mapsto(z+m+\Omega n,a_{m,n}(z)u)$ 定义格作用。检验复合：先平移 $(m,n)$ 再平移 $(m',n')$，指数之和与 $(m+m',n+n')$ 对应指数之差为 $-2\pi i n'^{\mathsf T}m$，因为 $\Omega$ 对称使两个交叉项正好抵消。这个差指数化为 $1$。故由第 127.2 节的下降原则，这一作用给出全纯线丛 $L$。

设 $y=\operatorname{Im}z$，取平凡丛度量
$$
                         \|(z,u)\|^2=|u|^2
                                     \exp(-2\pi y^{\mathsf T}Y^{-1}y).
\tag{129.2}
$$
平移后 $y'=y+Yn$。又
$$
                      |a_{m,n}(z)|^2
                       =\exp(2\pi n^{\mathsf T}Yn+4\pi n^{\mathsf T}y).
$$
比较 $y'^{\mathsf T}Y^{-1}y'$ 与 $y^{\mathsf T}Y^{-1}y$，恰差 $2n^{\mathsf T}y+n^{\mathsf T}Yn$，故 (129.2) 在格作用下不变。取实势 $\phi=2\pi y^{\mathsf T}Y^{-1}y$，有 $\phi_{z_j\bar z_l}=\pi(Y^{-1})_{jl}$，因为 $\partial_{z_j}y_k=\delta_{jk}/(2i)$、$\partial_{\bar z_j}y_k=-\delta_{jk}/(2i)$。从而
$$
                    \frac{iF_L}{2\pi}=\frac i2
                       \sum_{j,l}(Y^{-1})_{jl}\,dz_j\wedge d\bar z_l.
\tag{129.3}
$$
这正是第 128.3 节主极化的 Riemann 形式。这里没有假设 (129.1) 等于上一章构造的格因子，只证明它定义的线丛有同一个整曲率类。

## 129.2　普通 theta 函数与级数收敛

定义
$$
              \theta(z;\Omega)=\sum_{k\in\mathbb Z^g}
                   \exp(\pi i k^{\mathsf T}\Omega k+2\pi i k^{\mathsf T}z).
\tag{129.4}
$$
对 $z$ 在任意紧集内，$\|y\|\le B$，并设 $Y$ 的最小特征值为 $\delta>0$，则每项绝对值不超过
$$
                \exp(-\pi\delta\|k\|^2+2\pi B\|k\|).
$$
当 $\|k\|$ 足够大时，此值不超过 $\exp(-\pi\delta\|k\|^2/2)$。整数格上后者的和有限，因为它分解成 $g$ 个一维 Gaussian 和。所以级数在紧集上一致绝对收敛，由全纯函数的局部一致极限定理，$\theta$ 整；乘任意有限次坐标微分引入的多项式因子仍由 Gaussian 支配，也可逐项微分。

平移 $m\in\mathbb Z^g$ 时，每项乘 $\exp(2\pi i k^{\mathsf T}m)=1$。平移 $\Omega n$ 时，将指数配方为
$$
   k^{\mathsf T}\Omega k+2k^{\mathsf T}\Omega n
                        =(k+n)^{\mathsf T}\Omega(k+n)-n^{\mathsf T}\Omega n .
$$
对求和指标重新命名得到 $\theta(z+\Omega n;\Omega)=a_{0,n}(z)\theta(z;\Omega)$。与整数平移相结合便满足 (129.1) 的全部格平移条件。因此 $\theta$ 为 $L$ 的全局全纯截面：覆盖空间上图像 $(z,\theta(z))$ 在作用下相容，恰好下降为截面。它不恒零，因为沿实基本环面积分其 Fourier 级数，仅常数项留下 $1$。

## 129.3　正幂截面基与精确维数

令 $\ell\ge1$ 为整数。$L^{\otimes\ell}$ 全纯截面对应该覆盖空间上的整函数 $f$，满足
$$
      f(z+m)=f(z),\qquad
      f(z+\Omega n)=e^{-\pi i\ell n^{\mathsf T}\Omega n
                                         -2\pi i\ell n^{\mathsf T}z}f(z).
\tag{129.5}
$$
整数周期性意味着 $f$ 下降到 $(\mathbb C^*)^g$ 上的全纯函数，其坐标为 $w_j=e^{2\pi i z_j}$；不同对数提升相差整数。因此由多复 Laurent 展开（第三章及第二十章），有
$$
                            f(z)=\sum_{k\in\mathbb Z^g}
                                        b_k e^{2\pi i k^{\mathsf T}z}.
$$
该展开在紧集合上一致绝对收敛且系数唯一。对 $z+\Omega n$ 使用这一展开，在 (129.5) 右侧作指标平移，比较 $e^{2\pi i k^{\mathsf T}z}$ 的系数得
$$
             b_{k+\ell n}
                   = e^{\pi i\ell n^{\mathsf T}\Omega n+
                                      2\pi i k^{\mathsf T}\Omega n}\, b_k .
\tag{129.6}
$$
由此每一个模 $\ell\mathbb Z^g$ 剩余类只需一个系数，函数空间维数至多为 $\ell^g$。

对每个剩余类 $r\in(\mathbb Z/\ell\mathbb Z)^g$，定义
$$
                  \theta_{\ell,r}(z;\Omega)=
                     \sum_{\substack{k\in\mathbb Z^g\\ k\equiv r\;(\mathrm{mod}\,\ell)}}
                         \exp\left(\frac{\pi i}{\ell}k^{\mathsf T}\Omega k
                                                   +2\pi i k^{\mathsf T}z\right).
\tag{129.7}
$$
它同样以 Gaussian 控制在紧集上一致绝对收敛。直接配方或按 (129.6) 核对，其系数满足平移递推，故是相应截面。不同 $r$ 的 Fourier 支持互不相交，各剩余类上的系数非零，因此这些截面线性无关，数目为 $\ell^g$。任意满足 (129.6) 的序列由每个剩余类内一个系数决定，故可用唯一线性组合匹配，得到精确基与维数
$$
                           h^0(T,L^{\otimes\ell})=\ell^g .
\tag{129.8}
$$
并且 $K_T$ 平凡，而 $L^{\otimes\ell}$ 曲率严格正，Kodaira 消失给 $H^q(T,L^{\otimes\ell})=0$ 对 $q>0$。维数公式因此也计算此线丛的全纯 Euler 示性数，而本证明没有借助一般的 Riemann–Roch 定理。

## 129.4　一维情形中的几何零点

当 $g=1,\Omega=\tau$、$\operatorname{Im}\tau>0$，普通 theta 函数在 $z_0=(1+\tau)/2$ 为零。代入 (129.4)，第 $k$ 项为 $(-1)^k\exp(\pi i\tau(k^2+k))$，与第 $-k-1$ 项指数相同、符号相反；在绝对收敛下配对求和，得到 $\theta(z_0)=0$。

事实上每个基本平行四边形（边界避开零点）内部有恰好一个零点，按重数计。设 $D$ 的两条边分别为 $1,\tau$，以正方向绕行，定义 $h=\theta'/\theta$。由 theta 平移公式得 $h(z+1)=h(z)$、$h(z+\tau)=h(z)-2\pi i$。沿两条 $\tau$ 平行边的积分相消，因为它们相差 $1$；沿底边与反向顶边的积分之和为 $\int_0^1 2\pi i\,dt=2\pi i$，故由一元辩值原理，内部零点总重数为 $1$（整函数无极点）。可选取这样的平行四边形：theta 不恒零，零点离散，格周期性意味着零点在环面上为有限个，平移切线使各边避开它们即可。对于正幂线丛，(129.5) 给同样论证的顶边差为 $2\pi i\ell$，所以任意非零截面在这一维情形中恰有 $\ell$ 个零点按重数计。

## 习题

<div data-mb-exercise="ch129-ex01">

**练习 129.1。** 当 $\Omega=i$ 时，写出 (129.4) 在实轴的 Fourier 级数，并求它在区间 $[0,1]$ 上的积分。解释求和与积分可交换的理由。

</div>

<div data-mb-exercise="ch129-ex02">

**练习 129.2。** 从 (129.5) 直接推出 (129.6)，并对 $\ell=2,g=1$ 列出偶数类、奇数类两个截面基的前三个非零 Fourier 指标（按从零开始的绝对值顺序即可）。

</div>

<div data-mb-exercise="ch129-ex03">

**练习 129.3。** 对 $g=2,\Omega=\operatorname{diag}(\tau_1,\tau_2)$，证明 $\theta(z;\Omega)$ 分解成两个一维 theta 函数的乘积，并计算 $L^{\otimes3}$ 的截面空间维数。

</div>

<div data-mb-exercise="ch129-ex04">

**练习 129.4。** 用 (129.4) 证明 $\theta(-z;\Omega)=\theta(z;\Omega)$，并说明对 $\theta_{\ell,r}$ 的反射作用将其变成哪个剩余类截面。

</div>

<div data-mb-exercise="ch129-ex05">

**练习 129.5。** 在一维情形中用辩值原理给出任意非零 $L^{\otimes\ell}$ 截面的零点总重数的证明。说明这一计数与 (129.3) 的曲率积分如何一致。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十九章)
