# 第四十五章　调和延拓的体积能量怎样变成球面的一阶谱能量：Steklov 谱与 Poisson 热迹

上一章证明单位球的调和延拓以 $r^\ell$ 缩放边界球谐模式。现在对调和函数的梯度平方进行体积积分，问其能量可以否只从边界的球谐系数读出。我们将用 Green 恒等式计算这一精确能量，证明调和延拓在固定边界值的所有光滑竞争者中使 Dirichlet 能量最小，并将边界法向导数识别为上一章 Poisson 半群的生成算子。其显式谱还给出热迹的闭式及小时间尺度，与球面通常热核的增长阶形成对照。

## 45.1　有限球谐展开的 Green 能量公式

沿用单位球 $\mathbb B^3$ 与其边界 $S^2$，取球面规范化面积测度 $d\sigma=dS/(4\pi)$。为使边界二次型系数一致，定义体积 Dirichlet 能量

$$
 \mathcal D(U)=\frac1{4\pi}\int_{\mathbb B^3}|\nabla U(z)|^2\,dz,
 \tag{45.1}
$$

对复调和函数的梯度取各分量模平方和。先令边界函数是有限球谐和 $f=\sum_{\ell=0}^L f_\ell$，其中 $f_\ell=\Pi_\ell f\in\mathcal H_\ell$。对应调和延拓为 $U(rx)=\sum_{\ell=0}^L r^\ell f_\ell(x)$。它是光滑调和多项式，在单位球外法向为径向，故

$$
 \partial_\nu U(x)=\partial_r U(rx)\big|_{r=1}
                         =\sum_{\ell=0}^L \ell f_\ell(x).
 \tag{45.2}
$$

由 Green 第一恒等式（复值时可对共轭函数应用），

$$
 \begin{aligned}
 \mathcal D(U)
 &=\int_{S^2}\overline{U(x)}\,\partial_\nu U(x)\,d\sigma(x)
       -\frac1{4\pi}\int_{\mathbb B^3}\overline U\,\Delta U\,dz\\
 &=\int_{S^2}\overline f
              \left(\sum_\ell\ell f_\ell\right)d\sigma
  =\sum_{\ell=0}^L\ell\|f_\ell\|_2^2 .
 \end{aligned}
 \tag{45.3}
$$

这里调和性使体积拉普拉斯项为零，球谐不同次数正交使所有交叉项相消。因此边界的零次平均完全不贡献梯度能量，第 $\ell$ 次能量系数正好为 $\ell$，而非球面梯度自伴算子的 $\ell(\ell+1)$。

## 45.2　一般平方可积边界的能量及闭二次型

对一般 $f\in L^2(S^2,\sigma)$，定义开球内调和函数为 (44.10) 的 Poisson 积分。核对任意固定 $r<1$ 有界；从 $f\in L^1$ 及上一章固体球谐展开，同样有局部一致收敛的调和多项式级数。并且其在任意小于单位球的闭球上可逐项求固定阶导数：例如在更大但仍小于单位球的闭球上，已知部分和一致收敛；对其调和差取内球的标准调和函数导数估计，给小闭球上导数一致收敛。该估计由均值性质或球 Poisson 积分的核微分直接得到，两个半径间的正距离提供一致常数。

取 $0<R<1$。在半径 $R$ 的球内使用 Green 恒等式；球面面积元为 $R^2dS$，且边界值和法向导数分别为

$$
 U(Rx)=\sum_\ell R^\ell f_\ell(x),\qquad
 \partial_r U(Rx)=\sum_{\ell\ge1}\ell R^{\ell-1}f_\ell(x).
$$

这些级数在球面处有足够收敛性以取内积，因 $R<1$，各指数因子及带 $\ell$ 因子均有界，正交级数平方可和。于是

$$
 \frac1{4\pi}\int_{\{\|z\|<R\}}|\nabla U|^2\,dz
       =R^2\sum_{\ell\ge1}\ell R^{2\ell-1}\|f_\ell\|_2^2
       =\sum_{\ell\ge1}\ell R^{2\ell+1}\|f_\ell\|_2^2 .
 \tag{45.4}
$$

令 $R\uparrow1$，左边由区域单调增加，右边每一项非负且不减趋于 $\ell\|f_\ell\|_2^2$；分别使用单调收敛（允许无限值）得如下结论。

**定理 45.1（球体调和 Dirichlet 能量的精确谱表示）。** 对任意平方可积边界函数，其 Poisson 调和延拓满足

$$
 \mathcal D(U)=\sum_{\ell=1}^\infty\ell\|\Pi_\ell f\|_2^2 ,
 \tag{45.5}
$$

双方都允许为 $+\infty$。特别定义域
$\{f:\sum_\ell\ell\|\Pi_\ell f\|_2^2<\infty\}$，以 $\|f\|_2^2+\mathcal D(U)$ 为范数平方时完备。

**证明。** 能量公式已由 (45.4) 的单调收敛得到。范数在球谐系数坐标中就是加权平方和 $\sum_\ell(1+\ell)\|\Pi_\ell f\|_2^2$，它是 Hilbert 空间范数，因此完备，有限球谐和显然稠密。证毕。

如果球面 Sobolev 范数按谱定义为

$$
 \|f\|_{H^{1/2}(S^2)}^2
       =\sum_{\ell\ge0}(1+\ell(\ell+1))^{1/2}
                                          \|\Pi_\ell f\|_2^2,
$$

那么 $1+\ell(\ell+1)\le(1+\ell)^2\le2(1+\ell(\ell+1))$ 对 $\ell\ge0$ 成立，所以这一范数与 $\|f\|_2^2+\mathcal D(U)$ 等价。因此调和延拓梯度平方可积的边界正是谱意义的 $H^{1/2}$ 空间。这里不需调用一般区域的迹定理，单位球和球谐给出一个直接的精确验证。

## 45.3　调和延拓为什么使固定边界的能量最小

对有限球谐边界值 $f$，调和延拓 $U$ 在闭球上光滑。设 $V$ 是任意在闭球上 $C^1$ 的函数并在边界等于同一个 $f$，记 $W=V-U$，则 $W$ 在边界为零。

**定理 45.2（Dirichlet 最小能量原理）。** 在上述竞争类中，

$$
 \mathcal D(V)=\mathcal D(U)+\mathcal D(W)\ge\mathcal D(U),
 \tag{45.6}
$$

且等号当且仅当 $V=U$。

**证明。** 展开梯度平方，

$$
 \mathcal D(V)=\mathcal D(U)+\mathcal D(W)
     +\frac{2}{4\pi}\operatorname{Re}\int_{\mathbb B^3}
                             \nabla\overline W\cdot\nabla U\,dz .
$$

由分部积分，这个交叉积分为
$\int_{S^2}\overline W\,\partial_\nu U\,dS-
\int_{\mathbb B^3}\overline W\,\Delta U\,dz$，两项分别因零边界及调和性而为零。因此得到精确分解。若取等，则连续的 $\nabla W$ 的平方积分零，所以每处梯度为零；球内连通使 $W$ 为常数，再由边界零值得 $W=0$。反向直接成立。证毕。

这个最小原理与球面上的谱公式结合，说明至少在上述光滑层面，有限球谐边界的最小体积梯度能量精确为 $\sum_\ell\ell\|f_\ell\|^2$。若要把最小性推广到所有 $H^1$ 竞争者和 Sobolev 边界迹，需要相应的零迹空间稠密性及迹定理；本节特意陈述可由经典分部积分完整证明的竞争类，而不未经论证扩大。

## 45.4　Dirichlet 到 Neumann 边界算子与 Steklov 谱

在有限球谐和上定义 $\Lambda f=\partial_\nu U|_{S^2}$，即调和延拓的外法向导数。由 (45.2)，

$$
 \Lambda f=\sum_\ell\ell\Pi_\ell f .
 \tag{45.7}
$$

由此可在全部平方可积球面函数上定义闭自伴谱算子，定义域

$$
 \operatorname{dom}\Lambda
 =\left\{f\in L^2:\sum_\ell\ell^2\|\Pi_\ell f\|_2^2<\infty\right\}.
 \tag{45.8}
$$

自伴性由正交基坐标中的实对角乘法得到：伴随定义逐个测试基向量，必须仍乘相同实数，而结果平方可和正是相同定义域条件。其广义二次型就是 (45.5)（算子定义域要求平方本征值加权，型定义域只需一次本征值加权）。

球面 Laplace–Beltrami 算子在 $\mathcal H_\ell$ 上本征值 $-\ell(\ell+1)$，故谱恒等式

$$
 \Lambda=\sqrt{-\Delta_{S^2}+\tfrac14I}-\tfrac12I
 \tag{45.9}
$$

成立，右侧按自伴谱平方根理解。因为
$\sqrt{\ell(\ell+1)+1/4}-1/2=\ell$，两个算子在所有球谐分量的本征值及所需定义域完全相同。

对应的 Steklov 边界本征值问题为：寻找球内非零调和函数 $U$，使 $\partial_\nu U=\lambda U$ 于球面（此处先在光滑闭球函数类讨论）。其边界本征值就是 $\ell=0,1,2,\ldots$，每个本征值的重数为 $2\ell+1$：每个 $\mathcal H_\ell$ 的固体调和延拓确实给解；反过来，若 $U$ 光滑到闭球，半径 $R<1$ 处法向导数的第 $\ell$ 次投影为 $\ell R^{\ell-1}f_\ell$（$\ell=0$ 为零）；令 $R\uparrow1$，由导数的边界连续性，各投影在 $L^2$ 中趋于边界法向导数的对应投影 $\ell f_\ell$。所以本征值方程逐层成为 $(\ell-\lambda)f_\ell=0$，非零边界只能位于某一个对应本征值的层，否则整个边界为零进而由唯一调和延拓得 $U=0$。

还可将上一章 $T_\tau$ 识别为 $e^{-\tau\Lambda}$，因为它在每个 $\mathcal H_\ell$ 上乘以 $e^{-\tau\ell}$。对 $f\in\operatorname{dom}\Lambda$，

$$
 \lim_{\tau\downarrow0}\frac{T_\tau f-f}{\tau}=-\Lambda f
                                    \quad\text{在 }L^2\text{ 中}.
$$

逐分量极限由 $|(e^{-\tau\ell}-1)/\tau|\le\ell$ 支配，并使用定义域的平方和条件。故 Poisson 半群的生成元确实是边界 Dirichlet 到 Neumann 算子的负值，而非球面通常的 Laplace 算子。

## 45.5　Poisson 半群的精确热迹及谱尺度

对 $\tau>0$，$T_\tau=e^{-\tau\Lambda}$ 的迹为

$$
 \Theta_P(\tau)=\operatorname{tr}T_\tau
       =\sum_{\ell=0}^\infty(2\ell+1)e^{-\tau\ell}.
$$

令 $r=e^{-\tau}$，由上一章的级数求和或几何级数微分，

$$
 \Theta_P(\tau)=\frac{1+e^{-\tau}}
                        {(1-e^{-\tau})^2}.
 \tag{45.10}
$$

该迹有限，并等于上一章核的常数对角值在规范化球面上的积分：

$$
 \int_{S^2}K_{e^{-\tau}}(x,x)\,d\sigma(x)
  =\frac{1+e^{-\tau}}{(1-e^{-\tau})^2}.
$$

当 $\tau\downarrow0$，$1-e^{-\tau}\sim\tau$、分子趋二，所以

$$
 \Theta_P(\tau)\sim 2\tau^{-2}.
 \tag{45.11}
$$

和第43章通常球面热迹 $\sum(2\ell+1)e^{-t\ell(\ell+1)}\sim t^{-1}$ 相比，Poisson 算子的小时间迹阶为 $\tau^{-2}$，反映边界生成算子的谱值 $\ell$ 只按一次增长，而 Laplace 算者按二次增长。两个迹具有相同的重数结构，但指数作用于不同的谱尺度。

此外 $\Lambda$ 的第一非零本征值为一，其对应空间为三个线性坐标球谐函数。由 (45.5)，对所有有限能量边界值

$$
 \|f-\Pi_0 f\|_2^2\le\mathcal D(U),
$$

且等号恰为 $f$ 只含零次和一次球谐分量。这与上一章 $\|\mathcal P_r f\|_2\le r\|f\|_2$ 在零均值空间的最优衰减率相一致。

**小结。** 通过 Green 恒等式，边界球谐的次数 $\ell$ 精确决定固体调和延拓能量，定义域等于谱 $H^{1/2}$。调和性还给固定光滑边界的 Dirichlet 能量正交分解和最小性。边界法向导数是一次增长的 Steklov 算子，恰为 Poisson 半群的非负生成算子，并具有可直接求和的小时间热迹。

## 习题

<div data-mb-exercise="ch45-ex01">

令 $f(x)=x_3$。求其调和延拓 $U(z)$、球内 Dirichlet 能量 (45.1) 和 $\Lambda f$，并用球面坐标平方平均值核查 (45.3)。

</div>

<div data-mb-exercise="ch45-ex02">

设 $f=f_0+f_2+f_4$ 为零、二、四次球谐分量，且三者的平方 $L^2(\sigma)$ 范数分别为 $1,3,2$。计算 $\mathcal D(U)$、$\|\Lambda f\|_2^2$ 和半径 $R=1/2$ 内的归一化体积能量。

</div>

<div data-mb-exercise="ch45-ex03">

取球面零边界竞争函数 $W(z)=1-\|z\|^2$ 与调和函数 $U(z)=z_3$。直接核算交叉梯度积分为零，计算 $V=U+W$ 的能量与 $U$ 能量的差。

</div>

<div data-mb-exercise="ch45-ex04">

令 $\tau=\log2$，求 Poisson 热迹 $\Theta_P(\tau)$ 及其核对角值，并与直接求级数 $\sum_{\ell\ge0}(2\ell+1)2^{-\ell}$ 相核对。

</div>

<div data-mb-exercise="ch45-ex05">

设 $f$ 仅有一次和二次球谐分量 $f_1,f_2$。若 $\|f_1\|_2=\|f_2\|_2=1$，计算 $\|T_\tau f\|_2^2$、$\mathcal D$ 对应 Poisson 延拓 $T_\tau f$ 的能量，并验证范数平方的导数等于负两倍该能量。

</div>
