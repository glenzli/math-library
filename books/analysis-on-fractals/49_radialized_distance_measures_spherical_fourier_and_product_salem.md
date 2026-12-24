# 第四十九章　把所有差向量只记长度，为什么球面平均 Fourier 强度能够证明距离集有正长度

上一章通过乘积式的 Fourier 衰减控制 Minkowski 和集。距离集的形成则不是线性加法：得到差向量以后，还需忘掉方向、只保留长度。本章将这个非线性操作分解为差测度、旋转平均与径向坐标，证明距离分布的平方可积密度可以直接由球面平均 Fourier 强度控制。这样不仅能处理各方向具有统一 Salem 衰减的集合，还能处理每个坐标各自衰减、但沿某些坐标轴整体衰减较慢的乘积随机分形。

## 49.1 差测度与距离推前

设 $d\ge2$，$E\subset\mathbb R^d$ 为紧集，$\mu$ 是其上概率测度。令 $\widetilde\mu$ 是 $\mu$ 在 $x\mapsto-x$ 下的推前，定义差测度

$$
 \eta=\mu*\widetilde\mu .
$$

于是 $\eta$ 是概率测度，支撑包含于 $E-E$（若 $E$ 恰为 $\mu$ 支撑则相等），且

$$
 \widehat\eta(\xi)=|\widehat\mu(\xi)|^2.
 \tag{49.1}
$$

定义距离测度为 $\rho=(x\mapsto|x|)_*\eta$，即

$$
 \int_0^\infty\varphi(r)\,d\rho(r)
      =\iint\varphi(|x-y|)\,d\mu(x)d\mu(y).
 \tag{49.2}
$$

其支撑包含于距离集 $\mathcal D(E)=\{|x-y|:x,y\in E\}$，后者紧。若 $D=\operatorname{diam}E$，则 $\rho$ 支撑于 $[0,D]$。若能证明 $\rho$ 有非零 $L^2$ 密度，那么 $\mathcal D(E)$ 必有正 Lebesgue 长度。但仅知 $\eta$ 是非原子或具有正 Hausdorff 维数，并不足以直接推出非线性推前后的绝对连续性。

## 49.2 旋转平均后距离测度完全不变

记 $\sigma$ 为单位球面 $\mathbb S^{d-1}$ 的归一面积概率测度，记 $\kappa=|\mathbb S^{d-1}|$ 为未归一面积。定义 $\eta$ 的旋转平均或径向化测度 $\overline\eta$ 为

$$
 \int\psi(x)d\overline\eta(x)
   =\int_{\mathbb R^d}\int_{\mathbb S^{d-1}}
                       \psi(|y|\omega)\,d\sigma(\omega)\,d\eta(y).
 \tag{49.3}
$$

它将原来在每个半径上的全部质量均匀铺到同一个球面上。所以它和 $\eta$ 有完全相同的距离推前（令 $\psi(x)=\varphi(|x|)$ 立即可见），支撑仍在半径 $D$ 的闭球。

又因球面对旋转不变，对任意固定 $\xi,y$，

$$
 \int_{\mathbb S^{d-1}}
       e^{-2\pi i|y|\langle \xi,\omega\rangle}\,d\sigma(\omega)
 =\int_{\mathbb S^{d-1}}
       e^{-2\pi i|\xi|\langle y,\omega\rangle}\,d\sigma(\omega).
$$

当 $\xi$ 或 $y$ 为零时两边均为一；否则均只依赖两向量的长度乘积（将固定方向旋转到同一轴上）。由 Fubini 及 (49.1)，得到

$$
 \begin{aligned}
 \widehat{\overline\eta}(\xi)
 &=\int_{\mathbb S^{d-1}}\widehat\eta(|\xi|\omega)\,d\sigma(\omega)
   =G(|\xi|),\\
 G(r)&=\int_{\mathbb S^{d-1}}|\widehat\mu(r\omega)|^2\,d\sigma(\omega).
 \end{aligned}
 \tag{49.4}
$$

关键点是 $\overline\eta$ 的 Fourier 变换正是球面平均的非负平方强度，而不是原 Fourier 变换的简单绝对值。

## 49.3 球面平均强度的平方积分判据

**定理 49.1（距离测度的径向平方积分判据）。** 若

$$
 \boxed{\int_0^\infty G(r)^2 r^{d-1}\,dr<\infty,}
 \tag{49.5}
$$

则 $\rho$ 具有平方可积密度 $g$，且

$$
 \|g\|_{L^2(0,\infty)}^2
     \le\kappa^2 D^{d-1}\int_0^\infty G(r)^2 r^{d-1}dr .
 \tag{49.6}
$$

特别地距离集具有正 Lebesgue 长度。

**证明。** 由 (49.4) 和 $d$ 维极坐标，
$\|\widehat{\overline\eta}\|_{L^2(\mathbb R^d)}^2=\kappa\int_0^\infty G(r)^2r^{d-1}dr$ 有限。按第 48 章的 Plancherel 测度密度论证，$\overline\eta$ 有 $L^2$ 密度 $h$，且范数平方等于此式。因 $\overline\eta$ 支撑在半径 $D$ 的球内，$h$ 非负且几乎处处在球外为零。

对有界连续测试 $\varphi$，极坐标和 (49.3) 的距离不变性给

$$
 \int\varphi\,d\rho
   =\int_{\mathbb R^d}\varphi(|x|)h(x)\,dx
   =\int_0^D\varphi(r)\,
       \kappa r^{d-1}\left(\int_{\mathbb S^{d-1}}h(r\omega)d\sigma(\omega)\right)dr.
$$

所以括号前的整个乘积就是 $\rho$ 的密度 $g(r)$（零到 $D$ 之外取零）。因 $h$ 可积且平方可积，上述球面截面积分对几乎所有 $r$ 有定义。对球面概率测度应用 Cauchy–Schwarz，然后 $r^{d-1}\le D^{d-1}$，

$$
 \begin{aligned}
 \int_0^\infty g(r)^2dr
 &\le\kappa^2\int_0^D r^{2d-2}
                 \left(\int_{\mathbb S^{d-1}}|h(r\omega)|^2d\sigma\right)dr\\
 &\le\kappa D^{d-1}\|h\|_2^2,
 \end{aligned}
$$

代入先前 Plancherel 等式即得 (49.6)。最后 $g$ 非负、积分一，故
$1\le|\mathcal D(E)|^{1/2}\|g\|_2$，证明距离集正长度。证毕。

这一证明不需要先猜测距离测度的密度公式；径向化是先在 $d$ 维上获得密度再使用极坐标的合法步骤。这里研究未固定端点的距离分布 (49.2)，不是说每个或几乎每个固定点 $x$ 的钉住距离测度也一定有平方可积密度；后者需要另外的估计。

## 49.4 各方向均匀衰减与临界对数条件

若 $\mu$ 具有指数 $s>0$ 的 Fourier 衰减，

$$
 |\widehat\mu(\xi)|\le C(1+|\xi|)^{-s/2},
$$

则 $G(r)\le C^2(1+r)^{-s}$。低频由总质量一控制；对高频，(49.5) 的被积量至多为常数乘 $r^{d-1-2s}$。只要

$$
 s>d/2,
 \tag{49.7}
$$

积分有限。因此任何存在这样一份概率测度的紧集都具有正长度距离集。这尤其适用于 Fourier 维数严格大于 $d/2$ 的 Salem 集；由于严格不等式，只需取一个实际衰减指数大于 $d/2$，不要求取维数上确界的端点。

此外，若只能在临界幂次上控制球面平均强度，但有对数收益：

$$
 G(r)\le C r^{-d/2}(\log r)^{-\beta}\qquad (r\ge3),
$$

则高频积分被 $\int_3^\infty r^{-1}(\log r)^{-2\beta}\,dr$ 所控制，当 $\beta>1/2$ 时仍有限。这给一个临界幂次的充分条件。若 $\beta\le1/2$，仅这个上界的积分发散，不能断言实际 $G$ 必导致发散，也不能由这个估计保证距离集正长度。

这里的判据是 Fourier 球面平均强度的平方控制，而不是单凭 $E$ 的体积、覆盖数或 Hausdorff 维数；对一般没有 Salem 衰减的集合不能从 (49.7) 直接用 Hausdorff 维数替换 $s$，更没有证明一般 Falconer 距离集问题的最优阈值。

## 49.5 坐标轴衰减较弱的 Salem 乘积仍满足距离条件

取紧集 $A_i\subset\mathbb R$、概率测度 $\mu_i$ 支撑于 $A_i$，假设各自有一维衰减指数 $0<s_i<1$，

$$
 |\widehat\mu_i(v)|\le C_i(1+|v|)^{-s_i/2}.
$$

在 $\mathbb R^d$ 取 $E=A_1\times\cdots\times A_d$ 和乘积测度 $\mu=\mu_1\otimes\cdots\otimes\mu_d$。这时 Fourier 变换因子化，沿一个坐标轴只能利用该坐标的衰减，故一般不能直接说 $\mu$ 在所有方向都有指数 $\sum_i s_i$。然而对球面平均，由 $r>0$ 和 $\omega_i\ne0$，

$$
 G(r)\le \left(\prod_i C_i^2\right) r^{-\sum_i s_i}
       \int_{\mathbb S^{d-1}}\prod_{i=1}^d|\omega_i|^{-s_i}\,d\sigma(\omega).
 \tag{49.8}
$$

球面上某个坐标等于零的点集面积为零；需确认其附近的奇异因子可积。令 $S=\sum_i s_i<d$。因每个 $s_i<1$，由 Fubini，

$$
 \int_{\mathbb R^d} e^{-|x|^2}\prod_i |x_i|^{-s_i}\,dx
   =\prod_i\Gamma((1-s_i)/2)<\infty .
$$

另一方面极坐标分解给

$$
 \begin{aligned}
 \int_{\mathbb R^d} e^{-|x|^2}\prod_i|x_i|^{-s_i}dx
  &=\left(\int_0^\infty e^{-r^2}r^{d-1-S}dr\right)
       \kappa\int_{\mathbb S^{d-1}}\prod_i|\omega_i|^{-s_i}d\sigma\\
  &=\tfrac12\Gamma((d-S)/2)\kappa
       \int_{\mathbb S^{d-1}}\prod_i|\omega_i|^{-s_i}d\sigma.
 \end{aligned}
$$

因此球面积分恰为

$$
 \boxed{\int_{\mathbb S^{d-1}}\prod_i|\omega_i|^{-s_i}d\sigma
 =\frac{\Gamma(d/2)}{\pi^{d/2}\Gamma((d-S)/2)}
       \prod_i\Gamma((1-s_i)/2).}
 \tag{49.9}
$$

它严格为正且有限，式 (49.8) 遂给 $G(r)\le C' r^{-S}$。引入低频质量界后，定理 49.1 立即得到：

**推论 49.2（Salem 乘积距离集的正长度）。** 若各坐标的一维测度具有上述衰减，且 $\sum_i s_i>d/2$，则乘积集 $A_1\times\cdots\times A_d$ 的距离测度有 $L^2$ 密度，从而距离集有正长度。

**证明。** 由 (49.8)–(49.9)，高频处 $G(r)^2r^{d-1}\le C'^{\,2} r^{d-1-2S}$，因 $2S>d$，积分有限；低频由概率质量界控制。故满足 (49.5)，直接应用定理 49.1。证毕。

例如二维中取 $s_1=0.3,s_2=0.8$，和为 $1.1>1$。尽管第一个坐标衰减没有达到一维的一半，整体的球面平均仍足够快，故结论成立。这证明逐坐标强度之积的角平均比最坏坐标轴方向有更多信息；不能简单以最慢轴的衰减指数替代平均。

对于第四十六章的随机 Cantor Salem 集，各存活样本维数 $\delta_i\in(0,1)$，若 $\sum_i\delta_i>d/2$，可选严格低于各 $\delta_i$ 的 $s_i$ 保持这个严格不等式，从而在这些样本的 Fourier 结论成立时应用推论。与上章相同，这里无需额外假设不同坐标样本独立来证明确定性的 Fourier 因子化；乘积测度是由给定样本测度直接构造的，其概率因子化是测度的构造性质。

## 习题

<div data-mb-exercise="ch49-ex01">

**练习 49.1。** 在 $d=2$，若平面概率测度具有实际 Fourier 指数 $s=6/5$，它的球面平均强度满足怎样的高频估计？判断本章距离判据是否通过。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2。** 对 $d=3$，给定 $G(r)\le Cr^{-3/2}(\log r)^{-3/4}$（$r\ge3$），证明 (49.5) 的高频部分积分有限，并说明若对数指数恰改为 $1/2$ 会怎样。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3。** 在 $d=2$，若两个坐标衰减指数分别为 $s_1,s_2\in(0,1)$，写出 (49.9) 的常数。核对 $s_1=s_2=0$ 的连续极限与归一球面测度相符。

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4。** 三个一维随机 Salem 集维数分别为 $0.4,0.45,0.8$。能否选三个严格低于各维数的衰减指数让乘积集的距离判据成立？给一个具体选择，并说明为何不能从中断言所有钉住距离集皆有正长度。

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5。** 若 $\mu$ 的紧支撑直径为二、$d=2$，且 $\int_0^\infty G(r)^2r\,dr\le M$。由 (49.6) 给距离集长度的明确下界（$M>0$）。

</div>

[查看本章题解](SOLUTIONS.md#第四十九章)
