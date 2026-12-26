# 习题解答

## 第一章

<div data-mb-solution="uniform-ball-half-radius-answer" data-mb-for="uniform-ball-half-radius">

**1.1　中途的质量、引力和压力。** 均匀球内 $m(r)/M=(r/R)^3$，故在 $r=R/2$ 处质量比为 $1/8$。由 $g(r)=GMr/R^3$，引力比为 $1/2$。用 (1.5) 在 $r=0$ 和 $r=R/2$ 处相减，得

$$
P_{\mathrm c}-P(R/2)=\frac{3GM^2}{8\pi R^4}\cdot\frac14
=\frac{3GM^2}{32\pi R^4}.
$$

提高 $P_{\mathrm s}$ 只会让整条压力曲线加上同一个常数。两个质量与引力的比值以及两点压力差都保持原值。

</div>

<div data-mb-solution="outward-growing-density-answer" data-mb-for="outward-growing-density">

**1.2　压强下降而密度上升。** 写 $x=r/R$，则 $m(r)=4\pi aR^3(x^3/3+x^5/5)$。使 $m(R)=4\pi\bar\rho R^3/3$，得到 $a=5\bar\rho/8$。中心超额压力为

$$
\begin{aligned}
P_{\mathrm c}-P_{\mathrm s}
&=4\pi G a^2R^2\int_0^1 (x/3+x^3/5)(1+x^2)\,\mathrm dx\\
&=4\pi G a^2R^2\left(\frac16+\frac{2}{15}+\frac1{30}\right)
=\frac{4\pi}{3}G a^2 R^2 .
\end{aligned}
$$

除以均匀球的中心超额压力 $2\pi G\bar\rho^2R^2/3$，得到 $2(a/\bar\rho)^2=25/32$。密度向外上升和密度均匀两种情形都有 $m(r)\rho(r)>0$ 于 $0<r<R$，所以压力都严格递减。

</div>

<div data-mb-solution="enclosed-mass-coordinate-answer" data-mb-for="enclosed-mass-coordinate">

**1.3　改用质量作坐标。** 因 $m'(r)=4\pi r^2\rho(r)>0$，$m$ 将 $(0,R)$ 严格递增地映到 $(0,M)$，逆函数 $r(\mu)$ 可微。应用链式法则，

$$
\frac{\mathrm d(P\circ r)}{\mathrm d\mu}(\mu)
=\frac{P'(r(\mu))}{m'(r(\mu))}
=-\frac{G\mu}{4\pi r(\mu)^4}.
$$

若 $A=4\pi\rho_{\mathrm c}/3$，则 $\mu=A r^3(1+o(1))$，所以 $r(\mu)=(\mu/A)^{1/3}(1+o(1))$。代入得主项 $-GA^{4/3}\mu^{-1/3}/(4\pi)$。虽然后一导数趋于负无穷，乘回 $m'(r)\sim4\pi\rho_{\mathrm c}r^2$ 即得 $P'(r)\sim-GA\rho_{\mathrm c}r$，趋于零。区别来自质量坐标在中心缩得比半径快。

</div>

<div data-mb-solution="central-point-mass-answer" data-mb-for="central-point-mass">

**1.4　把点质量放在中心。** 由 $\rho(0)=\rho_{\mathrm c}>0$ 及连续性，可取 $0<\delta<R$，使 $0\le s\le\delta$ 时 $\rho(s)\ge\rho_{\mathrm c}/2$。沿压力方程积分，对 $0<r<\delta$ 有

$$
P(r)-P(\delta)
=\int_r^\delta\frac{G(m_\bullet+m(s))\rho(s)}{s^2}\,\mathrm ds
\ge\frac{Gm_\bullet\rho_{\mathrm c}}{2}
\left(\frac1r-\frac1\delta\right).
$$

$P(\delta)$ 有限，且右端随 $r\downarrow0$ 趋于正无穷。点质量产生的 $r^{-2}$ 项在中心无法被连续密度的累积质量抵消。

</div>

<div data-mb-solution="central-pressure-fourth-order-answer" data-mb-for="central-pressure-fourth-order">

**1.5　压力的四阶项。** 先把密度展开代入质量积分，

$$
m(r)=4\pi\left(\frac{\rho_{\mathrm c}}3r^3+\frac a5 r^5\right)+o(r^5).
$$

其余项来自积分 $s^4\varepsilon(s)$，其中 $\varepsilon(s)\to0$，绝对值至多为 $(r^5/5)\sup_{0<s\le r}|\varepsilon(s)|$ 乘以 $4\pi$。再除以 $r^2$ 并乘以 $G\rho(r)$，得到

$$
-P'(r)=4\pi G
\left(\frac{\rho_{\mathrm c}^2}{3}r
+\frac{8\rho_{\mathrm c}a}{15}r^3\right)+o(r^3).
$$

这里 $8/15=1/5+1/3$，分别来自质量的五阶项与密度的二阶项。积分 $o(r^3)$ 时用同样的上确界控制，有

$$
P(r)=P_{\mathrm c}
-\frac{2\pi}{3}G\rho_{\mathrm c}^2r^2
-\frac{8\pi}{15}G\rho_{\mathrm c}a r^4
+o(r^4).
$$

</div>

## 第二章

<div data-mb-solution="polytropic-center-fourth-order-answer" data-mb-for="polytropic-center-fourth-order">

**2.1　中心解的四阶系数。** 由正实幂在 $1$ 处可微，$\theta(t)^n=1-nt^2/6+o(t^2)$。代入 (2.3)，

$$
\int_0^\xi t^2\theta(t)^n\,\mathrm dt
=\frac{\xi^3}{3}-\frac{n\xi^5}{30}+o(\xi^5),
\qquad
\theta'(\xi)=-\frac{\xi}{3}+\frac{n\xi^3}{30}+o(\xi^3).
$$

积分各余项时，把小量写成相应的幂乘趋零函数，用通向中心的小区间上的上确界控制。再从零积分，得到

$$
\theta(\xi)=1-\frac{\xi^2}{6}+\frac{n\xi^4}{120}+o(\xi^4).
$$

</div>

<div data-mb-solution="index-one-recover-parameters-answer" data-mb-for="index-one-recover-parameters">

**2.2　给定质量和半径的 $n=1$ 星。** 由 $R=\pi\alpha$ 和 $\alpha^2=K/(2\pi G)$，有 $K=2GR^2/\pi$。由 $M=4\pi^2\rho_{\mathrm c}\alpha^3$，有 $\rho_{\mathrm c}=\pi M/(4R^3)$。代入中心状态方程得到

$$
P_{\mathrm c}=K\rho_{\mathrm c}^2=\frac{\pi GM^2}{8R^4}.
$$

零外压均匀球的中心压力为 $3GM^2/(8\pi R^4)$，所以比值为 $\pi^2/3$。

</div>

<div data-mb-solution="index-five-mass-fraction-answer" data-mb-for="index-five-mass-fraction">

**2.3　无有限星面的星体，多少质量在内层？** 无量纲质量函数为

$$
-\xi^2\theta'(\xi)=\frac{\xi^3}{3}(1+\xi^2/3)^{-3/2}.
$$

在 $\xi=\sqrt{3}$ 时它等于 $\sqrt{3}/2^{3/2}$，在无穷远趋于 $\sqrt{3}$。换回有量纲质量时两者乘以相同的 $4\pi\rho_{\mathrm c}\alpha^3$，所以所求比例为 $2^{-3/2}$。此外

$$
\rho(r)=\rho_{\mathrm c}(1+\xi^2/3)^{-5/2}
\sim 3^{5/2}\rho_{\mathrm c}\xi^{-5}.
$$

</div>

<div data-mb-solution="polytrope-density-rescaling-answer" data-mb-for="polytrope-density-rescaling">

**2.4　中心密度增至八倍。** (2.5) 给出新旧半径比 $8^{(1-n)/(2n)}$ 和新旧质量比 $8^{(3-n)/(2n)}$。分别代入有

| $n$ | 半径比 | 质量比 |
| --- | --- | --- |
| $1$ | $1$ | $8$ |
| $3/2$ | $1/\sqrt{2}$ | $2\sqrt{2}$ |
| $3$ | $1/2$ | $1$ |

当 $n=1$，固定 $K$ 已经定出长度尺度。当 $n=3$，密度的增幅与体积的缩减恰好抵消。

</div>

<div data-mb-solution="polytropic-surface-leading-order-answer" data-mb-for="polytropic-surface-leading-order">

**2.5　有限星面附近的幂次。** 命题 2.2 给出 $\theta'(\xi_1)=-\omega_1/\xi_1^2<0$。因此由单侧导数，

$$
\theta(r/\alpha)
=\frac{\omega_1}{\alpha\xi_1^2}(R-r)+o(R-r).
$$

把这个正首项的系数记为 $b=\omega_1/(\alpha\xi_1^2)$，再使用定义式，得到

$$
\rho(r)\sim \rho_{\mathrm c} b^n(R-r)^n,\qquad
P(r)\sim K\rho_{\mathrm c}^{1+1/n}b^{n+1}(R-r)^{n+1}.
$$

将 $\theta(r/\alpha)$ 除以 $b(R-r)$ 的结果趋于 $1$，因此对两个正实幂，取幂后的比值也趋于 $1$。

</div>

## 第三章

<div data-mb-solution="index-one-gravitational-energy-answer" data-mb-for="index-one-gravitational-energy">

**3.1　求 $n=1$ 星的引力能。** 代入 $P=K\rho_{\mathrm c}^2(\sin\xi/\xi)^2$ 与 $\mathrm dV=4\pi\alpha^3\xi^2\,\mathrm d\xi$，有

$$
\Pi=4\pi K\rho_{\mathrm c}^2\alpha^3\int_0^\pi \sin^2\xi\,\mathrm d\xi
=2\pi^2K\rho_{\mathrm c}^2\alpha^3.
$$

由 $P_{\mathrm s}=0$，$W=-3\Pi$。用 $K=2\pi G\alpha^2$ 得 $W=-12\pi^3G\rho_{\mathrm c}^2\alpha^5$。用 $M=4\pi^2\rho_{\mathrm c}\alpha^3$、$R=\pi\alpha$ 得 $GM^2/R=16\pi^3G\rho_{\mathrm c}^2\alpha^5$。因此

$$
W=-\frac34\frac{GM^2}{R}.
$$

</div>

<div data-mb-solution="finite-homologous-energy-changes-answer" data-mb-for="finite-homologous-energy-changes">

**3.2　压至一半与胀至两倍。** 此时 $s=2$ 且 $W=-2U$，所以 $E/U=\lambda^{-2}-2\lambda^{-1}$。由 $E(1)=-U$ 可写成

$$
E(\lambda)-E(1)=U(\lambda^{-1}-1)^2.
$$

在 $\lambda=1/2$ 时，差值为 $U$；在 $\lambda=2$ 时，差值为 $U/4$。在这两个尺度上，压缩到一半所需的能量增加是放大到两倍的四倍。

</div>

<div data-mb-solution="soft-adiabatic-scaling-limits-answer" data-mb-for="soft-adiabatic-scaling-limits">

**3.3　较软响应的两个端点。** $s=3/5$，所以 $E(1)/U=1-s=2/5$，且 $E''(1)/U=s(s-1)=-6/25$。当 $\lambda\downarrow0$，写成

$$
E(\lambda)=U\lambda^{-1}(\lambda^{1-s}-s)
$$

可知括号趋于负常数 $-s$，故 $E(\lambda)\to-\infty$。当 $\lambda\to\infty$，写成 $U\lambda^{-s}(1-s\lambda^{s-1})$。括号趋于 $1$，正因子 $\lambda^{-s}$ 趋于零，所以能量从正侧趋于零。

</div>

<div data-mb-solution="constant-exterior-pressure-variation-answer" data-mb-for="constant-exterior-pressure-variation">

**3.4　固定外压的体积功。** 有 $W=3P_{\mathrm s}V-3\Pi=3P_{\mathrm s}V-sU$。于是一次求导得

$$
\mathcal E'(1)=-sU-W+3P_{\mathrm s}V=0.
$$

二次求导得

$$
\mathcal E''(1)=s(s+1)U+2W+6P_{\mathrm s}V
=s(s-1)U+12P_{\mathrm s}V .
$$

$\gamma=4/3$ 对应 $s=1$。此时 $\mathcal E''(1)=12P_{\mathrm s}V>0$，所以该外压模型在同形缩放方向有严格局部极小。

</div>

<div data-mb-solution="homologous-acceleration-mismatch-answer" data-mb-for="homologous-acceleration-mismatch">

**3.5　各壳能否按一个尺度一起加速？** 对有量纲的缩放后半径求导得 $P_\lambda'(\lambda r)=\lambda^{-3\gamma-1}P'(r)$。因此，利用原始静力平衡，

$$
\begin{aligned}
a_\lambda(\lambda r)
&=-\frac{P'_\lambda(\lambda r)}{\rho_\lambda(\lambda r)}
-\frac{Gm(r)}{\lambda^2r^2}\\
&=\left(\lambda^{2-3\gamma}-\lambda^{-2}\right)\frac{Gm(r)}{r^2}.
\end{aligned}
$$

若所有质量壳具有 $\lambda''r$ 型加速度，则 $a_\lambda(\lambda r)/r$ 在 $0<r<R$ 中恒定。当 $\gamma\ne4/3$ 且 $\lambda\ne1$，括号非零，故 $m(r)/r^3$ 必须恒定。若其常值为 $C$，对 $m(r)=Cr^3$ 求导并用 $m'=4\pi r^2\rho$，得到 $\rho(r)=3C/(4\pi)$。由连续性密度在内部恒定。反之，均匀密度使此瞬时加速度除以 $r$ 的值与壳无关。

</div>
