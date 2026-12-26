# 习题解答

## 第一章　过去的噪声怎样继续影响现在

<div data-mb-solution="sol-sv-01-window" data-mb-for="sv-01-window">

**1.1** 当 $0<t-s\le a$ 时，被积函数为一，其余时间为零。因此 $Z_t=W_t-W_{(t-a)_+}$，端点取值不影响积分。当 $a\le t$，对应的两个时间窗分别是 $(t-a,t]$ 与 $(t+h-a,t+h]$。用命题 1.1，协方差就是它们交集的长度，等于 $(a-h)_+$。当 $h\ge a$，这两个中心高斯读数不相关，因联合高斯性也彼此独立。

</div>

<div data-mb-solution="sol-sv-01-nonintegrable" data-mb-for="sv-01-nonintegrable">

**1.2** 用 Itô 等距并令 $r=t-s$，得

$$
\mathbb E|Z_t^{(\varepsilon)}|^2
=\int_\varepsilon^t r^{-2\alpha}\,dr
=\begin{cases}
\log(t/\varepsilon),&\alpha=1/2,\\[3pt]
(\varepsilon^{1-2\alpha}-t^{1-2\alpha})/(2\alpha-1),&\alpha>1/2 .
\end{cases}
$$

两类都随 $\varepsilon\downarrow0$ 趋于无穷。若在 $L^2$ 中有极限，则范数由三角不等式必保持有界，和方差发散矛盾。

</div>

<div data-mb-solution="sol-sv-01-scaling" data-mb-for="sv-01-scaling">

**1.3** 对任意适用的 $t,u$，在协方差公式中用 $s=cr$ 换元，得到

$$
\mathbb E[Z_{ct}Z_{cu}]
=\int_0^{c(t\wedge u)}(ct-s)^{-\alpha}(cu-s)^{-\alpha}\,ds
=c^{1-2\alpha}\mathbb E[Z_t Z_u].
$$

这就是两个过程在任意有限组时刻的相同协方差矩阵。两组读数都是零均值联合高斯，联合特征函数由该矩阵确定，故有限维分布相同。

</div>

<div data-mb-solution="sol-sv-01-brownian-correlation" data-mb-for="sv-01-brownian-correlation">

**1.4** 把 $W_u$ 写成被积函数为 $\mathbf1_{[0,u]}$ 的 Itô 积分。由等距的极化恒等式，

$$
\mathbb E[Z_t W_u]=\int_0^{t\wedge u} (t-s)^{-\alpha}\,ds
=\frac{t^{1-\alpha}-(t-t\wedge u)^{1-\alpha}}{1-\alpha}.
$$

当 $u=t>0$ 时，协方差为 $t^{1-\alpha}/(1-\alpha)$。标准差乘积为 $t^{1-\alpha}/\sqrt{1-2\alpha}$，所以相关系数等于 $\sqrt{1-2\alpha}/(1-\alpha)$。当 $\alpha$ 趋于 $0$，此数趋于 $1$。当 $\alpha$ 趋于 $1/2$，它趋于 $0$。

</div>

<div data-mb-solution="sol-sv-01-regularized-kernel" data-mb-for="sv-01-regularized-kernel">

**1.5** 等距把误差平方写成 $\int_0^t((r+\varepsilon)^{-\alpha}-r^{-\alpha})^2\,dr$。用 $r=\varepsilon v$，就得到 $\varepsilon^{1-2\alpha}$ 乘上定理 1.2 中从 $0$ 到 $t/\varepsilon$ 的积分。该积分在上限扩大到无穷时仍有限，故可以统一选取那一积分为 $C$。这还给出核本身在 $L^2(0,T)$ 中的精确量级上界。

</div>

## 第二章　当过去的状态也改变噪声权重

<div data-mb-solution="sol-sv-02-deterministic" data-mb-for="sv-02-deterministic">

**2.1** 取确定性连续过程 $X_t=x_0 e^{\mu t}$。由基本微积分，

$$
x_0+\int_0^t\mu x_0 e^{\mu s}\,ds=x_0+x_0(e^{\mu t}-1)=X_t.
$$

当 $\mu=0$，中间积分为零，同一等式仍成立。由于无随机积分且候选过程属于 $\mathcal X$，定理 2.2 的唯一性说明这就是所求解。

</div>

<div data-mb-solution="sol-sv-02-multiplicative" data-mb-for="sv-02-multiplicative">

**2.2** 方程是 $X_t=x_0+\int_0^t\nu X_s\,dW_s$。随机积分零均值，故 $\mathbb E X_t=x_0$。展开平方并用等距，

$$
m(t):=\mathbb E|X_t|^2=x_0^2+\nu^2\int_0^t m(s)\,ds.
$$

$X$ 的 $L^2$ 连续性给出 $m$ 连续，所以 $m$ 满足 $m'=\nu^2m$ 与 $m(0)=x_0^2$。乘以积分因子 $e^{-\nu^2t}$ 后导数为零，故 $m(t)=x_0^2e^{\nu^2 t}$。这也覆盖 $x_0=0$ 或 $\nu=0$。

</div>

<div data-mb-solution="sol-sv-02-explicit-weight" data-mb-for="sv-02-explicit-weight">

**2.3** 记 $v=1-2\alpha>0$。把定理中的积分上限扩大到无穷，用 $y=2\lambda r$ 得

$$
q_\lambda^2\le L_\sigma^2(2\lambda)^{-v}
\int_0^\infty e^{-y}y^{v-1}\,dy
=L_\sigma^2(2\lambda)^{-v}\Gamma(v).
$$

因此取 $\lambda=\tfrac12(4L_\sigma^2\Gamma(v))^{1/v}$ 即可。这样选在任何有限 $T$ 上都有效，因为扩大上限只会使上界变大。

</div>

<div data-mb-solution="sol-sv-02-forcing-stability" data-mb-for="sv-02-forcing-stability">

**2.4** 两个右侧映射在同一个输入上的差就是 $g-\widetilde g$。将两解之差分解为同映射不同输入和不同映射同输入，便得

$$
\|X-\widetilde X\|_\lambda
\le q_\lambda\|X-\widetilde X\|_\lambda+\|g-\widetilde g\|_\infty .
$$

移项给 $\|X-\widetilde X\|_\lambda\le (1-q_\lambda)^{-1}\|g-\widetilde g\|_\infty$。因为 $e^{-\lambda t}\ge e^{-\lambda T}$，一致均方范数差至多 $e^{\lambda T}(1-q_\lambda)^{-1}\|g-\widetilde g\|_\infty$。

</div>

<div data-mb-solution="sol-sv-02-nonlip" data-mb-for="sv-02-nonlip">

**2.5** 设 $X_t=(t-\theta)_+^2/4$，则 $b(X_s)=(s-\theta)_+/2$。若 $t\le\theta$，这项在积分区间恒为零。若 $t>\theta$，

$$
\int_0^t b(X_s)\,ds=\int_\theta^t(s-\theta)/2\,ds=(t-\theta)^2/4.
$$

因此这些确定性连续过程确实满足方程。不同的 $\theta$ 给出不同的开始上升时刻，故解不唯一。$b$ 在零点没有 Lipschitz 界，因为对 $z>0$，$|b(z)-b(0)|/z=z^{-1/2}$ 无界。这一条件正用于得到两候选过程的收缩系数。

</div>
