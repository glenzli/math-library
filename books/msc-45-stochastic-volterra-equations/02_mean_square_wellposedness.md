# 第二章　当过去的状态也改变噪声权重

第一章在每个时刻按事先给定的核为过去噪声加权。现在让进入积分的强度也依赖当时的状态。求一个时刻的状态便需要知道整段过去，而过去的状态自己也由同一规则决定。若系数对状态的反应有一致界，把这个规则反复用于两条候选轨迹时，给较晚时刻施加指数权重可以使两条轨迹越改越接近。

## 2.1 方程与候选过程

沿用[第一章](01_stochastic_convolution_and_memory.md)的过滤概率空间和布朗运动。给定实值确定性核 $a\in L^1(0,T)$、$k\in L^2(0,T)$，均取 Borel 代表。另给定连续函数 $g:[0,T]\to\mathbb R$ 和全局 Lipschitz 函数 $b,\sigma:\mathbb R\to\mathbb R$，后两者的 Lipschitz 常数分别为 $L_b,L_\sigma$。考虑方程

$$
X_t=g(t)+\int_0^t a(t-s)b(X_s)\,ds
+\int_0^t k(t-s)\sigma(X_s)\,dW_s,\qquad 0\le t\le T.
$$

这里的解是映射 $t\mapsto X_t\in L^2(\Omega)$，它关于这个范数连续，且 $X_t$ 属于 $L^2(\Omega,\mathcal F_t,\mathbb P)$。方程要求在每个固定 $t$ 作为 $L^2(\Omega)$ 中的等式成立。记候选映射的空间为 $\mathcal X$。对 $\lambda\ge0$，使用范数

$$
\|X\|_\lambda=\sup_{0\le t\le T}e^{-\lambda t}\|X_t\|_{2,\Omega}.
$$

因权重介于 $e^{-\lambda T}$ 和 $1$ 之间，这与一致范数等价。$\mathcal X$ 在一致范数下完备：一个 Cauchy 列逐时刻在 $L^2$ 中收敛，并且是一致收敛，所以极限对时间仍连续。对给定 $t$，$L^2(\mathcal F_t)$ 是闭子空间，因为一个在 $L^2$ 中收敛的序列可取几乎处处收敛的子列，所得等价类仍有 $\mathcal F_t$ 可测代表。因此极限仍属于 $\mathcal X$。

**引理 2.1（可预测代表）。** 每个 $X\in\mathcal X$ 都有可预测过程 $\widetilde X$，对每个固定 $t$，$\widetilde X_t$ 代表 $X_t$。

**证明。** 在有限时间网格上选各网格点的 $\mathcal F_t$ 可测代表。每个区间 $(s_j,s_{j+1}]$ 上用其左端 $s_j$ 的随机变量，在 $0$ 用 $X_0$ 的代表，得到一个可预测阶梯过程。$X$ 在紧时段上关于 $L^2$ 一致连续，因而可使网格逐个变细，让第 $n$ 个阶梯过程 $X^{(n)}$ 满足 $\sup_t\|X_t^{(n)}-X_t\|_{2,\Omega}\le2^{-n}$。对每个固定 $t$，由 Markov 不等式，

$$
\mathbb P\bigl(|X_t^{(n)}-X_t|>2^{-n/2}\bigr)\le2^{-n}.
$$

这些概率可求和，故在每个固定时刻，阶梯值几乎必然趋于一个代表 $X_t$。在点态极限存在的位置取极限，其他位置取零。这一过程可预测，因为取极限和判定实数序列是否收敛都只用可数次可测运算。$\square$

因此可用这些代表做方程中的积分。两个此类代表在每个固定时刻几乎处处相等，由 Tonelli 定理在时间与概率的乘积测度下也几乎处处相等，代入两种积分得到同一 $L^2$ 元素。对每个 $X\in\mathcal X$，$B_X=\sup_s\|b(X_s)\|_{2,\Omega}$ 和 $S_X=\sup_s\|\sigma(X_s)\|_{2,\Omega}$ 有限，因为 Lipschitz 函数至多线性增长。

<a id="stochastic-volterra-weighted-contraction"></a>

## 2.2 用指数权重得到收缩

**定理 2.2（有限时域的均方适定性）。** 在上述假设下，方程在 $\mathcal X$ 中有唯一解。由任意 $X^{(0)}\in\mathcal X$ 出发反复将右侧代入，迭代在 $\mathcal X$ 的任一固定加权范数下收敛到该解。

**证明。** 记代入右侧所得映射为 $\mathcal V X$。$s\mapsto b(X_s)$ 关于 $L^2$ 范数连续，乘以 Borel 核后强可测，因此确定性积分作为 $L^2(\Omega)$ 值积分有定义，其范数至多 $B_X\|a\|_1$。随机积分由 Itô 等距有定义，其 $L^2$ 范数至多 $S_X\|k\|_2$。两积分都对 $\mathcal F_t$ 可测，因为在 $[0,t]$ 上取的值只使用 $\mathcal F_s\subseteq\mathcal F_t$ 的信息。可在闭子空间 $L^2(\mathcal F_t)$ 内计算确定性积分，随机积分则由其构造适应。

为证时间连续，把 $a,k$ 延为 $\mathbb R$ 上的零扩张，在 $s\in[0,T]$ 上积分。比较 $t$ 与 $u$，两种积分的 $L^2(\Omega)$ 差分别由 Minkowski 不等式和等距控制为

$$
B_X\|a(t-\cdot)-a(u-\cdot)\|_{L^1(\mathbb R)},\qquad
S_X\|k(t-\cdot)-k(u-\cdot)\|_{L^2(\mathbb R)} .
$$

这两个量随 $u\to t$ 趋于零。$L^p(\mathbb R)$ 中平移连续可先对连续紧支函数验证，再用它们在 $L^p$ 中稠密推广。加上 $g$ 连续，得 $\mathcal V X\in\mathcal X$。

写 $D=\|X-Y\|_\lambda$。对确定性积分的差，在时刻 $t$ 乘 $e^{-\lambda t}$ 后，

$$
e^{-\lambda t}\left\|\int_0^t a(t-s)\bigl(b(X_s)-b(Y_s)\bigr)\,ds\right\|_{2,\Omega}
\le L_b D\int_0^T e^{-\lambda r}|a(r)|\,dr .
$$

对随机积分的差，先由等距平方，再用 $\|X_s-Y_s\|_{2,\Omega}\le e^{\lambda s}D$，得到

$$
e^{-\lambda t}\left\|\int_0^t k(t-s)\bigl(\sigma(X_s)-\sigma(Y_s)\bigr)\,dW_s\right\|_{2,\Omega}
\le L_\sigma D\left(\int_0^T e^{-2\lambda r}|k(r)|^2\,dr\right)^{1/2}.
$$

把两项相加后对 $t$ 取上确界，得到 $\|\mathcal V X-\mathcal V Y\|_\lambda\le q_\lambda D$，其中

$$
q_\lambda=L_b\int_0^T e^{-\lambda r}|a(r)|\,dr
+L_\sigma\left(\int_0^T e^{-2\lambda r}|k(r)|^2\,dr\right)^{1/2}.
$$

两个积分均由其无权可积项支配，且对 $r>0$ 权重趋零。所以 $q_\lambda\to0$ 当 $\lambda\to\infty$。选 $q_\lambda<1$，相邻迭代差依次至多乘上 $q_\lambda$，几何级数给出 Cauchy 性。由完备性和 $\mathcal V$ 的 Lipschitz 连续性，极限是解。两解之距至多为其自身乘 $q_\lambda$，故为零。加权范数之间等价，因此同一迭代在所述每种固定范数下都收敛。$\square$

例如，$a=1$、$k(r)=r^{-\alpha}$ 且 $0<\alpha<1/2$ 时，两核分别在 $L^1$ 和 $L^2$，对每个有限时域都可以选出一个有效权重。若 $\sigma$ 等于常数 $\sigma_0$、$b=0$ 且 $g=0$，解是 $\sigma_0 Z_t$，其中 $Z_t$ 为第一章的随机卷积。如果状态反应带来反馈，均方定理仍直接给出解和迭代方式。

<a id="stochastic-volterra-kernel-stability"></a>

## 2.3 截断或近似核时解改变多少

**定理 2.3（核的稳定性）。** 固定 $b,\sigma,W$。设 $a_n\to a$ 于 $L^1(0,T)$、$k_n\to k$ 于 $L^2(0,T)$，且连续 $g_n$ 一致趋于 $g$。令 $X^{(n)}$、$X$ 分别为相应方程的解，则 $X^{(n)}\to X$ 一致于时间的 $L^2(\Omega)$ 范数。

**证明。** 先固定使原方程收缩系数 $q_\lambda<1$ 的 $\lambda$。记第 $n$ 个方程的映射为 $\mathcal V_n$，相应系数为 $q_{\lambda,n}$。因为权重至多为一，由三角不等式

$$
|q_{\lambda,n}-q_\lambda|
\le L_b\|a_n-a\|_1+L_\sigma\|k_n-k\|_2 .
$$

所以从某个 $n$ 开始，所有这些系数由一个 $q_*<1$ 控制。把两个映射用在同一个原解 $X$ 上，应用确定性积分界和 Itô 等距，得到

$$
\|\mathcal V_n X-\mathcal V X\|_\lambda
\le \|g_n-g\|_\infty+B_X\|a_n-a\|_1+S_X\|k_n-k\|_2 .
$$

由于 $X^{(n)}=\mathcal V_nX^{(n)}$、$X=\mathcal V X$，将两解之差拆成 $\mathcal V_nX^{(n)}-\mathcal V_nX$ 与 $\mathcal V_nX-\mathcal V X$。第一项范数至多 $q_*\|X^{(n)}-X\|_\lambda$，移项即可得到用上式右端除以 $1-q_*$ 的误差界。右端趋零，范数等价给出结论。$\square$

第一章习题 1.5 中把 $r^{-\alpha}$ 换成 $(r+\varepsilon)^{-\alpha}$ 时，两个核的 $L^2$ 差显式受 $\varepsilon^{1/2-\alpha}$ 控制。对状态相关的 $\sigma$，只要其他数据固定且满足定理假设，同一量级仍控制解的均方范数误差，其中常数可以依赖原解的 $S_X$ 和所选权重。

## 习题

<div data-mb-exercise="sv-02-deterministic">

**2.1　常核的确定性方程。** 令 $g(t)=x_0$、$a=1$、$b(z)=\mu z$ 且 $\sigma=0$，其中 $\mu\in\mathbb R$。写出定理 2.2 的解，直接核验积分等式。

</div>

<div data-mb-exercise="sv-02-multiplicative">

**2.2　常核和乘性噪声。** 令 $g(t)=x_0$、$b=0$、$k=1$ 与 $\sigma(z)=\nu z$。直接用零均值与 Itô 等距求解的均值和二阶矩。

</div>

<div data-mb-exercise="sv-02-explicit-weight">

**2.3　给幂次核选一个具体权重。** 令 $b=0$、$k(r)=r^{-\alpha}$、$0<\alpha<1/2$，且 $L_\sigma>0$。用 $\Gamma(v)=\int_0^\infty e^{-r}r^{v-1}\,dr$ 找一个显式的 $\lambda>0$，使定理 2.2 的收缩系数不超过 $1/2$。

</div>

<div data-mb-exercise="sv-02-forcing-stability">

**2.4　只改自由项。** 固定 $a,k,b,\sigma,W$，把 $g$ 改为连续函数 $\widetilde g$。给定 $q_\lambda<1$，求两解的 $\|\cdot\|_\lambda$ 差及一致均方范数差关于 $\|g-\widetilde g\|_\infty$ 的上界。

</div>

<div data-mb-exercise="sv-02-nonlip">

**2.5　只剩连续性时的多解。** 令 $g=0$、$a=1$、$\sigma=0$，并把 $b$ 改为 $b(z)=\sqrt{z_+}$，其中 $z_+=\max(z,0)$。对每个 $\theta\in[0,T]$ 验证 $X_t=(t-\theta)_+^2/4$ 是解，指出定理 2.2 的哪一个条件在这里失效。

</div>
