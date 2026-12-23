# 第十九章　平均等待时间无穷以后，一段时间里还能更新几次

把幂律间隔的指数降到一以下，连“用时间除以平均间隔”的归一都不存在了。虽然每段等待仍会结束，极长的等待已足以让观测时间按非线性方式伸缩。这时总等待有一个正的稳定极限；反演它得到计数的极限，还能用一条简单的指数尾界把分布收敛加强到各阶矩的收敛。

## 19.1　不用减均值的正稳定极限

沿用[上一章](18_pareto_renewal_counts_and_stable_fluctuations.md)的 Pareto 密度和 $S_n,N(t)$，但改取 $0<\alpha<1$。此时 $\mathbb E X_1=\infty$，令 $C_\alpha=\Gamma(1-\alpha)$，$a_n=n^{1/\alpha}$。

**命题 19.1（无穷均值时的稳定和）。** 有 $S_n/a_n\xrightarrow{\mathrm d} Z$，其中 $Z>0$ 几乎处处、分布连续，且
$$
 \mathbb E e^{-\lambda Z}=\exp(-C_\alpha\lambda^\alpha),\qquad \lambda\ge0 .
\tag{19.1}
$$

**证明。** 与之前同样换变量，得到
$$
 n(1-\mathbb E e^{-\lambda X_1/a_n})
  =\alpha\int_{1/a_n}^{\infty}(1-e^{-\lambda x})x^{-\alpha-1}\,dx.
$$
近零的因子 $1-e^{-\lambda x}\le \lambda x$，远处不超过一，故积分绝对可积。对极限积分分部积分，两个端点因 $0<\alpha<1$ 消失，得到 $\lambda\int_0^\infty e^{-\lambda x}x^{-\alpha}\,dx=C_\alpha\lambda^\alpha$；$\lambda=0$ 时两边都为零。单步 Laplace 变换与一之差是 $O(n^{-1})$，取 $n$ 次乘积即给 (19.1)。

为同时核查分布与非原子性质，对特征函数可作同样代换：$n(\mathbb E e^{iu X_1/a_n}-1)$ 趋于 $\alpha\int_0^\infty(e^{iu x}-1)x^{-\alpha-1}\,dx$，在零附近用 $|e^{iu x}-1|\le|u|x$，远处用 $2$。同样取对数后，由连续性定理得到分布收敛；非负性从被逼近的非负变量继承，其 Laplace 变换因此是 (19.1)。特征指数的实部是严格负常数乘 $|u|^\alpha$，故特征函数可积，极限无原子。也可在 (19.1) 令 $\lambda\to\infty$，见 $\mathbb P(Z=0)=0$。

## 19.2　时间除以自身的幂，得到仍随机的计数极限

**定理 19.2（逆稳定计数与矩）。** 对 $Y=Z^{-\alpha}$，有
$$
 \frac{N(t)}{t^\alpha}\ \xrightarrow{\mathrm d}\ Y,\qquad
 \lim_{t\to\infty}\mathbb E\left[\left(\frac{N(t)}{t^\alpha}\right)^p\right]
 =\mathbb E[Y^p]=\frac{\Gamma(1+p)}{C_\alpha^p\Gamma(1+\alpha p)}
 \quad(p>0).
\tag{19.2}
$$

**证明。** 对固定 $y>0$，令 $n_t=\lceil y t^\alpha\rceil$。由事件 $N(t)\ge n_t$ 当且仅当 $S_{n_t}\le t$，并用 $t/a_{n_t}\to y^{-1/\alpha}$ 及 $Z$ 无原子，得到
$$
 \mathbb P(N(t)/t^\alpha\ge y)\longrightarrow
 \mathbb P(Z\le y^{-1/\alpha})=\mathbb P(Y\ge y).
$$
$Y$ 有限且正，亦无原子，故分布收敛。注意 $Y$ 是正稳定变量幂的倒数而不是另一份正稳定和；这一点来自反演时间指标。

为了取得矩收敛，设 $t\ge1$。Markov 不等式给
$$
 \mathbb P(S_n\le t)\le e\,(\mathbb E e^{-X_1/t})^n,\qquad
 1-\mathbb E e^{-X_1/t}
 \ge (1-e^{-1})\mathbb P(X_1\ge t)=(1-e^{-1})t^{-\alpha}.
$$
所以统一有 $\mathbb P(N(t)/t^\alpha\ge y)\le e\exp(-(1-e^{-1})y)$。用非负变量的尾积分公式，乘 $p y^{p-1}$ 后有可积支配函数，证明各正阶矩收敛。最后对任意 $\beta>0$，Gamma 积分给
$$
 \mathbb E[Z^{-\beta}]
 =\frac1{\Gamma(\beta)}\int_0^\infty
       \lambda^{\beta-1}e^{-C_\alpha\lambda^\alpha}\,d\lambda
 =\frac{\Gamma(1+\beta/\alpha)}
        {C_\alpha^{\beta/\alpha}\Gamma(1+\beta)} .
$$
第一步可以用 Tonelli，因为权重与 Laplace 被积函数非负；第二步令 $u=C_\alpha\lambda^\alpha$。取 $\beta=\alpha p$ 即得 (19.2)。

**例 19.3（指数一半时的平均与波动）。** 当 $\alpha=1/2$，$C_\alpha=\sqrt\pi$，因此 $N(t)/\sqrt t$ 的均值趋于 $2/\pi$，二阶矩也趋于 $2/\pi$，方差趋于 $2/\pi-4/\pi^2>0$。$\sqrt t$ 是更新次数的一阶非退化尺度，并非围绕一条线性律的正态误差。均值可预测，却不能由此把单个系统的计数近似成一个确定常数。

## 习题

<div data-mb-exercise="ch19-ex01">

**习题 19.1。** 直接用生存函数公式 $1-\mathbb E e^{-sX}=s\int_0^\infty e^{-sx}\mathbb P(X>x)\,dx$，证明 $s^{-\alpha}(1-\mathbb E e^{-sX})\to \Gamma(1-\alpha)$。

</div>

<div data-mb-exercise="ch19-ex02">

**习题 19.2。** 从 $\mathbb P(X\ge t)=t^{-\alpha}$ 和 $N(t)\ge n\iff S_n\le t$ 出发，写出 (19.2) 所用的指数尾界，说明它怎样保证任意固定正阶的幂是一致可积的。

</div>

<div data-mb-exercise="ch19-ex03">

**习题 19.3。** 令 $\alpha=1/2$。以 $J(a)=\int_0^\infty e^{-x^2-a^2/x^2}\,dx$ 开始，通过对 $a>0$ 微分与替换 $x=a/y$ 证明 $J(a)=\sqrt\pi e^{-2a}/2$。再用它验证 $g(y)=e^{-\pi y^2/4}$（$y>0$）是例 19.3 的极限密度：只需检验 $Y^{-2}$ 的 Laplace 变换。

</div>

<div data-mb-exercise="ch19-ex04">

**习题 19.4。** 证明该模型中 $N(t)/t\to0$ 几乎处处，但 $N(t)\to\infty$ 几乎处处。提示：先对每个有限截断 $\min(X_i,K)$ 用大数定律。

</div>

<div data-mb-exercise="ch19-ex05">

**习题 19.5。** 写出 $\operatorname{Var}(N(t))/(\mathbb E N(t))^2$ 的极限，并解释其为何严格正；这个限值是否会因 Pareto 尺度总体乘一个正数而改变？

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
