# 第二十一章　整条布朗路径的平方能量，为什么很难同时变小

只看布朗运动的终点落在一条窄线附近，概率大致跟线宽成正比。但若要求整条路径的平方积分很小，许多正交振型必须一起收敛，概率会小得多。钉住终点以后，平均能量明显降低，最小能量尾的对数首项却与自由终点相同。本章直接从两套协方差谱把 Laplace 变换乘出来，再用负倾斜让罕见的小能量变成常见规模。最后对自由终点还可反演出精确的首项，区分同阶指数与相同概率这两种说法。

## 21.1 乘积里何以出现双曲函数

在 $[0,1]$ 上记标准布朗运动 $W$ 与标准桥 $G(t)=W(t)-tW(1)$，令 $X_W=\|W\|_2^2$、$X_G=\|G\|_2^2$。这里的平方范数是时间积分 $\int_0^1 W(t)^2\,dt$，不是路径的二次变差。按[第十一章](11_brownian_covariance_kl_expansion.md)及[第十二章](12_brownian_bridge_spectrum_and_norm.md)，它们有独立标准正态平方的加权和表示，特征值依次是 $((k-1/2)\pi)^{-2}$ 与 $(k\pi)^{-2}$（$k\ge1$）。

**命题 21.1（两类平方能量的变换）。** 对 $s\ge0$，写 $z=\sqrt{2s}$，则
$$
 \phi_W(s)=E e^{-sX_W}=(\cosh z)^{-1/2},\qquad
 \phi_G(s)=E e^{-sX_G}=(\sinh z/z)^{-1/2}.
 \tag{21.1}
$$
第二式在零按连续性取一。

**证明。** 对标准正态 $N$，积分给 $E e^{-s\lambda N^2}=(1+2s\lambda)^{-1/2}$。先乘有限项，再由平方能量的级数与有界收敛取极限。为看清两个乘积，作 $x\mapsto\cosh(zx)$ 在 $[-1,1]$ 上的余弦展开。常数项是 $\sinh z/z$；第 $k$ 项的系数为 $2z\sinh z\,(-1)^k/(z^2+k^2\pi^2)$，由两次分部积分得到。系数绝对可和，故能在 $x=1$ 代入。除以 $\sinh z$，得
$$
 \coth z-\frac1z=\sum_{k=1}^\infty\frac{2z}{z^2+k^2\pi^2}\quad(z>0).
$$
右边在有界 $z$ 区间上一致可积分，积分并用 $z=0$ 的归一化，得到 $\sinh z/z=\prod_{k\ge1}[1+z^2/(k\pi)^2]$。再用 $\cosh z=(\sinh(2z)/(2z))/(\sinh z/z)$ 将偶数因子消去，剩下正半整数频率的乘积。代回高斯积分便得到（21.1）。

## 21.2 小能量的指数可以从负倾斜直接读出

**引理 21.2（平方根型 Laplace 尾的对数反向推断）。** 设 $X\ge0$ 且 $\phi(s)=E e^{-sX}$。若 $\log\phi(s)/\sqrt s\to-a$，其中 $a>0$，则
$$
 \lim_{x\downarrow0} x\log P(X\le x)=-a^2/4 .
 \tag{21.2}
$$

**证明。** 对任意 $s>0$，$P(X\le x)\le e^{sx}\phi(s)$，取 $\sqrt s=a/(2x)$ 即得上界。为反推下界，置 $dP_s=e^{-sX}dP/\phi(s)$，在该律下观察 $Y_s=\sqrt s X$。对固定 $\theta<1$ 有
$$
 \frac1{\sqrt s}\log E_s e^{\theta\sqrt s Y_s}
       \longrightarrow a(1-\sqrt{1-\theta}).
$$
右边在零斜率为 $a/2$。对任意小的 $\eta>0$，在 $Y_s\ge a/2+\eta$ 时用足够小的正 $\theta$ 作 Markov 界，在 $Y_s\le a/2-\eta$ 时用负 $\theta$。因为极限的一次项为 $\theta a/2$，两处均得到以 $\sqrt s$ 为速度的严格负上界，故新律下 $Y_s\in[a/2-\eta,a/2+\eta]$ 的概率趋一。取 $\sqrt s=(a/2+\eta)/x$，则这段事件包含于 $X\le x$。写回原律，在区间上有 $e^{sX}\ge e^{(a/2-\eta)\sqrt s}$，故
$$
 \liminf_{x\downarrow0} x\log P(X\le x)\ge -(a/2+\eta)^2.
$$
令 $\eta\downarrow0$，得相合的下界。只做第一个 Markov 界得不到概率的等价式；这里用新律把下界也算出来了。

**推论 21.3（布朗运动与桥的对数小球）。** 对 $V=W$ 或 $G$，有
$$
 \lim_{\varepsilon\downarrow0}\varepsilon^2\log P(\|V\|_2\le\varepsilon)
       =-\frac18 .
 \tag{21.3}
$$

**证明。** 根据（21.1），两种情形的 $\log\phi(s)$ 首项均为 $-\sqrt{2s}/2$；桥多出来的 $\log(\sqrt{2s})/2$ 不影响该首项。取 $a=1/\sqrt2$、$x=\varepsilon^2$ 代入（21.2）。两套谱的前几项差异会改变均值，却没有改变这个指数；不能反过来把它们的整个分布当成一样。

## 21.3 对布朗运动还可以算出乘性首项

**定理 21.4（自由终点的能量小尾）。** 对布朗运动，
$$
 P(\|W\|_2\le\varepsilon)
    \sim \frac4{\sqrt\pi}\,\varepsilon\,\exp[-1/(8\varepsilon^2)] .
 \tag{21.4}
$$

**证明。** 对 $b>0$，置 $g_b(x)=b(2\sqrt\pi)^{-1}x^{-3/2}e^{-b^2/(4x)}$（$x>0$），其分布函数为 $\operatorname{erfc}(b/(2\sqrt x))$，其中 $\operatorname{erfc}(y)=2\pi^{-1/2}\int_y^\infty e^{-u^2}\,du$。换元 $u=b/(2\sqrt x)$ 后，$g_b$ 的 Laplace 积分为 $2J(v)/\sqrt\pi$，$v=b\sqrt s/2$，其中 $J(v)=\int_0^\infty e^{-u^2-v^2/u^2}\,du$。对 $v>0$ 求导，在含 $v/u^2$ 的积分里令 $w=v/u$，得 $J'(v)=-2J(v)$；$J(0)=\sqrt\pi/2$ 由支配收敛得到。故变换是 $e^{-b\sqrt s}$。

把 $\phi_W(s)$ 展开成
$$
 \sqrt2\sum_{j=0}^{\infty} c_j e^{-b_j\sqrt s},\qquad
 b_j=(4j+1)/\sqrt2,\qquad
 c_j=(-1)^j4^{-j}\binom{2j}{j}.
 \tag{21.5}
$$
这由 $\cosh z=(e^z/2)(1+e^{-2z})$ 的二项式展开得到。反演时须注意这是带号的和：对任意 $s_0>0$，$\sum_j |c_j|\int_0^\infty e^{-s_0 x}g_{b_j}(x)\,dx<\infty$，所以乘指数权后可逐项积分并得到有限带号测度。其 Laplace 变换与同样加权的 $X_W$ 律相同。有限测度 Laplace 变换唯一，例如将 $x$ 送到 $e^{-x}$，用多项式在 $[0,1]$ 的稠密性由各整数矩验证，故可以去掉权重并在有界区间逐项求分布。因 $\operatorname{erfc}(y)\sim e^{-y^2}/(\sqrt\pi y)$（分部积分），第零项为
$$
 \sqrt2\operatorname{erfc}(b_0/(2\sqrt x))
     \sim \frac4{\sqrt\pi}\sqrt x\,e^{-1/(8x)}.
$$
其余项以 $\operatorname{erfc}(y)\le e^{-y^2}/(\sqrt\pi y)$ 和 $|c_j|\le1$ 控制，因 $b_1>b_0$ 且 $b_j$ 线性增长，合计指数上小一阶。置 $x=\varepsilon^2$ 即得（21.4）。

## 21.4 小结：范数、对数指数和乘性系数要分别说明

$L^2$ 小球要许多随机振型共同变小，因此它不是任何固定数目的高斯坐标的常规小球。两套谱在（21.3）有同一个对数系数，却不能由此给桥沿用（21.4）的乘性首项。更一般的积分高斯过程需要重新算有关边值谱，可参见 [Nazarov 与 Nikitin 的原论文](https://link.springer.com/content/pdf/10.1007/s00440-004-0337-z.pdf)。[下一章](22_brownian_uniform_small_ball_and_killed_heat_kernel.md)换成同时限制每个时刻，得到另一种小球常数。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 在零点展开（21.1）的对数，分别求 $X_W,X_G$ 的均值和方差。比较钉住末端对均值的影响与（21.3）的结论。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 把时间区间改成 $[0,T]$，布朗桥也改为在 $T$ 钉住零。分别求平方积分和 $L^2$ 范数的小球比例缩放，以及新的对数系数。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 对固定的 $m\ge1$，令 $X_m=\sum_{k=1}^m\lambda_k N_k^2$，所有 $\lambda_k>0$。求 $P(X_m\le\varepsilon^2)$ 关于 $\varepsilon$ 的首阶幂，并说明有限截断能否给出（21.3）的非零系数。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 在 $[0,1]$ 取 $d$ 个独立标准布朗坐标，定义向量路径的平方能量为各坐标能量之和。求它的 $L^2$ 小球指数，并解释为什么不是一维指数的 $d$ 倍。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 用（21.1）求自由终点时 $E_s X_W$，其中 $P_s$ 为引理 21.2 的负倾斜律。核对 $\sqrt s E_s X_W$ 的极限与引理里的集中位置相符。

</div>
