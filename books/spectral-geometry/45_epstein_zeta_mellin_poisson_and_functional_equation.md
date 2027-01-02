# 第四十五章　Epstein ζ 函数的 Mellin 表达、Poisson 求和与函数方程

平直环面的 Laplace 特征值是对偶格点平方长度的固定倍数；上一章用这个事实说明整个谱可以由 Theta 级数编码。但若想比较不同维数的谱积，仅有实正参数的热迹还不够。将指数衰减的热迹对时间作 Mellin 变换，会得到格点长度的负幂和。最初这个幂和只在复平面的一个半平面收敛，Poisson 求和却允许把小时间部分改写成对偶格的大时间部分，从而得到可在整个复平面使用的函数。我们从明确的高斯归一化推导这一延拓，确保零模、极点留数和对偶体积因子均被正确保留。

## 45.1 格与对偶格的 Gaussian 求和

设 $M=C\mathbb Z^d$ 是 $\mathbb R^d$ 中满秩格，$d\ge1$，$V=|\det C|$ 为其基本区域体积。对偶格 $M^*=C^{-\mathsf T}\mathbb Z^d$，基本体积为 $1/V$。沿用[第四十三章](43_flat_torus_dual_lattice_and_theta_doubling.md)的格和对偶约定，但改以时间参数记长度 Theta 和：

$$
 \vartheta_M(t)=\sum_{v\in M}e^{-\pi t |v|^2},\qquad t>0.
$$

它与前章的 $\Theta_M(q)$ 通过 $q=e^{-\pi t}$ 相同。由可逆矩阵 $C$ 的最小奇异值 $c_0>0$ 得 $|Cn|\ge c_0|n|$，从而 $\vartheta_M(t)-1=O(e^{-c t})$ 当 $t\to\infty$。例如对 $t\ge1$ 每个非零格点项分解为 $e^{-\pi t|v|^2/2}e^{-\pi t|v|^2/2}$，第一项由最短非零长度控制，第二项可用 $t=1$ 的收敛高斯和控制。

**定理 45.1（格 Theta 的 Poisson 对偶）。** 对任意 $t>0$，

$$
 \boxed{\vartheta_M(t)=V^{-1}t^{-d/2}\vartheta_{M^*}(1/t).}
 \tag{45.1}
$$

**证明。** 对 Gaussian $g_t(x)=e^{-\pi t|x|^2}$ 作 $M$ 周期化 $P_t(x)=\sum_{v\in M}g_t(x+v)$。在紧基本区域上连同各阶导数均一致收敛，因高斯衰减压倒任意多项式。对 $\xi\in M^*$，其 Fourier 系数为

$$
 \frac1V\int_{\mathbb R^d}e^{-\pi t|x|^2}e^{-2\pi i\xi\cdot x}\,dx
 =V^{-1}t^{-d/2}e^{-\pi|\xi|^2/t}.
$$

第一步用基本区域平移铺满空间以及 $\xi\cdot v\in\mathbb Z$，第二步用标准 Gaussian Fourier 积分（乘积拆到一维化）。所得系数绝对可和，由 Fourier 完备性，其一致 Fourier 级数等于连续周期化函数 $P_t$。取 $x=0$ 即得。证毕。

特别地，当 $t\downarrow0$，

$$
 \vartheta_M(t)=V^{-1}t^{-d/2}
 \left(1+O(e^{-c/t})\right)
 \tag{45.2}
$$

其中指数余项来自对偶格的正最短长度。这是格点长度 Theta 和短时间主项的一个精确证明。

## 45.2 Epstein 幂和的收敛与 Mellin 表达

定义 Epstein ζ 函数（角频率中的常数尚未乘入）

$$
 E_M(s)=\sum_{0\ne v\in M}|v|^{-2s},\qquad \operatorname{Re}s>d/2.
 \tag{45.3}
$$

这里 $s$ 为复数，$|v|^{-2s}=\exp(-2s\log|v|)$。格点计数 $\#\{v:|v|\le R\}=O((R+1)^d)$，由 $|Cn|\ge c_0|n|$ 及数整数立方体得出。分 dyadic 壳后绝对收敛，并且在 $\operatorname{Re}s>d/2$ 的紧子集上一致收敛，故为全纯函数。

令

$$
 \Lambda_M(s)=\pi^{-s}\Gamma(s)E_M(s)
$$

为完成的 Epstein 函数。对初始收敛半平面，逐项 Gamma 积分

$$
 \int_0^\infty t^{s-1}e^{-\pi t|v|^2}\,dt
 =\frac{\Gamma(s)}{\pi^s|v|^{2s}}
$$

成立。用绝对值积分和 (45.3) 的收敛合法交换求和与积分，得

$$
 \Lambda_M(s)=\int_0^\infty t^{s-1}(\vartheta_M(t)-1)\,dt.
 \tag{45.4}
$$

零向量已经扣除，故长时间端收敛；短时间端的主项 $V^{-1}t^{-d/2}$ 正是需要 $\operatorname{Re}s>d/2$ 的原因。

## 45.3 Mellin 尾积分、亚纯延拓与函数方程

对任意复数 $s$，定义

$$
 I_M(s)=\int_1^\infty t^{s-1}(\vartheta_M(t)-1)\,dt.
$$

它为整函数：在任何紧复参数集合内，对 $s$ 求任意阶导数只额外出现 $(\log t)^k$，而 $\vartheta_M(t)-1=O(e^{-ct})$ 保证统一支配。

**定理 45.2（亚纯延拓及对偶函数方程）。** 写 $a=d/2$。$\Lambda_M$ 延拓到全复平面，并有

$$
 \boxed{\Lambda_M(s)=I_M(s)+V^{-1}I_{M^*}(a-s)
 +\frac{V^{-1}}{s-a}-\frac1s.}
 \tag{45.5}
$$

其仅有两个简单极点 $s=a,0$，留数分别为 $V^{-1},-1$；并满足

$$
 \Lambda_M(s)=V^{-1}\Lambda_{M^*}(a-s).
 \tag{45.6}
$$

**证明。** 在初始收敛半平面将 (45.4) 于 $t=1$ 分开。小时间部分由 (45.1) 得

$$
 \vartheta_M(t)-1=V^{-1}t^{-a}\big(\vartheta_{M^*}(1/t)-1\big)+V^{-1}t^{-a}-1 .
$$

首项积分作 $u=1/t$ 换元得到 $V^{-1}\int_1^\infty u^{a-s-1}(\vartheta_{M^*}(u)-1)\,du$；其余两项积分分别给 $V^{-1}/(s-a)$ 和 $-1/s$。于是得到 (45.5)，右端整函数加两个显式有理项给出亚纯延拓。由于 $a>0$，极点相异且留数非零。

对 $M^*$ 使用 (45.5)，将 $s$ 换为 $a-s$，其体积为 $V^{-1}$，对偶为 $M$。整体乘以 $V^{-1}$，整函数两项互换，有理部分化为 $-1/s+V^{-1}/(s-a)$。因此与 (45.5) 一致，即 (45.6)。证毕。

在 $V=1$ 且 $M$ 与 $M^*$ 正交等价的情形，完成函数满足中心对称 $\Lambda_M(s)=\Lambda_M(a-s)$。一般格仅有对偶格函数方程，不能无条件把它写成同一个格的自对称。

## 45.4 Epstein ζ 在零点及负整数的值

使用 Gamma 函数的标准亚纯性质：$\Gamma$ 无零点，在非正整数有简单极点，故 $1/\Gamma$ 为整函数且在这些点为简单零；$\Gamma(s)=s^{-1}-\gamma+O(s)$ 于零点成立（$\gamma$ 为 Euler 常数）。由 $E_M(s)=\pi^s\Lambda_M(s)/\Gamma(s)$ 和 (45.5) 得：

**推论 45.3。** $E_M$ 的唯一极点在 $s=a$，为简单极点且

$$
 \operatorname{Res}_{s=a}E_M(s)=\frac{\pi^a}{V\Gamma(a)}.
 \tag{45.7}
$$

此外

$$
 E_M(0)=-1,\qquad E_M(-n)=0\quad(n=1,2,\ldots).
 \tag{45.8}
$$

**证明。** 在 $s=a>0$，乘以非零全纯因子 $\pi^s/\Gamma(s)$ 得留数。在零点，$1/\Gamma(s)=s+O(s^2)$ 与 $\Lambda$ 的 $-1/s$ 极点相消，极限为 $-1$。若 $s=-n<0$，$\Lambda_M$ 全纯有限而 $1/\Gamma(s)$ 为零，故 $E_M(-n)=0$。其余点不存在极点。证毕。

可以进一步看到负整数的这些零恰为简单零。由 (45.6)，$\Lambda_M(-n)=V^{-1}\Lambda_{M^*}(a+n)$，后者位于绝对收敛半平面，且其所有幂和项正、Gamma 因子正。因此 $\Lambda_M(-n)\ne0$，乘以 $1/\Gamma$ 的简单零即得。

对最初的正幂级数而言，$s=0$ 直接代回每项都是一，级数发散。式 (45.8) 的 $-1$ 是解析延拓得到的值，而不是格点计数的普通求和；在下一章定义谱行列式时同样必须保持这种区分。

## 习题

<div data-mb-exercise="ch45-ex01">

**练习 45.1。** 取一维格 $M=\ell\mathbb Z$，$\ell>0$，写出对偶格和 (45.1) 的具体形式，核对小时间主项。

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2。** 对 $r>0$，证明 $E_{rM}(s)=r^{-2s}E_M(s)$ 并由此检查 (45.7) 的体积缩放因子。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3。** 从 (45.5) 计算 $\Lambda_M(s)$ 在零点去掉极点后的常数项。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4。** 若 $M$ 基本体积为一且与对偶格正交等价，证明 $\Lambda_M'(d/4)=0$。为什么这一结论不必推出 $E_M'(d/4)=0$？

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5。** 证明如果两个同维满秩格的 $E_M(s)$ 在某个右半平面上完全相等，则其基本体积相同。若两个格具有相同的长度 Theta 和，结论如何？

</div>
