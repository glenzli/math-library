# 习题解答

## 第一章　怎样给一族曲线计量

<div data-mb-solution="modulus-01-weighted-power-answer" data-mb-for="modulus-01-weighted-power">

**1.1　幂权何时使模消失。** 由定理 1.3，先考察

$$
I=\int_0^1 x^{-\alpha/(p-1)}\,dx.
$$

若 $\alpha<p-1$，幂次大于 $-1$，有 $I=(1-\alpha/(p-1))^{-1}$，模等于 $(1-\alpha/(p-1))^{p-1}$。若 $\alpha\ge p-1$，积分发散（等号处为对数发散），所以模为零。对 $p=3,\alpha=1$ 有 $I=2$，最优密度在 $x>0$ 为 $x^{-1/2}/2$，在 $0$ 可取 $1/2$ 与所定义的权重一致。能量为

$$
\int_0^1 \left(\frac{x^{-1/2}}2\right)^3x\,dx=\frac18\int_0^1x^{-1/2}\,dx=\frac14.
$$

</div>

<div data-mb-solution="modulus-01-countable-null-curves-answer" data-mb-for="modulus-01-countable-null-curves">

**1.2　可数条零面积直线。** 令 $N=\bigcup_{r\in\mathbb Q\cap[0,1]}\{r\}\times[0,1]$。每条竖直线段的二维面积为零，故 Borel 集 $N$ 面积为零。取 $R=\infty$ 在 $N$ 上、在其外取 $0$，则 $\int R^p\,d\mu=0$。任一题设曲线在 $N$ 中花费正弧长，所以 $\int_\gamma R\,ds=\infty$。定理 1.2 说明该族为零模。若与其中一条线仅在一个时刻相遇，单一时刻在弧长参数中是零测集，这一次相遇对积分的贡献为零。

</div>

<div data-mb-solution="modulus-01-subcurves-answer" data-mb-for="modulus-01-subcurves">

**1.3　包含指定子曲线的全部曲线。** 因允许取整个曲线，$\Gamma\subseteq\Gamma^*$，故其模至多为扩张族的模。对 $\Gamma$ 可行的任意 $\rho$，给定 $\gamma\in\Gamma^*$，取其中一条 $\eta\in\Gamma$ 的子曲线。密度非负，因此 $\int_\gamma\rho\,ds\ge\int_\eta\rho\,ds\ge1$。所以同一密度对 $\Gamma^*$ 可行，给出反向不等式。两个曲线族的模相等。

</div>

<div data-mb-solution="modulus-01-scale-answer" data-mb-for="modulus-01-scale">

**1.4　长度乘四，测度乘六十四。** 将任一原可行密度 $\rho$ 改成 $\rho/4$，新的弧长乘以 $4$，所以沿曲线的积分不变。反过来把新密度乘以 $4$ 恢复原密度，故可行集合一一对应。新能量为

$$
\int (\rho/4)^p\,d(64\mu)=4^{3-p}\int\rho^p\,d\mu.
$$

于是 $p=2$ 时倍率为 $4$，$p=3$ 时倍率为 $1$。给定的二模从 $5$ 变为 $20$。

</div>

<div data-mb-solution="modulus-01-comparison-answer" data-mb-for="modulus-01-comparison">

**1.5　双 Lipschitz 路径的能量界。** 以 $a=2$、$b=3$、$L=2$、$p=2$ 代入比较式，得

$$
2=2\cdot2^{-2}\cdot4\le\operatorname{Mod}_{2,\nu}(F\Gamma)
\le3\cdot2^{2}\cdot4=48.
$$

若原族模为零，上界使像族模为零。若像族模为零，下界中 $aL^{-p}$ 严格为正，原族模也为零。这个推论对定理 1.4 的所有 $1\le p<\infty$ 都成立，因而 $F$ 及其逆都保持零模族。

</div>

## 第二章　弱上梯度沿哪些曲线控制函数变化

<div data-mb-solution="upper-02-square-axis-answer" data-mb-for="upper-02-square-axis">

**2.1　改变下边界上的密度。** $u$ 是 $1$-Lipschitz 的，所以常数密度 $1$ 是上梯度。底边是二维零测集，在其外 $g$ 与 $1$ 相同。由第 2.1 节，花费正弧长于底边的曲线组成零模族，故 $g$ 是弱上梯度。但 $\gamma(t)=(t,0)$（$0\le t\le1$）的端点函数值相差 $1$，而 $\int_\gamma g\,ds=0$，因此 $g$ 无法在这条曲线上满足上梯度条件。原常数密度 $1$ 就是同一个 $L^p$ 等价类中的强上梯度。

</div>

<div data-mb-solution="upper-02-fuglede-sequence-answer" data-mb-for="upper-02-fuglede-sequence">

**2.2　把体积范数变成曲线收敛。** $\|r_j\|_2^2=j^{1/2}/j=j^{-1/2}$，故 $\|r_j\|_2=j^{-1/4}$。沿单位直线的积分是 $j^{1/4}/j=j^{-3/4}$。取 $j_k=2^{4k}$，则 $\|r_{j_k}\|_2=2^{-k}$，可令 $R=\sum_{k\ge1}r_{j_k}$。Minkowski 不等式与单调收敛给出 $R\in L^2$。在零模族 $\{\gamma:\int_\gamma R\,ds=\infty\}$ 之外，由非负积分换序，$\sum_k\int_\gamma r_{j_k}\,ds<\infty$，所以沿每条余下曲线，子列的积分趋于零。

</div>

<div data-mb-solution="upper-02-single-point-answer" data-mb-for="upper-02-single-point">

**2.3　改单点会怎样。** 对单条给定线段，可行性要求 $\int_{1/2}^{1/2+h}\rho\,dt\ge1$。Hölder 不等式给出

$$
\int_0^1\rho^p\,dt\ge\int_{1/2}^{1/2+h}\rho^p\,dt\ge h^{1-p}.
$$

取密度 $h^{-1}\mathbf 1_{[1/2,1/2+h]}$ 达到下界，因此单元素族有正模 $h^{1-p}$。若 $g\in L^p$ 是 $u$ 的弱上梯度，这条曲线不能属于零模失败族，于是对每个 $h$ 都需有 $1\le\int_{1/2}^{1/2+h}g\,dt$。但有限区间上的 $g\in L^1$，该积分随 $h\downarrow0$ 趋零，矛盾。

</div>

<div data-mb-solution="upper-02-truncation-answer" data-mb-for="upper-02-truncation">

**2.4　和与截断。** $g$ 和 $h$ 各有一个失败族，将两者取并仍为零模。对其余曲线，$u+v$ 在两端的值差由 $u$ 与 $v$ 各自的值差之和控制，再由相应端点不等式至多为 $\int_\gamma(g+h)\,ds$。与 $u$ 的同一批好曲线上，$|T(u(y))-T(u(x))|\le |u(y)-u(x)|\le\int_\gamma g\,ds$，因为截断函数 $T$ 是 $1$-Lipschitz。这给出两个结论，且 $g+h\in L^p$ 由 Minkowski 不等式成立。

</div>

<div data-mb-solution="upper-02-square-root-answer" data-mb-for="upper-02-square-root">

**2.5　平方根的可积阈值。** 对 $0\le a<b\le1$，$\int_a^b g(t)\,dt=\sqrt b-\sqrt a$。任何连接 $a,b$ 的曲线都覆盖 $[a,b]$。用第 1.3 节的 Lebesgue 测度比较（只对 $E\subseteq[a,b]$ 测试），得 $\int_\gamma g\,ds\ge\int_a^b g\,dt$。端点相同时值差为零。因此 $g$ 是上梯度。又

$$
\int_0^1 g^p\,dt=2^{-p}\int_0^1 t^{-p/2}\,dt
$$

该积分恰在 $p<2$ 时有限。在 $p\ge2$ 时，设另有一个 $L^p$ 弱上梯度 $G$。从 $0$ 到 $1$ 的直线段组成的族模为 $1$，所以定理 2.3 的零模异常族无法包含它。沿这条曲线得到 $G(t)\ge |(\sqrt t)'|=1/(2\sqrt t)$ 几乎处处。这样 $\int_0^1 G^p\,dt$ 必发散，与假定矛盾。因此存在的范围是 $1\le p<2$。

</div>
