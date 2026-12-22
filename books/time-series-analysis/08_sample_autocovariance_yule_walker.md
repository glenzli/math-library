# 第八章　从一段记录估出自协方差

理论协方差是同一种实验重复无数次的平均，手里却往往只有一条时间序列。为了用这一条序列替代多次重复，我们把相隔同样期数的读数配成一对，沿时间轴不断移动这对读数，再把乘积平均起来。问题在于这些乘积会重叠，有些还通过过去的扰动联系在一起，不能照搬独立样本的公式。本章先弄清分母和中心化怎样影响结果，再证明短程依赖时这种平均为何可靠，最后用它估计 AR(1) 的自回归系数和新扰动方差。

## 8.1 同一个分母，保证算出的协方差能组成矩阵

对 $n$ 条实数读数 $X_1,\ldots,X_n$，记 $\overline X_n=n^{-1}\sum_{t=1}^n X_t$。对整数 $0\le k<n$ 定义
$$
\widehat\gamma_n(k)=\frac1n
 \sum_{t=1}^{n-k}(X_t-\overline X_n)(X_{t+k}-\overline X_n).
\tag{8.1}
$$
取 $\widehat\gamma_n(-k)=\widehat\gamma_n(k)$，并约定 $|k|\ge n$ 时为零。用 $n-k$ 作分母会补偿配对数减少的影响，但是系数随 $k$ 改变，不再必然给出合法的协方差矩阵。

**命题 8.1（有限记录也给出半正定矩阵）。** 对任意正整数 $p$，矩阵 $G_p=(\widehat\gamma_n(i-j))_{i,j=1}^p$ 半正定。

**证明。** 把 $X_t-\overline X_n$ 延拓到所有整数，在样本区间外补零，得序列 $x_t$。对所有整数 $k$ 都有 $\widehat\gamma_n(k)=n^{-1}\sum_t x_tx_{t+k}$。对任意实数 $a_1,\ldots,a_p$，换下标得到
$$
\sum_{i,j=1}^p a_i a_j\widehat\gamma_n(i-j)
=\frac1n\sum_{t\in\mathbb Z}\left(\sum_{i=1}^p a_i x_{t+i}\right)^2
\ge0.
$$
由同一个结论，若读数不全相同且 $n\ge2$，则 $|\widehat\gamma_n(1)|<\widehat\gamma_n(0)$。先对 $x_t,x_{t+1}$ 应用 Cauchy–Schwarz 不等式得到弱不等式；若取等，两个非零有限支撑序列就成比例，但它们非零支撑的最早时刻相差一期，矛盾。

## 8.2 有限依赖：用重叠范围控制估计误差

为区分边界效应和均值估计造成的影响，先设序列的均值为 $\mu$，写 $Y_t=X_t-\mu$，并引入把 $\mu$ 当作已知时的统计量
$$
G_n(k)=\frac1n\sum_{t=1}^{n-k}Y_tY_{t+k},\qquad 0\le k<n.
$$
若序列二阶平稳，自协方差为 $\gamma(k)$，则 $\mathbb E G_n(k)=(1-k/n)\gamma(k)$。这个等式对用样本均值的式（8.1）通常不成立。

**定义 8.2（有限依赖）。** 对非负整数 $m$，若对每个整数 $r$，由 $\{X_t:t\le r\}$ 和 $\{X_t:t\ge r+m+1\}$ 分别生成的两个 $\sigma$ 代数独立，则称序列是 $m$ 依赖的。例如，用独立噪声作成的 MA($m$) 满足这个条件：这两边只用到了不相交的噪声下标。

**定理 8.3（固定滞后的相合性）。** 设序列二阶平稳且 $m$ 依赖，并且 $M_4=\sup_t\mathbb E|Y_t|^4<\infty$。对每个固定的非负整数 $k$，
$$
\operatorname{Var}(G_n(k))\le\frac{(2(m+k)+1)M_4}{n},
\qquad
G_n(k)\xrightarrow{L^2}\gamma(k),\qquad
\widehat\gamma_n(k)\xrightarrow{L^1}\gamma(k).
\tag{8.2}
$$

**证明。** 乘积 $Z_t=Y_tY_{t+k}$ 只读区间 $[t,t+k]$ 的两端。若 $|s-t|>m+k$，两乘积独立；其余情形，$\mathbb E Z_t^2\le M_4$ 给出 $|\operatorname{Cov}(Z_t,Z_s)|\le M_4$。在总和的每一行至多留下 $2(m+k)+1$ 项，除以 $n^2$ 就得到方差界。结合 $\mathbb E G_n(k)$，即得 $L^2$ 收敛。

接着记 $d_n=\overline X_n-\mu$、$A_n=n^{-1}\sum_{t=1}^n |Y_t|$。展开中心化乘积得
$$
|\widehat\gamma_n(k)-G_n(k)|\le 2|d_n|A_n+d_n^2.
\tag{8.3}
$$
其中 $\mathbb E A_n^2\le\gamma(0)$，而 $\mathbb E d_n^2\le(2m+1)\gamma(0)/n$，后一式同样由有限依赖数出非零协方差。对式（8.3）取期望并用 Cauchy–Schwarz，右侧趋于零。这说明估计均值不会改变固定 $k$ 的一致性，但不能把已知均值时的偏差或方差直接当成实际估计的偏差或方差。

## 8.3 AR(1)：先截断记忆，再消除截断

设 $(\varepsilon_t)$ 独立同分布，均值零，方差 $v\in(0,\infty)$；令
$$
Y_t=X_t-\mu=\sum_{j=0}^\infty\phi^j\varepsilon_{t-j},
\qquad |\phi|<1 .
$$
这个序列一般不是任何有限阶的依赖序列。另一方面，稍早扰动的权重会成比例变小，故可先把记忆和扰动取值一起截断。下面的做法只要求噪声有二阶矩。

固定整数 $m\ge0$ 和 $L>0$，取
$$
\varepsilon_t^{[L]}=\varepsilon_t\mathbf1_{\{|\varepsilon_t|\le L\}}
 -\mathbb E[\varepsilon_t\mathbf1_{\{|\varepsilon_t|\le L\}}],
\qquad
W_t=\sum_{j=0}^m\phi^j\varepsilon_{t-j}^{[L]}.
$$
$W_t$ 是有界、均值零、平稳的 $m$ 依赖序列。令 $C=(v/(1-\phi^2))^{1/2}$，有 $\|Y_t\|_2=C$、$\|W_t\|_2\le C$，因为中心化不增加第二矩。再由独立噪声的正交性和三角不等式，
$$
\delta=\sup_t\|Y_t-W_t\|_2
\le C|\phi|^{m+1}
  +\frac{\|\varepsilon_0-\varepsilon_0^{[L]}\|_2}{\sqrt{1-\phi^2}}.
$$
右边第一项可用 $m$ 压小，第二项可用 $L$ 压小。后一事实来自平方可积噪声的截断在 $L^2$ 中收敛，且截断噪声的均值也趋于原均值零。

对于相同两个下标，展开 $Y_tY_{t+k}-W_tW_{t+k}$ 并用 Cauchy–Schwarz，得 $L^1$ 范数至多为 $2C\delta$。因此 $Y$ 和 $W$ 的已知均值样本协方差在 $L^1$ 中相差至多 $2C\delta$，总体自协方差也相差至多同样多。先把 $\delta$ 取得足够小，再对固定的 $m,L$ 应用定理 8.3，得到 $G_n(k)\to\gamma(k)$ 于 $L^1$。最后，由 $\gamma(k)=C^2\phi^{|k|}$，
$$
\mathbb E d_n^2\le \frac{C^2}{n}
 \left(1+\frac{2|\phi|}{1-|\phi|}\right).
$$
代入式（8.3）可知 $\widehat\gamma_n(k)\to\gamma(k)$ 也在 $L^1$ 中成立。

## 8.4 用前两项解 Yule–Walker 方程

AR(1) 的自协方差满足 $\gamma(1)=\phi\gamma(0)$，以及 $\gamma(0)=\phi\gamma(1)+v$。因此在 $\widehat\gamma_n(0)>0$ 时，定义
$$
\widehat\phi_n=\frac{\widehat\gamma_n(1)}{\widehat\gamma_n(0)},\qquad
\widehat v_n=\widehat\gamma_n(0)-\widehat\phi_n\widehat\gamma_n(1).
\tag{8.4}
$$
在零样本方差事件上，可把两个估计量都定义为零。若 $n\ge2$、样本不是常数，命题 8.1 保证 $|\widehat\phi_n|<1$，因而 $\widehat v_n=\widehat\gamma_n(0)(1-\widehat\phi_n^2)>0$。由于真正的 $\gamma(0)>0$，$\widehat\gamma_n(0)$ 收敛到它，样本方差为零的概率趋于零。取比与乘积的连续性给出
$$
(\widehat\phi_n,\widehat v_n)\xrightarrow{\mathbb P}(\phi,v).
$$
这里用了 AR(1) 的总体方程。若数据实际来自上一章的 ARMA(1,1)，这个比值瞄准的是 $\gamma(1)/\gamma(0)$，不自动等于其自回归系数。

**例 8.4（翻转的相邻变化）。** 对读数 $1,3,1,3$，中心化后为 $-1,1,-1,1$，故 $\widehat\gamma_4(0)=1$、$\widehat\gamma_4(1)=-3/4$。若拟合 AR(1)，得到 $\widehat\phi_4=-3/4$、$\widehat v_4=7/16$。负号反映读数一高一低地交替；它本身不能证明这四个数是从平稳 AR(1) 随机抽到的。定理给的是特定模型下随样本增长的结论，而不是看一份短样本就能验证模型。

## 习题

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 对数据 $(2,4,3,7)$，按式（8.1）算出零到三阶样本自协方差，按式（8.4）求 $\widehat\phi_4$ 和 $\widehat v_4$。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 设 $Y_1,\ldots,Y_n$ 独立同分布，均值已知为零、方差 $v>0$，$n\ge2$。即使四阶矩不存在，也求出 $\operatorname{Var}(G_n(1))$ 的精确值；再说明四阶矩无限时 $G_n(0)$ 的方差会怎样。注意相邻的乘积并不一定独立。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 对已中心化的样本 $(1,-2,1)$，以 $n-k$ 作分母算出零到二阶自协方差。用向量 $(1,2,1)^{\mathsf T}$ 证明相应的三阶 Toeplitz 矩阵不是半正定的。换用统一分母 $n$ 后，同一个二次型的值是多少？

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 仍取独立同分布的样本，均值任意、方差 $v>0$。现在用样本均值中心化。计算 $\mathbb E\widehat\gamma_n(0)$ 及 $1\le k<n$ 时的 $\mathbb E\widehat\gamma_n(k)$，说明即使真实的非零阶协方差是零，估计的期望也不一定是零。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 令 $X_t=S+\varepsilon_t$，其中 $S$ 独立于所有噪声，均值为零、方差为 $\tau^2>0$，且 $S^2$ 不为常量；$\varepsilon_t$ 独立同分布，均值零、方差 $v>0$，有有限四阶矩。求总体 $\gamma(k)$、基于样本均值的 $\widehat\gamma_n(k)$ 的概率极限，以及均值已知时的 $G_n(k)$ 的概率极限。解释两种估计为什么都没有恢复总体协方差。

</div>

[查看本章题解](SOLUTIONS.md#第八章)
