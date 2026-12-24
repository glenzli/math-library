# 第七十章　多维周期解析求积的最坏误差与各向异性采样预算

实轴均匀梯形公式对一维周期解析函数有指数精度。本章将它推广到多维周期函数，并把不同方向的解析带宽纳入采样点数的安排。除了给出张量梯形公式的确定性上界，我们还将构造无法由同一张量网格区分的函数，证明这个指数级在任意算法下都无法改善。最后在总样本数约束下推导如何分配各方向点数。

## 70.1 各向异性多解析带

设 $d\ge1$，$\boldsymbol a=(a_1,\ldots,a_d)$ 且各 $a_i>0$。考虑在管状区域

$$
\mathcal S_{\boldsymbol a}=\{z\in\mathbb C^d:|\operatorname{Im}z_i|<a_i,\ \forall i\}
$$

上全纯、连续延拓到闭区域、在各坐标方向均以 $2\pi$ 为实周期且闭区域模不超过 $M$ 的函数 $f$。其多指标 Fourier 系数为

$$
c_{\boldsymbol k}=(2\pi)^{-d}\int_{[0,2\pi]^d}f(x)e^{-i\boldsymbol k\cdot x}dx,\qquad\boldsymbol k\in\mathbb Z^d.
$$

逐个坐标固定其他变量，应用第67章的矩形位移；Fubini 允许逐次积分。取第 $i$ 方向虚位移靠近与 $k_i$ 符号相反的边界，得到

$$
|c_{\boldsymbol k}|\le M e^{-\sum_i a_i|k_i|}.
$$

零频方向无需位移。由于指数主控的多维和分解成有限个收敛几何和，Fourier 级数在实轴环面上一致绝对收敛，并等于 $f$（由多维 Fourier 系数唯一性，可对每个坐标依次使用 Fejér 平均）。归一化积分 $I(f)$ 即 $c_{\boldsymbol 0}$。

## 70.2 张量梯形公式的指数上界

取正整数 $N_i$，张量网格的点为 $x_{\boldsymbol j}=(2\pi j_1/N_1,\ldots,2\pi j_d/N_d)$，$0\le j_i<N_i$，定义样本均值

$$
Q_{\boldsymbol N}(f)=\frac1{\prod_iN_i}\sum_{\boldsymbol j}f(x_{\boldsymbol j}).
$$

逐坐标使用单位根正交性，得到精确混叠公式

$$
Q_{\boldsymbol N}(f)=\sum_{\boldsymbol \ell\in\mathbb Z^d}
c_{(\ell_1N_1,\ldots,\ell_dN_d)}.
$$

因此令 $q_i=e^{-a_iN_i}$，非零多指标的贡献总和满足

$$
|Q_{\boldsymbol N}(f)-I(f)|
\le M\left[\prod_{i=1}^d\frac{1+q_i}{1-q_i}-1\right].
$$

这里每个因子是 $\sum_{\ell_i\in\mathbb Z}q_i^{|\ell_i|}=(1+q_i)/(1-q_i)$，减去一正好是删去所有方向同时为零的频率，而不是把每个方向的零频分别删去。若所有点误差模均不超过 $\delta$，直接对观测 $y_{\boldsymbol j}$ 求平均造成的额外误差不超过 $\delta$，故总误差上界为上述界加 $\delta$。

记 $q=\max_i q_i$。由于 $N_i\ge1$，$q\le q_0=\max_i e^{-a_i}<1$。用 $\frac{1+q_i}{1-q_i}\le1+\frac{2q}{1-q_0}$，并由有限次二项展开，

$$
\prod_i\frac{1+q_i}{1-q_i}-1
\le C_{\boldsymbol a,d} q,\qquad
C_{\boldsymbol a,d}=\sum_{k=1}^d\binom dk\left(\frac{2}{1-q_0}\right)^k q_0^{k-1}.
$$

所以在固定解析带宽和维数时，上界可以简化为 $\delta+C_{\boldsymbol a,d}M e^{-\min_i a_iN_i}$。最慢的方向决定其指数级。

## 70.3 任意算法的张量网格下界

假设 $0\le\delta\le M$。对给定张量网格，定义求积算法的最坏误差为在整类函数及允许的观测误差中，所输出积分值相对于真实 $I(f)$ 的最大绝对误差；令其在所有算法中的下确界为 $E_*(\boldsymbol N)$。取两个常数函数 $f_\pm=\pm\delta$，观测噪声选择为相反数，即可产生相同全零数据，而真实积分相差 $2\delta$，故 $E_*\ge\delta$。

另外对任意固定方向 $i$，构造仅依赖该方向的函数

$$
g_i(z)=\frac{M(1-\cos(N_i z_i))}{1+\cosh(a_iN_i)}.
$$

由 $|\cos(s+it)|^2=\cos^2s+\sinh^2t$，闭解析带上余弦的模至多 $\cosh(a_iN_i)$，故 $g_i$ 属于函数类。并且每个张量网格点上的 $N_i z_i$ 都是 $2\pi$ 的整数倍，故样本全部为零。这使得 $g_i$ 与 $-g_i$ 即使在精确数据下也不可辨识。其平均积分为

$$
I(g_i)=\frac M{1+\cosh(a_iN_i)}\ge\frac M2 e^{-a_iN_i},
$$

因为 $1+\cosh u\le2e^u$ 对 $u\ge0$ 成立。取指数最小的方向，得到

$$
\frac12\max\{\delta,Me^{-\min_i a_iN_i}\}
\le E_*(\boldsymbol N)
\le (1+C_{\boldsymbol a,d})\max\{\delta,Me^{-\min_i a_iN_i}\}.
$$

因此对于这一张量网格信息模型，直接样本平均已经达到最坏误差最优量级。不需要假设算法线性或输出来自某个插值多项式。这里的下界是固定的张量均匀网格下的结果，不能不加证明地推广成任意点集合、任意自适应采样的普适下界。

## 70.4 总样本数预算的方向分配

假设只能使用至多 $P$ 个张量网格点，故需选择正整数 $N_i$ 使 $\prod_iN_i\le P$。令

$$
T=\left(P\prod_{i=1}^d a_i\right)^{1/d}.
$$

若 $s=\min_i a_iN_i$，则 $\prod_i(a_iN_i)\ge s^d$，但左侧不超过 $P\prod_i a_i=T^d$，所以 $s\le T$。在允许实数 $N_i$ 的松弛问题中，取 $N_i=T/a_i$ 即可使所有方向指数相同并用满预算。这体现更宽的解析带允许较少点数，而解析带窄的方向必须更加密集。

实际点数为正整数。若 $T\ge\max_i a_i$，取

$$
N_i=\lfloor T/a_i\rfloor\ge1.
$$

则 $\prod_iN_i\le P$，且从下取整估计得到 $a_iN_i\ge T-a_i$，因而

$$
T-\max_i a_i\le\min_i a_iN_i\le T.
$$

结合上一节，固定 $\boldsymbol a,d$，随着预算足够大，最佳张量网格的最坏求积误差即

$$
\max\left\{\delta,M\exp\left[-\left(P\prod_i a_i\right)^{1/d}\right]\right\}
$$

的同阶量级。固定维数下，指数是总样本数的 $1/d$ 次幂而非一次幂；高维张量网格的成本增长仍然明显。若已有噪声 $\delta>0$，当 $T$ 大于对数阈值 $\log(M/\delta)$（允许下取整损失的常数）后，继续增加样本没有改善这个最坏误差量级的保证。

## 70.5 习题

<div data-mb-exercise="ch70-ex01">

对多解析带函数证明多指标 Fourier 系数的指数衰减，并说明其 Fourier 级数在实环面上一致绝对收敛。

</div>

<div data-mb-exercise="ch70-ex02">

逐坐标推导张量梯形公式的精确混叠恒等式和误差乘积上界，再加入确定性点噪声估计。

</div>

<div data-mb-exercise="ch70-ex03">

构造常数函数和单方向余弦函数的数据不可辨识例子，证明张量网格求积最坏误差下界，明确它与任意算法无关。

</div>

<div data-mb-exercise="ch70-ex04">

在总点数预算 $\prod_iN_i\le P$ 下证明最小方向指数的上界 $T$，并给出正整数选择，使其与 $T$ 最多相差 $\max_i a_i$。

</div>

<div data-mb-exercise="ch70-ex05">

对 $d=2,a_1=1/2,a_2=2$，总预算 $P=100$，按本章公式分配两个方向的点数，比较和均匀分配 $N_1=N_2=10$ 时的指数，以及点噪声如何影响最终收益。

</div>

[本章习题解答](SOLUTIONS.md#第七十章)
