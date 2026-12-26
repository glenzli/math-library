# 第二章　窗口多宽才能估计局部协方差

要估计正午附近相邻读数的协方差，可以取若干对相邻读数求乘积，再把这些乘积平均。窗口窄，离正午较远的数据就少，但平均时也没有多少项。窗口宽，有更多数据可用，却会把参数已经改变的时刻一起算进去。下面给出两项误差各自依赖窗口宽度的方式，并用同一个窗口思想估计自回归系数。

## 2.1　窗口乘积的偏差

沿用[第一章](01_frozen_time_autoregression.md)的模型。均值在每个时刻都为零。给定中心 $u\in[0,1]$、半宽 $b>0$、整数滞后 $0\le h<T$，令

$$
I_h=\{t:h+1\le t\le T,\ |t/T-u|\le b\},\qquad N_h=|I_h|.
$$

若 $N_h\ge1$，定义 $\widehat\gamma_h=N_h^{-1}\sum_{t\in I_h}X_{t,T}X_{t-h,T}$。两个下标都落在记录范围内。对窗口内某个 $t$，把 $X_{t,T}X_{t-h,T}-Y_t(u)Y_{t-h}(u)$ 写成

$$
(X_{t,T}-Y_t(u))X_{t-h,T}+Y_t(u)(X_{t-h,T}-Y_{t-h}(u)).
$$

对每项的期望用 Cauchy–Schwarz 不等式。第一因子的近似在 $|t/T-u|\le b$ 下使用，第二个时刻满足 $|(t-h)/T-u|\le b+h/T$。由（1.1）以及各序列的范数上界 $B$，得到

$$
|\mathbb E\widehat\gamma_h-\gamma_h(u)|
\le B\left(2C_0 b+\frac{C_0 h+2C_1}{T}\right).
\tag{2.1}
$$

## 2.2　乘积之间的协方差随距离衰减

在 $t\ge s$ 时，从 $s$ 向前展开递推可得

$$
\operatorname{Cov}(X_{t,T},X_{s,T})
=\operatorname{Var}(X_{s,T})\prod_{j=s+1}^t a(j/T).
$$

这是因为从 $s+1$ 开始加入的噪声独立于 $X_{s,T}$。由对称性，对任意 $s,t$，协方差绝对值至多为 $B^2\rho^{|t-s|}$。

中心联合高斯变量 $A,B',C,D$ 满足

$$
\operatorname{Cov}(AB',CD)=
\operatorname{Cov}(A,C)\operatorname{Cov}(B',D)
+\operatorname{Cov}(A,D)\operatorname{Cov}(B',C).
$$

从四维高斯的矩母函数 $\exp(w^\top\Sigma w/2)$ 取四个坐标变量一次的系数，得到三个两两配对的乘积，再扣除 $\mathbb E(AB')\mathbb E(CD)$。这个计算也适用于变量重复或协方差矩阵奇异的情形。应用到两个滞后乘积，令 $d=t-s$。第一项绝对值至多为 $B^4\rho^{2|d|}$。第二项至多为 $B^4\rho^{|d+h|+|d-h|}\le B^4\rho^{2|d|}$，因为 $|d+h|+|d-h|\ge 2|d|$。对于固定的 $t$，将这些界对所有整数 $s$ 求和，便有

$$
\operatorname{Var}(\widehat\gamma_h)
\le \frac{2B^4}{N_h}\left(1+2\sum_{d=1}^\infty\rho^{2d}\right)
=\frac{2B^4(1+\rho^2)}{N_h(1-\rho^2)}.
\tag{2.2}
$$

**定理 2.1（局部协方差均方误差）。** 将（2.1）的右端平方后加上（2.2）的右端，即为 $\mathbb E|\widehat\gamma_h-\gamma_h(u)|^2$ 的上界。固定内点 $u\in(0,1)$ 和滞后 $h$，设 $b=b_T\to0$ 且 $Tb_T\to\infty$，则估计在 $L^2$ 中收敛。在 $b_T=T^{-1/3}$ 时，均方误差为 $O(T^{-2/3})$。

**证明。** 均方误差等于方差加偏差平方，故有限样本结论由两式直接得到。对固定内点，充分大时整个窗口都位于可观察的范围 $[(h+1)/T,1]$ 内，其整数点数满足 $N_h=2Tb_T+O(1)$。又有 $1/T=o(b_T)$。因此这两个式子给出 $O(b_T^2+(Tb_T)^{-1})$ 的上界。两个要求让上界的两项都趋零，指定的半宽让两项有同一阶。

**反例 2.2（固定窗口可以保留偏差）。** 取 $a=0$、$\sigma(x)=1+x$，固定 $u\in(0,1)$ 与 $0<b<\min(u,1-u)$。对 $h=0$，期望是窗口内 $(1+t/T)^2$ 的算术平均。令 $T\to\infty$，由等距网格上的 Riemann 和收敛，极限为

$$
\frac1{2b}\int_{u-b}^{u+b}(1+x)^2\,dx=(1+u)^2+b^2/3.
$$

此时（2.2）给出方差趋零，故估计依均方趋于这个窗口平均值。中心的局部方差则为 $(1+u)^2$。

## 2.3　从两个滞后量估计局部自回归系数

第一章给出 $a(u)=\gamma_1(u)/\gamma_0(u)$ 和 $\gamma_0(u)\ge\sigma_*^2$。假定统一界 $\rho,\sigma_*$ 已知，记 $\Pi$ 为到 $[-\rho,\rho]$ 的截断，取

$$
\widehat a(u)=\Pi\left(\frac{\widehat\gamma_1}{\max\{\widehat\gamma_0,\sigma_*^2/2\}}\right).
$$

令 $d_0=\max\{\widehat\gamma_0,\sigma_*^2/2\}$。由于截断不会增大到允许值 $a(u)$ 的距离，其误差至多为

$$
\frac{|\widehat\gamma_1-\gamma_1(u)|+|a(u)|\,|d_0-\gamma_0(u)|}{d_0}
\le\frac{2}{\sigma_*^2}\left(|\widehat\gamma_1-\gamma_1(u)|+\rho|\widehat\gamma_0-\gamma_0(u)|\right).
$$

最后一步使用 $d_0\ge\sigma_*^2/2$，以及对 $\gamma_0(u)\ge\sigma_*^2$ 施加同一下限截断时该值保持不变，故 $|d_0-\gamma_0(u)|\le|\widehat\gamma_0-\gamma_0(u)|$。逐项平方后用 $(x+y)^2\le2x^2+2y^2$，定理 2.1 就给出局部系数估计的均方一致性及同阶的上界。

例如，在一个有 $\rho=3/4,\sigma_*=1$ 的模型里，若窗口给出 $\widehat\gamma_0=8/5,\widehat\gamma_1=4/5$，分母无需调整，得到 $\widehat a(u)=1/2$。若一小段数据给出 $\widehat\gamma_0=1/5,\widehat\gamma_1=3/5$，分母取 $1/2$，所得比值为 $6/5$，最后返回 $3/4$。这两个限制分别防止分母过小和系数离开模型所允许的范围。

## 习题

<div data-mb-exercise="ls-02-01">

**练习 2.1。** 取 $a=0,\sigma(x)=1+x$，$T=5,u=3/5,b=1/5,h=0$。找出选进窗口的下标，求 $\widehat\gamma_0$ 的精确期望、偏差和方差。

</div>

<div data-mb-exercise="ls-02-02">

**练习 2.2。** 在恒定系数的平稳模型中，记 $v=\sigma^2/(1-a^2)$。求连续 $N$ 项的平方平均值的精确方差，并证明乘以 $N$ 后的极限为 $2v^2(1+a^2)/(1-a^2)$。计算 $a=1/2,\sigma=1$ 的极限值。

</div>

<div data-mb-exercise="ls-02-03">

**练习 2.3。** 固定 $u=1/3,h=2$。比较 $b_T=T^{-1/3}$ 与 $b_T=T^{-1/2}$ 时的窗口点数阶、（2.1）给出的偏差上界阶，以及（2.2）给出的方差上界阶。说明哪个设置从这两式得到更快的均方误差上界。

</div>

<div data-mb-exercise="ls-02-04">

**练习 2.4。** 设 $\rho=3/4,\sigma_*=1$，在某个时刻有 $\gamma_0(u)=4/3,\gamma_1(u)=2/3$。若估计值是 $\widehat\gamma_0=1/4,\widehat\gamma_1=1/2$，求没有调整的比值、仅调整分母的比值、最终估计和误差。若两项估计恰好均为零，公式又返回什么？

</div>

<div data-mb-exercise="ls-02-05">

**练习 2.5。** 取 $a=0,\sigma=1,u=1/2,b_T=1/(2T)$、$h=0$，只考虑偶数 $T$。证明估计的期望虽然等于目标，却不依概率收敛到目标。给出 $\mathbb P(|\widehat\gamma_0-1|>1/2)$ 的严格正下界。

</div>
