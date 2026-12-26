# 第七十三章　截断酉矩阵的独立半径与非均匀极限圆盘

上一章的谱密度具有圆盘幂权；与复 Ginibre 系综一样，积分角度就能把无序半径变成独立随机变量。但现在对应的变量是 Beta，而不是 Gamma。这个区别决定了大维数时极限密度不再是圆盘内的常数：保留原矩阵固定比例的情况下，外圈的单位面积会容纳更多特征值。本章还利用显式半径表征排除极限圆盘外的最大模离群点。

## 73.1　核与径向计数生成式

继续设 $L=N-n\ge n$，令 $w(z)=(1-|z|^2)^{L-1}\mathbf1_{\{|z|<1\}}$，$h_k$ 为 (72.3) 的范数。令
$$
K_{n,L}(z,u)=\sqrt{w(z)w(u)}
\sum_{k=0}^{n-1}\frac{z^k\bar u^k}{h_k}.
$$
这是复平面面积测度上的有限秩正交投影核，因为 $\sqrt{w(z)}z^k/\sqrt{h_k}$ 正交归一。由与第二十章相同的有限行列式展开，谱密度等于 $\det[K_{n,L}(z_i,z_j)]/n!$。对于实值有界可测的 $f$，一点、二点强度以及投影性质给出
$$
\begin{aligned}
\mathbb E\sum_i f(z_i)&=\int f(z)K_{n,L}(z,z)d^2z,\\
\operatorname{Var}\left(\sum_i f(z_i)\right)
&=\int f(z)^2 K_{n,L}(z,z)d^2z-\iint f(z)f(u)|K_{n,L}(z,u)|^2d^2z\,d^2u\\
&\le n\|f\|_\infty^2.
\end{aligned}
\tag{73.1}
$$
最后不等式中被减去的项是有限矩阵 $(\langle f\phi_i,\phi_j\rangle)$ 的平方 Frobenius 范数，非负；$\int K(z,z)d^2z=n$。这给经验谱测度的波动控制，不需把谱点看成独立样本。

**命题 73.1（独立 Beta 半径）。** 令 $Y_k$ 相互独立，且 $Y_k\sim\operatorname{Beta}(k,L)$（$1\le k\le n$）。则
$$
\{|z_i|^2:1\le i\le n\}\stackrel d=\{Y_k:1\le k\le n\}
\tag{73.2}
$$
为无序多重集的等分布。

**证明。** 在 (72.3) 展开平方 Vandermonde，令 $z_i=\sqrt{x_i}e^{i\theta_i}$。对各角度积分，只有两份排列在每个坐标的指数都相等时非零；径向密度是 $\prod_{k=1}^n x_{\sigma(k)}^{k-1}(1-x_{\sigma(k)})^{L-1}/\mathrm B(k,L)$ 在所有排列上的均匀混合。因此无序平方模服从 (73.2)。证毕。

于是对 $0\le a\le1$，圆盘平方半径 $a$ 内的个数 $D(a)$ 与 $\sum_k\mathbf1_{\{Y_k\le a\}}$ 同分布，均值和方差都是 Bernoulli 概率的求和。最大模 $\mathcal R$ 满足
$$
\Pr(\mathcal R\le \sqrt a)=\prod_{k=1}^n\Pr(Y_k\le a).
\tag{73.3}
$$

## 73.2　从 Beta 的均值曲线重建极限密度

令 $n,N\to\infty$ 且 $n/N\to c\in(0,1/2]$，每阶均要求 $L=N-n\ge n$，于是 $L/n\to\lambda=(1-c)/c\ge1$。

**定理 73.2（截断酉矩阵的整体谱）。** 经验谱测度 $n^{-1}\sum_i\delta_{z_i}$ 依概率弱收敛至单位圆盘内的概率测度，其面积密度为
$$
p_c(z)=\frac{1-c}{\pi c(1-|z|^2)^2}\mathbf1_{\{|z|<\sqrt c\}}.
\tag{73.4}
$$

**证明。** 由 Beta 积分，
$$
\mathbb E Y_k=\frac{k}{k+L},\quad
\operatorname{Var}(Y_k)=\frac{kL}{(k+L)^2(k+L+1)}
\le\frac{1}{4(L+1)}.
$$
对任意连续 $g:[0,1]\to\mathbb R$，其一致连续性、Chebyshev 不等式与上式给出
$$
\max_{1\le k\le n}\left|\mathbb E g(Y_k)-g(k/(k+L))\right|\to0.
$$
具体地，对任意 $\delta>0$，绝对值至多 $\omega_g(\delta)+2\|g\|_\infty/[4(L+1)\delta^2]$；先令 $n$ 大，再令 $\delta$ 小。由于 $L/n\to\lambda>0$，函数 $t/(t+L/n)$ 在 $[0,1]$ 一致收敛至 $t/(t+\lambda)$。Riemann 和遂给
$$
\frac1n\mathbb E\sum_i g(|z_i|^2)
\to\int_0^1 g\left(\frac{t}{t+\lambda}\right)dt
=\int_0^c g(x)\frac{\lambda}{(1-x)^2}\,dx.
$$
最后一步使用 $t=\lambda x/(1-x)$，其终点 $t=1$ 对应 $x=c$。谱分布具有共同旋转不变性，所以对任意实值连续 $f$ 在闭单位圆盘上，其经验积分的期望等于取径向检验函数
$$
g(x)=\frac1{2\pi}\int_0^{2\pi}f(\sqrt{x}e^{i\theta})d\theta
$$
所得到的期望。该函数连续，代入上一式，将 $x=|z|^2$ 的径向密度化为面积密度即 (73.4)，积分为一。再用 (73.1) 得经验积分方差至多 $\|f\|_\infty^2/n$，依概率趋于其确定极限。由于每阶的谱都支撑于闭单位圆盘，取连续函数的可数稠密族可把这些积分的依概率收敛升级为弱拓扑中的依概率收敛：用有限项控制有界度量的头部，统一控制几何权重的尾部。证毕。

对平方半径 $x\in[0,c]$，极限累计质量为 $\lambda x/(1-x)$；在 $x\ge c$ 时为一。边界没有原子。故 $D(x)/n$ 也依概率趋于以上累计质量（连续函数从内外近似圆盘指示函数，误差可由极限测度的无边界质量控制）。例如 $c=1/2$ 时，半径为极限圆盘半径的一半的区域即 $x=1/8$，累计质量仅为 $1/7$，明显小于均匀圆盘的四分之一。

## 73.3　最大模没有固定距离的离群点

**引理 73.3（Beta 的二项尾表示）。** 对正整数 $k,L$ 和 $a\in[0,1]$，
$$
\Pr(\operatorname{Beta}(k,L)>a)
=\Pr(\operatorname{Bin}(k+L-1,a)\le k-1).
\tag{73.5}
$$

**证明。** 取 $k+L-1$ 个独立 $[0,1]$ 均匀变量。第 $k$ 小的取值在 $u$ 附近的密度为 $(k+L-1)!u^{k-1}(1-u)^{L-1}/[(k-1)!(L-1)!]$：选择落入微小区间的一个变量、左边的 $k-1$ 个变量、右边的 $L-1$ 个变量，相乘并取区间长度的一阶项。它恰是 Beta 密度；第 $k$ 小的值超过 $a$ 等价于至多 $k-1$ 个样本不超过 $a$，于是得到 (73.5)。证毕。

**定理 73.4（最大模的极限）。** 在定理 73.2 的比例条件下，$\mathcal R\to\sqrt c$ 依概率。

**证明。** 由 (73.2)，$\mathcal R^2$ 可用 $\max_k Y_k$ 表示，且 $\mathbb E Y_n=n/N\to c$、$\operatorname{Var}(Y_n)\to0$，故 $\Pr(\mathcal R^2<c-\varepsilon)\to0$。为控制上侧，先证明 Beta$(k,L)$ 随 $k$ 随机增大：取一组独立率一指数变量，其前 $k$ 个和为 $A_k$，另独立取 $B\sim\operatorname{Gamma}(L,1)$。由 Gamma 比值公式 $A_k/(A_k+B)\sim\operatorname{Beta}(k,L)$，这些比值随 $k$ 非减，故尾概率非减（只是用来比较分布的耦合，并不取代 (73.2) 的独立表示）。

固定 $a=c+\varepsilon<1$，由并集界及 (73.5)，
$$
\Pr(\mathcal R^2>a)\le n\,\Pr(Y_n>a)
=n\,\Pr(\operatorname{Bin}(N-1,a)\le n-1).
$$
令 $J$ 为该二项变量。对 $\theta>0$ 指数 Markov 界给
$$
\Pr(J\le n-1)\le\exp(\theta(n-1))(1-a+ae^{-\theta})^{N-1}.
$$
将对数除以 $N-1$，极限为 $\theta c+\log(1-a+ae^{-\theta})$，它在 $\theta=0$ 为零且导数为 $c-a<0$。选一个充分小的固定正 $\theta$，极限严格负，于是上界指数下降，连同前因子 $n$ 仍趋于零。$a\ge1$ 时上尾本来为空。平方根连续，故得结果。证毕。

这证明的是固定尺度的谱边，不是最大模的精确涨落分布。同时 (73.4) 的密度与最大模的极限并不自动推出最大模超出边缘一定量级的概率，还需要更细的 Beta 尾渐近。

## 习题

[查看本章题解](SOLUTIONS.md#第七十三章)

<div data-mb-exercise="ch73-ex01">

**习题 73.1。** 对 $n=2,L=2$，直接积分两个 Beta 密度，求 $\Pr(\mathcal R^2\le a)$ 于 $0\le a\le1$ 的显式多项式。

</div>

<div data-mb-exercise="ch73-ex02">

**习题 73.2。** 对任意 $n$、$L\ge n$，求 $\mathbb E\sum_i |z_i|^2$ 的有限求和公式。再在比例条件下推出每点平方模的平均极限，化为含 $\lambda$ 的显式对数表达。

</div>

<div data-mb-exercise="ch73-ex03">

**习题 73.3。** 从 (73.4) 对面积直接积分核对概率归一性，并在 $c=1/3$ 时求使极限谱有一半质量落入圆内的对应半径。

</div>

<div data-mb-exercise="ch73-ex04">

**习题 73.4。** 对 $n=2,L=2$、$a=1/2$，求平方半径不超过 $a$ 的谱点个数的全部三个概率，并计算其方差。

</div>

<div data-mb-exercise="ch73-ex05">

**习题 73.5。** 对固定比例序列及 $a>c$、$a<1$，用定理 73.4 中的指数 Markov 界说明最大平方模大于 $a$ 的概率可求和。若各阶矩阵定义在同一个概率空间上且每个 $n$ 仅取一个矩阵，据此给出最大模上极限的几乎必然结论。

</div>
