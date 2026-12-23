# 第十五章　换一个窗，为什么频谱的偏差可以少一阶

看一条振动记录的频谱，压掉细碎起伏的同时，也可能把本来陡峭的谱峰压低。第十章的 Bartlett 窗对稍远的滞后立即做线性衰减，这一步不一定是减小噪声所必需的：在窗中央先保持平坦、再快速收尾，可少改动那些最稳定的短滞后。本章算出二阶滞后窗究竟少掉哪一项偏差，展示带宽与均方误差怎样重新配平，同时检查一种常被跳过的代价：偏差更小的窗，不一定保证每条具体记录都估出非负谱。

## 15.1 两类权重误差要分别记账

沿用[第九章](09_periodogram_fejer_and_white_noise.md)的频率归一化，即 $f(\omega)=\sum_{h\in\mathbb Z}\gamma(h)e^{-ih\omega}$，频率积分使用 $d\omega/(2\pi)$。假设已知序列均值为零，用分母固定为 $n$ 的样本自协方差
$$
\widehat\gamma_n(h)=\frac1n\sum_{t=0}^{n-1-|h|}X_t X_{t+|h|}
\quad(|h|<n).
$$
取实偶窗 $w$，满足 $w(0)=1,\ |w|\le1$，且在 $[-1,1]$ 之外为零。记 $1\le M<n$，定义
$$
\widehat f_{n,M}(\omega)=\sum_{|h|\le M}w(h/M)\widehat\gamma_n(h)e^{-ih\omega}.
$$
由于 $\mathbb E\widehat\gamma_n(h)=(1-|h|/n)\gamma(h)$，期望所用权重是 $w(h/M)(1-|h|/n)$：一个因子是人为选择的窗，另一个来自长度为 $n$ 的记录只提供 $n-|h|$ 个乘积。

**定理 15.1（二阶窗的偏差）。** 若 $|1-w(u)|\le A u^2$ 对所有 $u\in\mathbb R$ 成立，并且 $\sum_h h^2|\gamma(h)|<\infty$，则
$$
\sup_\omega|\mathbb E\widehat f_{n,M}(\omega)-f(\omega)|
 \le \frac A{M^2}\sum_h h^2|\gamma(h)|+
       \frac1n\sum_h|h|\,|\gamma(h)|.
$$
若另有 $w(u)=1-\kappa u^2+o(u^2)$（$u\to0$）、$M\to\infty$、$M^2/n\to0$，则
$$
\sup_\omega\left|M^2\bigl(\mathbb E\widehat f_{n,M}(\omega)-f(\omega)\bigr)
-\kappa f''(\omega)\right|\longrightarrow0 .
$$

**证明。** 先将权重与一的差分成 $(w(h/M)-1)-|h|w(h/M)/n$。在 $|h|>M$ 时后者为零，所以同一式也给漏掉的 $\gamma(h)$。按两个估计分别求和，得到第一条。为求主项，把第一部分乘 $M^2$，每个固定 $h$ 的系数趋向 $-\kappa h^2$，并由 $Ah^2$ 一致控制。对绝对可和的 $h^2|\gamma(h)|$ 用支配收敛，且每个复指数的模为一，得到关于频率一致的极限 $-\kappa\sum_h h^2\gamma(h)e^{-ih\omega}=\kappa f''(\omega)$。第二部分乘 $M^2$ 后由 $M^2/n\to0$ 消失。 $\square$

例如 Hann 滞后窗在 $|u|\le1$ 上为 $w(u)=(1+\cos(\pi u))/2$，其余为零。它满足全域条件，可用 $A=\pi^2/4$，并且 $\kappa=\pi^2/4$。若真实谱在峰顶的曲率为负，窗的主偏差也为负；这就是削峰在局部计算中的具体表现。

## 15.2 更小的偏差允许不同的带宽

仍在[第十三章](13_bartlett_spectra_without_gaussianity.md)的线性过程设定下，记 $J=\sum_j|\psi_j|$，扰动方差为 $\sigma^2$、四阶累积量为 $\kappa_4$。这里的估计同样是对样本的二次型，条目为 $n^{-1}w((i-j)/M)\cos((i-j)\omega)$。它在带外为零，每条目的模至多 $1/n$。第十三章的两个方差估计仅用这两个性质：前者给 $\|A\|_F^2\le(2M+1)/n$，后者仍让搬到扰动坐标后的对角平方和不超过 $J^4/n$。因此
$$
\operatorname{Var}(\widehat f_{n,M}(\omega))\le
\frac{J^4}{n}\left[2\sigma^4(2M+1)+\max(\kappa_4,0)\right] .
$$
当定理 15.1 的二阶协方差矩可和时，均方误差有一致上界 $O(M^{-4}+M/n+n^{-2})$。取 $M$ 为 $n^{1/5}$ 的量级，得到 $O(n^{-4/5})$。此前 Bartlett 窗在更弱的一阶矩条件下给 $O(n^{-2/3})$；因此改善既用到了窗中央的二次平坦，也用到了能控制较远滞后的更强条件。经典的滞后窗均方误差理论见 [Parzen 的原论文](https://doi.org/10.1111/j.2517-6161.1958.tb00296.x)。

## 15.3 降低偏差不等于每个读数非负

Bartlett 窗与非负频域核相连；而 $w(u)\ge0$ 只表示滞后权重非负，不表示其离散 Fourier 和也非负。以 Hann 窗、$M=3$ 为例，非零权重是 $w(0)=1,w(1/3)=3/4,w(2/3)=1/4$ 及镜像。对应的频域核为
$$
1+\tfrac32\cos\omega+\tfrac12\cos(2\omega)
   =(\cos\omega+1)(\cos\omega+1/2),
$$
在余弦落于 $(-1,-1/2)$ 时为负。具体样本也可以产生负谱估计，练习 15.3 给出一个有限长度的反例。

若只关心逐点估计，可把负值截成零。因为 $f(\omega)\ge0$，这一步不增加该频点的平方误差：原估计非负时不变，原估计为负时，零点更靠近真值。截断会改变积分与傅里叶系数，不应再宣称它保留了原窗估计的自协方差结构。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 取 $X_t=\xi_t+\xi_{t-1}/2$、扰动方差为一。对 Hann 窗写出精确期望偏差，并以 $M^2/n\to0$ 为条件，核对它的二阶主项。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 比较 Bartlett 窗与 Hann 窗在相应协方差矩可和假设下的偏差阶。若方差项都是 $M/n$ 量级，分别用哪一个带宽阶配平上界，得到的均方误差阶是多少？

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 对实样本 $x_t=(-1)^t$（$0\le t<n$），取 Hann 窗和 $M=3$。在 $\cos\omega=3/4$ 处直接算谱估计，并说明最短需要多少个样本才让该值严格为负。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 证明把任意谱估计的负部截掉不增加任一频点的平方误差。对本章窗估计，比较截断前后的频率平均值；若在某频点严格为负，何时会有严格差异？

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 把连续近似下的均方误差写成 $a/M^4+bM/n$（$a,b>0$）。对 $M>0$ 求最优带宽与最优误差的阶，并说明若主偏差系数 $a=0$，为何不能照搬这个最优点。

</div>
