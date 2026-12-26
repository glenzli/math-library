# 第二章　周期杆的高频响应和经典极限

沿杆交替施加正负体载荷，变化尺度越短，对应变梯度的惩罚越明显。若把杆的两端作周期识别，单个正弦载荷只激发同一个波数，这个效应就能精确计算。比较加入和移除内部长度后的结果，还可以分清某个固定载荷下的收敛，与对所有同样大小的载荷都成立的误差界。

## 2.1　每个波数都有一个明确的响应

设 $x$ 以 $2\pi$ 为周期，保留[第一章](01_variation_and_end_conditions.md)的常数 $E>0$ 与 $\ell>0$，施加实值平方可积的零均值载荷 $f$。也规定 $u$ 的均值为零，消去加常数的自由。记

$$
\widehat g_k=\frac1{2\pi}\int_0^{2\pi}g(x)e^{-ikx}dx,\qquad
\|g\|_2^2=\frac1{2\pi}\int_0^{2\pi}|g(x)|^2dx .
$$

## 2.2　高频抑制与不同阶导数的估计

**定理 2.1（周期 Fourier 响应）。** 零均值周期方程 $E(-u''+\ell^2u'''')=f$ 有唯一解 $u_\ell\in H^4$，其非零频率为

$$
\widehat{u_\ell}_k=\frac{\widehat f_k}{E k^2(1+\ell^2k^2)},\quad k\ne0.
$$

令 $u_0$ 为经典周期方程 $-Eu_0''=f$ 的唯一零均值解。则

$$
\begin{aligned}
\|u_\ell-u_0\|_2&\le \frac{\ell^2}{E}\|f\|_2,\\
\|(u_\ell-u_0)'\|_2&\le\frac{\ell}{2E}\|f\|_2,\\
\|(u_\ell-u_0)''\|_2&\le\frac{1}{E}\|f\|_2 .
\end{aligned} \tag{2.1}
$$

对每个固定的 $f$，当 $\ell\downarrow0$，三个差值范数都趋于零。

**证明。** 对 $e^{ikx}$，二阶与四阶导数的乘子分别为 $-k^2$ 与 $k^4$，因此各个非零系数由代数等式唯一确定。因为 $k^4|\widehat{u_\ell}_k|\le|\widehat f_k|/(E\ell^2)$，这些系数定义一个 $H^4$ 解。$k=0$ 处的等式要求 $\widehat f_0=0$；令 $\widehat{u_\ell}_0=0$ 完成唯一性。经典情形用同样计算，以 $Ek^2$ 为分母。

相减得到

$$
\widehat{u_\ell-u_0}_k=-\frac{\ell^2}{E(1+\ell^2k^2)}\widehat f_k.
$$

零阶乘子的模至多为 $\ell^2/E$。一阶乘子的模为 $(\ell/E)x/(1+x^2)$，其中 $x=\ell|k|$，由 $(x-1)^2\ge0$ 得上界 $\ell/(2E)$。二阶乘子的模至多为 $1/E$。Parseval 恒等式给出 (2.1)。对固定 $f$，每个二阶差值乘子也逐点随 $\ell\downarrow0$ 而消失，其平方和由 $\sum_k|\widehat f_k|^2/E^2$ 控制，故支配收敛给出二阶范数收敛。$\square$

## 2.3　为什么二阶误差的统一界不能变小

取 $f=F\cos(kx)$，其中 $k$ 为正整数且 $F\ne0$。$u_\ell$ 的振幅是 $F/[Ek^2(1+\ell^2k^2)]$，与经典振幅相比缩小因子 $1/(1+\ell^2k^2)$。如果 $\ell=1/3$ 且 $k=3$，两个振幅之比为 $1/2$。若 $k$ 远大于 $1/\ell$，差异更大。

对这种单频率载荷，

$$
\frac{\|(u_\ell-u_0)''\|_2}{\|f\|_2}
=\frac{1}{E}\,\frac{\ell^2k^2}{1+\ell^2k^2}.
$$

对每个固定的正 $\ell$，令 $k$ 无界增长，就可把这个比值任意接近 $1/E$。所以二阶差值在 $L^2$ 载荷单位球上的最坏界总是 $1/E$。这与对固定 $f$ 的收敛相容，因为用越来越高的单频载荷去逼近最坏界，需要每次更换载荷。

## 习题

<div data-mb-exercise="gradient-periodic-single-mode">

**2.1　一个明确的高频减弱比例。** 取 $E=2$、$\ell=1/3$、$f=4\cos(3x)$。求 $u_\ell$、$u_0$ 与两个振幅之比。

</div>

<div data-mb-exercise="gradient-periodic-nonzero-mean">

**2.2　常量载荷能否平衡。** 若 $f(x)=1$，证明没有周期解。分别用 Fourier 零模和在一周期上积分解释。

</div>

<div data-mb-exercise="gradient-periodic-second-derivative-worst-case">

**2.3　二阶最坏界。** 固定 $\ell>0$，构造一列范数为一的实载荷，使二阶误差范数趋于 $1/E$。再说明为何这不能否定固定载荷的收敛。

</div>

<div data-mb-exercise="gradient-periodic-load-regularity">

**2.4　更光滑载荷带来的改进。** 若 $f\in H^1$，从 $x^2/(1+x^2)\le x/2$ 推导 $\|(u_\ell-u_0)''\|_2\le\ell\|f'\|_2/(2E)$。

</div>

<div data-mb-exercise="gradient-periodic-sharp-first-derivative">

**2.5　什么时候一阶界能取等。** 选 $\ell=1/N$，其中 $N$ 为正整数。用一个实正弦或余弦载荷说明 (2.1) 的一阶界可以恰好取等。

</div>
