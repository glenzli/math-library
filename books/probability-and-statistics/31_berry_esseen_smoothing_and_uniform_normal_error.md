# 第三十一章　Berry–Esseen 不等式与一致正态逼近

知道标准化样本均值会趋于正态，并没有告诉我们一百条、还是一万条记录才使正态刻度够用。一个阈值刚好落在离散数据的跳点上，也可能比附近阈值难近似得多。本章把分布函数先平滑一点，使特征函数只需在一段有限频率内比较；再用目标正态分布的密度上界把平滑的误差收回来，得到对所有阈值同时成立的误差上界。

## 31.1 Fourier 平滑不等式

记 $F,G$ 是两个有限第一绝对矩的分布函数，特征函数为 $f,g$，并设 $G$ 有有界密度，界为 $M$。以下记 $D=\sup_x|F(x)-G(x)|$。

**引理 31.1（一个 Fourier 平滑界）。** 存在绝对常数 $A<\infty$，使对任意 $T>0$，
$$
D\le A\left(\int_{-T}^T\frac{|f(t)-g(t)|}{|t|}\,dt+\frac{M}{T}\right).
\tag{31.1}
$$
在零点的积分按其可积延拓处理。

**证明。** 取偶的概率密度 $K$，正比于 $(\sin(x/4)/(x/4))^4$，零点按连续值取。由于尾部为 $O(|x|^{-4})$，它有有限第一绝对矩。它的 Fourier 变换支持于 $[-1,1]$：未经归一化的四次方是四个独立 $\operatorname{Unif}[-1/4,1/4]$ 之和的特征函数，反演给出的密度支持于该区间。写 $K_T(x)=TK(Tx)$，它的 Fourier 变换在 $[-T,T]$ 外为零，绝对值至多一。

令 $\delta=F-G$。卷积后的密度差可 Fourier 反演为频率函数 $(f-g)\widehat K_T$；积分一次，$\delta*K_T$ 的反演频率函数可取 $(f-g)\widehat K_T/(-it)$。具体说，两边求导得到同一个密度差，且右端反演是可积频率函数的 Fourier 变换，趋向零于无穷处；左端分布函数差也趋零，故积分常数为零。有限第一绝对矩保证零点附近 $|f-g|=O(|t|)$，这就得到
$$
\|\delta*K_T\|_\infty\le (2\pi)^{-1}\int_{-T}^T |f(t)-g(t)|/|t|\,dt .
$$
最后把平滑收回来。固定 $a>0$ 使 $\alpha=\int_{-\infty}^aK(z)dz>1/2$。在 $y\le a/T$ 时，$x+a/T-y\ge x$，故由 $F$ 不减及 $G$ 的 Lipschitz 界，
$$
\delta(x+a/T-y)\ge\delta(x)-M(a/T-y).
$$
另一侧用 $\delta\ge-D$。与 $K_T(y)$ 积分得到
$$
(\delta*K_T)(x+a/T)\ge
\alpha\delta(x)-(1-\alpha)D-\frac MT\int_{-\infty}^a(a-z)K(z)dz .
$$
若正偏差逼近 $D$，令 $\delta(x)\uparrow D$ 即可解出上界。若负偏差逼近 $-D$，在 $x-a/T$ 处对 $y\ge-a/T$ 用 $F$ 不减给出相反不等式，再由 $K$ 的偶性得到同一界。有限第一绝对矩使余项有限，而分母 $2\alpha-1$ 为正，故得式 (31.1)。$\square$

## 31.2 Berry–Esseen 一致误差界

设 $X_1,\ldots,X_n$ 独立同分布，$\mathbb EX_1=0$、$\mathbb EX_1^2=1$，并令 $\beta=\mathbb E|X_1|^3<\infty$。写 $S_n=n^{-1/2}\sum_i X_i$。均方范数到三阶范数的单调性给 $\beta\ge1$。

**定理 31.2（独立同分布的 Berry–Esseen 界）。** 存在绝对常数 $C<\infty$，使
$$
\sup_x|\Pr(S_n\le x)-\Phi(x)|\le C\beta/\sqrt n .
\tag{31.2}
$$

**证明。** 令 $\chi(u)=\mathbb E e^{iuX_1}$。Taylor 余项由三阶绝对矩控制：
$$
|\chi(u)-(1-u^2/2)|\le\beta|u|^3/6 .
$$
当 $|u|\le1/\beta$，有 $1-u^2/2\ge0$，因此 $|\chi(u)|\le 1-u^2/3\le e^{-u^2/3}$。再由 $|e^{-u^2/2}-(1-u^2/2)|\le u^4/8$，在这段上得到 $|\chi(u)-e^{-u^2/2}|\le C_1\beta|u|^3$。比较 $n$ 次幂时，直接使用 $|z^n-w^n|\le n|z-w|\max(|z|,|w|)^{n-1}$。于 $|t|\le\sqrt n/\beta$ 取 $u=t/\sqrt n$，若 $n\ge2$ 即有
$$
|\chi(t/\sqrt n)^n-e^{-t^2/2}|
\le C_1\frac{\beta |t|^3}{\sqrt n}e^{-t^2/6}.
$$
引理 31.1 取 $T=\sqrt n/\beta$，被积式除以 $|t|$ 后由 $|t|^2 e^{-t^2/6}$ 在全轴上的有限积分统一控制；$M/T$ 对高斯目标同为常数乘 $\beta/\sqrt n$。$n=1$ 可因 $D\le1,\beta\ge1$ 调大常数覆盖。$\square$

这个证明不是把普通中心极限定理的逐点特征函数极限直接当成数值误差。用幂次产生的高斯衰减，使可用频率窗口随 $n$ 增大时误差仍可积分。经典的 Fourier 途径见 [Esseen 的原论文](https://archive.ymsc.tsinghua.edu.cn/pacm_paperurl/20170108203120822391654)。

## 31.3 格点分布的误差下界

**例 31.3（二点分布达到同一量级）。** 令 $X_i$ 等概率取 $\pm1$，$n=2m$。则 $S_n=0$ 的质量为 $\binom{2m}{m}/4^m\sim1/\sqrt{\pi m}$，由 Stirling 公式所得。任何在零点连续的 $G$ 与含一个大小为 $a$ 的跳跃的 $F$ 比较，在左极限和右连续值两处至少有一个误差不小于 $a/2$：它们之间相差 $a$，同一连续参考值不能同时离两边都小于 $a/2$。因此至少在偶数子列上，统一正态误差不可能是 $o(n^{-1/2})$，即使所有矩都存在。

## 31.4 绝对误差的适用范围

式 (31.2) 保证的是阈值概率的**绝对**误差，对任何固定或随样本改变的阈值都同时有效。若关注的是一个早已小到远低于这个上界的尾概率，仅凭 Berry–Esseen 就很难说它的**相对**误差有多小。[下一章](32_binomial_moderate_deviations_and_relative_tail_error.md)在二项模型里利用精确的倾斜和格点尾和，回答后一种问题。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 若 $X=(I-p)/\sqrt{p(1-p)}$ 且 $I$ 是 Bernoulli$(p)$，算出 $\mathbb E|X|^3$。当 $p$ 靠近零时，上界变大与哪一类抽样现象有关？

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 将式 (31.2) 改写成均值为 $\mu$、方差为 $\sigma^2>0$ 的样本均值公式。若在全部读数上同时加一个常数并乘以正数，标准化后的误差上界怎样变？

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 若 $F$ 与连续的 $G$ 在上确界范数下相差至多 $\delta$，给出任意闭区间的概率差界。注意区间左端可能是 $F$ 的原子位置。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 对例 31.3，计算 $F(0)-1/2$ 的准确值，核对它已经等于中央跳幅的一半。用 Stirling 写出对应的渐近常数。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 在第 31.1 题中允许每个样本量 $n$ 有不同 $p_n$，但每一行内仍独立同分布。给出式 (31.2) 使正态误差趋零的一个条件，并说明 $np_n\to\lambda\in(0,\infty)$ 时为何不能从它推出正态近似。

</div>
