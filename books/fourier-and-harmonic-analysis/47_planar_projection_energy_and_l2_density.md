# 第四十七章　平面投影：平均能量何时推出正长度

一张平面图形从不同方向压成一条线，得到的长度或维数可能完全不同。只看一个方向，甚至可能把一条线段压成一个点；但对方向做平均，有时可以使用同一份平面能量统一控制。在维数不到一的范围里，用两点投影距离直接积分就够了。为了得到投影的正长度，则可以换到 Fourier 端：一条投影的频谱恰好是二维频谱的一条切片，而方向平均把这些切片重新拼成上章的 Riesz 能量。

## 47.1 直接平均两点距离

设有限非零正测度 $\mu$ 集中在紧集 $E\subset\mathbb R^2$ 上。令 $e_\theta=(\cos\theta,\sin\theta)$，$\pi_\theta(x)=x\cdot e_\theta$，$\mu_\theta=(\pi_\theta)_\#\mu$，其中 $0\le\theta<\pi$。若 $0<s<1$ 且 $v\ne0$，

$$
\int_0^\pi |v\cdot e_\theta|^{-s}\,d\theta
=c_s |v|^{-s},\qquad c_s=\int_0^\pi|\cos\theta|^{-s}\,d\theta<\infty .
$$

这里改变参考方向只平移了一个 $\pi$ 周期函数；余弦在零点附近按一次幂消失，所以角积分恰在 $s<1$ 时可积。由 Tonelli，

$$
\int_0^\pi I_s(\mu_\theta)\,d\theta=c_s I_s(\mu).
$$

对角线的核按扩展值解释。若 $I_s(\mu)<\infty$，则几乎每个方向的投影测度都有有限 $s$-能量，而它集中在 $\pi_\theta(E)$，由上一章的覆盖下界得 $\dim_{\rm H}\pi_\theta(E)\ge s$。这个证明没有把一个例外方向偷偷排除为“无关”：它只给关于方向 Lebesgue 测度的几乎处处结论。

## 47.2 Fourier 切片与平方可积密度

线性投影的定义直接给

$$
\widehat{\mu_\theta}(t)=\widehat\mu(t e_\theta).
$$

这里对 $t$ 用整条实线；正负 $t$ 配合半圈 $\theta$，恰好把除零外整个平面的极角各走一次。极坐标换元得到

$$
\int_0^\pi\int_{\mathbb R}|\widehat{\mu_\theta}(t)|^2\,dt\,d\theta
=\int_{\mathbb R^2}\frac{|\widehat\mu(\xi)|^2}{|\xi|}\,d\xi
= 2\pi I_1(\mu).
$$

最后一式来自上章 $d=2,s=1$ 时的常数 $c_{2,1}=1/(2\pi)$。若平面 $I_1(\mu)<\infty$，则几乎处处 $\widehat{\mu_\theta}\in L^2(\mathbb R)$。若只知道某个 $s>1$ 的能量有限，也同样推出 $I_1<\infty$，因为距离小于一和大于一可以分别用 $|x-y|^{-s}$ 与常数一控制。

有限测度 $\nu$ 若 $\widehat\nu\in L^2(\mathbb R)$，由 [Plancherel 定理](07_fourier_inversion_and_plancherel.md) 可找 $L^2$ 函数 $f$ 使 $\widehat f=\widehat\nu$。在 Schwartz 测试函数上作 Fourier 反演并与 Plancherel 配对，得到 $\int\psi\,d\nu=\int\psi(x)f(x)\,dx$，故 $\nu=f\,dx$。对投影而言，记这一密度为 $f_\theta$，那么

$$
\int_0^\pi \|f_\theta\|_{2}^2\,d\theta=I_1(\mu).
$$

这比“几乎所有投影绝对连续”更精确：它同时给出了密度平方范数的平均预算。

## 47.3 从密度得到长度，仍不排除例外

记总质量为 $m>0$。因 $f_\theta$ 集中在紧集 $\pi_\theta(E)$，Cauchy–Schwarz 给

$$
m^2\le |\pi_\theta(E)|\,\|f_\theta\|_2^2.
$$

所以只要 $I_1(\mu)<\infty$，几乎所有方向的投影都有正 Lebesgue 长度。这个证明不要求平面测度本身具有二维密度。例如把三分 Cantor 测度与竖直线段上的均匀概率作乘积，能量足以推出几乎所有投影有正长度，而水平方向的投影依然是零长度 Cantor 集。这个例子也提醒我们，简单地把 47.1 中的角积分延到 $s=1$ 不能得到长度结论；Fourier 切片在这里起了新的作用。

## 47.4 习题

<div data-mb-exercise="ch47-ex01">

**1. 线段在垂直方向会折叠。** 令 $\mu$ 为水平单位线段上的均匀概率。对 $0<s<1$ 求 $I_s(\mu_\theta)$，并说明哪一个方向使投影能量变成无穷。

</div>

<div data-mb-exercise="ch47-ex02">

**2. 斜着投影正方形。** 取 $[0,1]^2$ 上的均匀概率，求 $\theta=0,\pi/4$ 时的投影密度和它们的 $L^2$ 范数平方，说明为何方向改变后长度与密度不能混为一谈。

</div>

<div data-mb-exercise="ch47-ex03">

**3. 给小长度方向一个上界。** 在 $I_1(\mu)<\infty$ 时，证明满足 $|\pi_\theta(E)|<\lambda$ 的方向集合的外测度不超过 $\lambda I_1(\mu)/m^2$，其中 $\lambda>0$。

</div>

<div data-mb-exercise="ch47-ex04">

**4. 可数次下界可以同时成立。** 设 $s_j\uparrow s_*\le1$，且同一紧集 $E$ 对每个 $j$ 都支撑一份非零有限 $s_j$-能量正测度，$0<s_j<1$。证明几乎每个方向都满足 $\dim_{\rm H}\pi_\theta(E)\ge s_*$。

</div>

<div data-mb-exercise="ch47-ex05">

**5. 造一个真正的例外方向。** 用上一章的 Cantor 球质量估计证明 $\mu_C\otimes U[0,1]$ 有有限 $1$-能量。指出它的一个投影方向仍只有零长度。

</div>

[本章习题解答](SOLUTIONS.md#第四十七章)
