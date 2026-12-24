# 第四十六章　Riesz 能量：把小球质量和 Fourier 频谱连起来

[Cantor 测度](45_cantor_fourier_nondecay_and_rajchman_measures.md) 说明，频率系数可以沿一串例外频率不衰减。若不追问每个频率的读数，而把频谱按照合适的幂权做平方积分，就能测出另一件事：原空间里的质量有多容易挤到同一处。本章用 Gaussian 把奇异的幂律核拆成非负平均，再比较球质量、能量和覆盖下界。这样即使没有一份普通密度，也能通过能量判断支撑集不会太薄。

## 46.1 从幂律核换到 Fourier 端

设 $\mu$ 为 $\mathbb R^d$ 上有限正 Borel 测度，$0<s<d$，使用 $\widehat\mu(\xi)=\int e^{-ix\cdot\xi}\,d\mu(x)$。定义

$$
I_s(\mu)=\iint |x-y|^{-s}\,d\mu(x)d\mu(y),
$$

在对角线把核取为 $+\infty$。Euler 积分给出（含对角线的扩展值）

$$
|v|^{-s}=\frac1{\Gamma(s/2)}
               \int_0^\infty t^{s/2-1}e^{-t|v|^2}\,dt .
$$

由 [Fourier 反演](07_fourier_inversion_and_plancherel.md) 的 Gaussian 公式，

$$
\iint e^{-t|x-y|^2}\,d\mu(x)d\mu(y)
=(4\pi t)^{-d/2}\int_{\mathbb R^d}
                  e^{-|\xi|^2/(4t)}|\widehat\mu(\xi)|^2\,d\xi .
$$

对每个固定 $t>0$，先用可积的 Gaussian 和有限测度合法换序，然后识别成 Fourier 系数的乘积。再乘正权 $t^{s/2-1}$，这时可用 Tonelli 调换非负积分而不假设能量有限。对 $\xi\ne0$，以 $u=|\xi|^2/(4t)$ 换元，得到

$$
I_s(\mu)=c_{d,s}\int_{\mathbb R^d}|\widehat\mu(\xi)|^2
                         |\xi|^{s-d}\,d\xi,\qquad
c_{d,s}=2^{-s}\pi^{-d/2}\frac{\Gamma((d-s)/2)}{\Gamma(s/2)} .
$$

必须有 $s<d$ 才能完成这里的 $\Gamma((d-s)/2)$ 积分。$\xi=0$ 是 Lebesgue 零测点，不需要另给该点定义以改变公式。能量无穷时，这个公式仍是扩展值的等式。

## 46.2 球质量可以判定能量阈值

另一种拆分直接写作 $|v|^{-s}=s\int_0^\infty\mathbf1_{\{|v|<r\}}r^{-1-s}\,dr$，所以

$$
I_s(\mu)=s\int_0^\infty r^{-1-s}
                 \int_{\mathbb R^d}\mu(B(x,r))\,d\mu(x)\,dr .
$$

$r\ge1$ 的部分由有限总质量控制。若 $0<r\le1$ 时 $\mu(B(x,r))\le C r^\alpha$ 对 $\mu$ 几乎每点都成立且常数一致，则 $\alpha>s$ 保证能量有限。反过来，若对 $\mu$ 几乎每点及所有充分小的 $r$ 有统一下界 $\mu(B(x,r))\ge c r^\alpha$，则 $s\ge\alpha$ 时小半径积分发散。

例如三分 Cantor 测度在第 $k$ 层的每个闭区间上质量为 $2^{-k}$，直径 $3^{-k}$。令 $\alpha=\log2/\log3$。半径 $r$ 与某个层级的直径相差不超过因子三时，一个球最多撞到常数个该层区间，给出 $C r^\alpha$ 的上界。若中心在 Cantor 集中，再选第一层直径严格小于 $r$ 的区间，它整个包含在球内，给出 $c r^\alpha$ 的下界。于是这份测度在 $0<s<\alpha$ 时能量有限、在 $\alpha\le s<1$ 时无限。此前的点态 Fourier 不衰减并未阻止加权平方积分在第一种情形下有限。

## 46.3 有限能量强迫覆盖有代价

设 $\mu$ 非零、有限，集中在某个 Borel 集 $E$ 上，且 $I_s(\mu)<\infty$。势函数 $U(x)=\int|x-y|^{-s}\,d\mu(y)$ 在 $\mu$ 几乎处处有限。选 $M$ 使 $E_M=E\cap\{U\le M\}$ 有正质量。在 $x\in E_M$，对 $r>0$，

$$
\mu(B(x,r))\le M r^s .
$$

若任意球 $B(z,r)$ 与 $E_M$ 相交，取其中一点 $x\in E_M$，则这个球包含的 $E_M$ 质量不超过 $\mu(B(x,2r))\le M(2r)^s$。所以任何用球覆盖 $E$（甚至只覆盖 $E_M$）的方案，都满足

$$
\sum_j r_j^s\ge \frac{\mu(E_M)}{2^sM}>0.
$$

令允许半径趋于零，得 $E$ 的 $s$ 维 Hausdorff 测度严格为正（按用直径或半径定义仅差一个常数），因而 $\dim_{\rm H} E\ge s$。这里证明的是有限能量给维数下界；并没有假设任意正维集已经备有一份指定的有限能量测度。

## 46.4 习题

<div data-mb-exercise="ch46-ex01">

**1. 均匀区间的能量。** 令 $\mu$ 为 $[0,1]$ 上的均匀概率，直接求 $I_s(\mu)$（$0<s<1$）。同时说明为何 $s=1$ 发散。

</div>

<div data-mb-exercise="ch46-ex02">

**2. 把支撑放大。** 令 $\mu_a$ 为 $\mu$ 经 $x\mapsto ax$ 的推前，$a>0$。分别由空间公式与 Fourier 公式证明 $I_s(\mu_a)=a^{-s}I_s(\mu)$。

</div>

<div data-mb-exercise="ch46-ex03">

**3. 核对 Gaussian 常数。** 对 $d$ 维中心 Gaussian 概率 $\mu$，各坐标独立且方差为 $\sigma^2>0$，用 Fourier 公式求 $I_s(\mu)$。写出各因子怎样与维数球面面积合并。

</div>

<div data-mb-exercise="ch46-ex04">

**4. 原子不能藏在有限能量里。** 证明若 $I_s(\mu)<\infty$，则 $\mu$ 无原子。并用小球积分说明，若 $\mu$ 在某个点有正质量，即使远处的密度再平滑也不能改变结论。

</div>

<div data-mb-exercise="ch46-ex05">

**5. 一个定量的覆盖下界。** 若 $\mu(E)=m=\mu(\mathbb R^d)>0$ 且 $I_s(\mu)<\infty$，在 46.3 选 $M=2I_s(\mu)/m$。推导出一个只依赖 $m,s,I_s(\mu)$ 的球覆盖下界。

</div>

[本章习题解答](SOLUTIONS.md#第四十六章)
