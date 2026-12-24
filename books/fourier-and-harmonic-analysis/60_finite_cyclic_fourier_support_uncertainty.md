# 第六十章　有限循环群 Fourier 变换的支撑不确定性

连续 Fourier 分析中的不确定性往往用方差、积分能量或区域内的集中程度描述。在有限循环群上，位置和频率都是有限集合，因此可以先提出一个更直接的问题：一个非零函数仅在很少几个位置取非零值时，它的 Fourier 变换至少需要多少个非零频率？两个支撑基数的乘积有一个简单而锐利的下界，而且取到等号时的函数可以由群的子群及其消去群完全分类。这一离散模型使我们可以把代数结构与 Fourier 不确定性联系起来。

## 60.1 归一化离散变换

令 $G=\mathbb Z/N\mathbb Z$，$N\ge2$，按代表元 $0,1,\ldots,N-1$ 编号。以计数测度定义 $\ell^p$ 范数 $\|f\|_p=(\sum_x|f(x)|^p)^{1/p}$（$p<\infty$）及 $\|f\|_\infty=\max_x|f(x)|$。使用酉归一化

$$
\widehat f(\xi)=\frac1{\sqrt N}\sum_{x\in G}f(x)e^{-2\pi i\xi x/N}.
$$

因为几何级数

$$
\frac1N\sum_{\xi\in G}e^{2\pi i\xi(x-y)/N}
=\begin{cases}1,&x=y\text{ 于 }G,\\0,&x\ne y\text{ 于 }G,\end{cases}
$$

直接代入得到逆变换

$$
f(x)=\frac1{\sqrt N}\sum_{\xi\in G}\widehat f(\xi)e^{2\pi i\xi x/N}
$$

和 Parseval 恒等式 $\sum_\xi|\widehat f(\xi)|^2=\sum_x|f(x)|^2$。这里计数测度和 $1/\sqrt N$ 的选择匹配；若更改范数的归一化，端点估计中的常数也要相应变化。

## 60.2 支撑大小的乘积下界

设 $f\ne0$，定义 $A=\{x:f(x)\ne0\}$、$B=\{\xi:\widehat f(\xi)\ne0\}$。由三角不等式和 Cauchy–Schwarz，

$$
|\widehat f(\xi)|\le\frac1{\sqrt N}\sum_{x\in A}|f(x)|
\le\sqrt{\frac{|A|}{N}}\|f\|_2.
$$

于是结合 Parseval，

$$
\|f\|_2^2=\sum_{\xi\in B}|\widehat f(\xi)|^2
\le\frac{|A||B|}{N}\|f\|_2^2.
$$

因为函数非零，可以除以 $\|f\|_2^2$，得到支撑不确定性不等式

$$
|A||B|\ge N.
$$

下界确实可达：单点指标函数 $f=\mathbf{1}_{\{x_0\}}$ 的支撑大小为一，而变换每个频率都非零；常数非零函数的情况恰相反。下面进一步求出所有达到下界的函数，而不只是这两个端点例子。

## 60.3 子群、消去群与等号分类

对任意子群 $H\subset G$，定义消去群

$$
H^\perp=\{\xi\in G: e^{2\pi i\xi h/N}=1\text{ 对所有 } h\in H\}.
$$

有限循环群的子群可写成 $H=\{0,d,2d,\ldots,(N/d-1)d\}$，其中 $d\mid N$，$|H|=N/d$；其消去群是 $N/d$ 的倍数所组成的子群，大小为 $d$，故 $|H||H^\perp|=N$。

假设 $|A||B|=N$，则前节求和不等式必须在每一个 $\xi\in B$ 都取到上界。对固定 $\xi$，三角及 Cauchy–Schwarz 的等号要求所有 $|f(x)|$（$x\in A$）相同，并且 $f(x)e^{-2\pi i\xi x/N}$ 具有同一相位。故存在非零复数 $c_\xi$，使

$$
f(x)=c_\xi e^{2\pi i\xi x/N}\qquad(x\in A).
$$

固定 $x_0\in A$、$\xi_0\in B$，比较任意 $\xi\in B$ 与 $\xi_0$ 的等式，得到

$$
e^{2\pi i(\xi-\xi_0)(x-x_0)/N}=1\qquad(x\in A).
$$

令 $H$ 为由所有 $x-x_0$（$x\in A$）生成的子群；每个 $\xi-\xi_0$ 消去这些生成元，因而消去整个 $H$。于是 $A\subset x_0+H$、$B\subset\xi_0+H^\perp$。由于

$$
N=|A||B|\le |H||H^\perp|=N,
$$

两处基数包含必须分别饱和，即 $A=x_0+H$、$B=\xi_0+H^\perp$。并且 $f(x)=c_{\xi_0}e^{2\pi i\xi_0x/N}\mathbf{1}_{x_0+H}(x)$。

反向，对任意这样的函数，代入有限变换得

$$
\widehat f(\xi)=\frac{c_{\xi_0}}{\sqrt N}
e^{-2\pi i(\xi-\xi_0)x_0/N}\sum_{h\in H}e^{-2\pi i(\xi-\xi_0)h/N}.
$$

内部的字符和在 $\xi-\xi_0\in H^\perp$ 时等于 $|H|$，否则为零：在后一情形，选一个字符值不为一的 $h_0\in H$，用 $h\mapsto h+h_0$ 平移求和就使同一个和乘以一个不为一的因子，迫使它为零。因此 $B=\xi_0+H^\perp$，支撑乘积恰为 $N$。

这证明了等号完全分类：非零常数倍的字符在一个子群陪集上的截取，恰为全部取等函数。若 $N$ 为素数，子群只能是零子群或整个群，所以等号例子没有中间支撑大小（这里尚未主张任意非等号的支撑满足比乘积界更强的结论）。

## 60.4 范数近似取等时的质量检查

前面的不确定性证明也给出一个无需分类近似取等函数的估计。若 $\|f\|_2=1$ 且其位置支撑包含于 $A$，对任意频率集合 $B_0\subset G$，

$$
\sum_{\xi\in B_0}|\widehat f(\xi)|^2\le\frac{|A||B_0|}{N}.
$$

若 Fourier 能量的至少 $1-\varepsilon$ 部分位于 $B_0$，则必有 $|A||B_0|\ge(1-\varepsilon)N$。注意该结论只要求位置处完全支撑限制和频率处近似能量限制；若两个位置与频率集合都只含部分能量，需要额外论证（可参阅第38章两个正交投影的思想），不能直接将两处真实支撑代为任意能量区域。

## 60.5 习题

<div data-mb-exercise="ch60-ex01">

由有限几何级数证明离散 Fourier 变换的逆公式和 Parseval 恒等式，并核对酉归一化常数。

</div>

<div data-mb-exercise="ch60-ex02">

独立证明支撑不等式 $|A||B|\ge N$，给出单点指标函数和非零常数函数的显式变换与取等结果。

</div>

<div data-mb-exercise="ch60-ex03">

在 $G=\mathbb Z/12\mathbb Z$ 中取 $H=\{0,3,6,9\}$、$x_0=1$、$\xi_0=2$。求消去群和对应的等号例子的两种支撑，并明确 Fourier 变换的非零幅度。

</div>

<div data-mb-exercise="ch60-ex04">

从 $|A||B|=N$ 出发证明两个支撑必为相应子群陪集；若 $N$ 为素数，列出所有可能的等号支撑大小。

</div>

<div data-mb-exercise="ch60-ex05">

若 $N=100$、$\|f\|_2=1$ 且 $f$ 的非零位置至多十个，解释十二个频率是否足以包含全部能量；若只有五个频率，却声称它们含有至少百分之九十的能量，这是否可能？

</div>

[本章习题解答](SOLUTIONS.md#第六十章)
