# 第九十四章 抛物面 Fourier 延拓与两个锐 Strichartz 不等式

本章从 Fourier 变换与 Plancherel 定理出发，研究自由 Schrödinger 演化的时空可积性。一般的抛物面限制问题很复杂，但在一维六次矩、二维四次矩，卷积纤维恰好是二维平面内的圆周；其面积与能量导数抵消，从而可以得到精确最佳常数。这里只证明这两个临界指数，不从它们推断其他维数的锐常数。

## 94.1 extension 算子及尺度

取 Fourier 变换约定
$$
\widehat F(\xi)=\int_{\mathbb R^n}e^{-ix\cdot\xi}F(x)\,dx,
\qquad \|\widehat F\|_2^2=(2\pi)^n\|F\|_2^2.
$$
定义抛物面延拓
$$
E_df(x,t)=\int_{\mathbb R^d}e^{i(x\cdot\xi+t|\xi|^2)}f(\xi)\,d\xi .
$$
首先令 $f$ 为 Schwartz 函数。对于 $\lambda>0$，取 $f_\lambda(\xi)=\lambda^{-d/2}f(\xi/\lambda)$，则 $\|f_\lambda\|_2=\|f\|_2$，且
$$
E_df_\lambda(x,t)=\lambda^{d/2}E_df(\lambda x,\lambda^2t).
$$
所以 $\|E_df_\lambda\|_q=\lambda^{d/2-(d+2)/q}\|E_df\|_q$。若在全部时空、无频率截断下有 $\|E_df\|_q\le C\|f\|_2$，取非零的 Schwartz 输入且令 $\lambda$ 趋于零或无穷，得到必要指数 $q=2(d+2)/d$。一、二维分别给出 $q=6$ 和 $q=4$；必要条件并不是充分性证明。

## 94.2 抛物面测度的乘积卷积

记 $\sigma_d$ 为 Lebesgue 测度 $d\xi$ 在映射 $\xi\mapsto(\xi,|\xi|^2)$ 下的推前；这里不使用 Euclidean 曲面面积。设整数 $m\ge2$。对紧支撑测试函数 $A$，
$$
\int A\,d\sigma_d^{*m}=\int_{(\mathbb R^d)^m}A\left(\sum_{j=1}^m\xi_j,\sum_{j=1}^m|\xi_j|^2\right)d\xi_1\cdots d\xi_m .
$$
虽然 $\sigma_d$ 本身为无穷测度，能量坐标的紧支撑把各 $\xi_j$ 限制在有界集，因此该卷积局部有限。类似定义 $f\sigma_d$：将推前积分中的权重换成 $f$。由于 Schwartz $f$ 可积，$f\sigma_d$ 为有限复测度，乘积积分说明 $(E_df)^m$ 是 $(f\sigma_d)^{*m}$ 的非归一化逆 Fourier 变换。

将所有频率视为 $\mathbb R^{dm}$ 中向量，以 $y=m^{-1/2}\sum_j\xi_j\in\mathbb R^d$ 为第一组正交坐标，余下 $z\in\mathbb R^k$，$k=d(m-1)$。则
$$
s=\sum_j\xi_j=\sqrt m\,y,\qquad \tau=\sum_j|\xi_j|^2=|s|^2/m+|z|^2.
$$
正交变换的体积 Jacobian 为 $1$，再换 $y$ 为 $s$ 带来 $m^{-d/2}$。极坐标 $z=r\omega$ 并换 $r^2=\tau-|s|^2/m$，得到
$$
\frac{d\sigma_d^{*m}}{ds\,d\tau}
=\frac{|\mathbb S^{k-1}|}{2m^{d/2}}
(\tau-|s|^2/m)^{(k-2)/2}1_{\{\tau>|s|^2/m\}}.
$$
这是相对于 $ds\,d\tau$ 的密度，边界无原子质量（$z=0$ 为零 Lebesgue 测度）。对于乘积中含有 $f$ 的卷积，仍采用同一正交坐标和半径，保留球面积分中的权重：
$$
F_m(s,\tau)=\frac{r^{k-2}}{2m^{d/2}}\int_{\mathbb S^{k-1}}\prod_{j=1}^m f(\xi_j(s,r\omega))\,d\omega,\quad r=\sqrt{\tau-|s|^2/m}.
$$
这里每个 $\xi_j$ 由前述正交变换的逆唯一给出。这样的写法无需把 Dirac delta 形式操纵当作严格积分。

## 94.3 两种临界纤维的 Cauchy–Schwarz

**定理（锐时空估计）。** 对任意 $f\in L^2$，上述延拓经稠密定义延拓到对应时空空间，且
$$
\|E_1f\|_6^6\le\frac{4\pi^3}{\sqrt3}\|f\|_2^6,\qquad
\|E_2f\|_4^4\le4\pi^4\|f\|_2^4.
$$
两个常数均最佳，实中心 Gaussian 即可取等。

证明：分别选择 $(d,m)=(1,3),(2,2)$，使 $k=2$，球面积分的归一系数恒定，$\sigma_d^{*m}$ 的密度在内部等于 $c_{d,m}=\pi/m^{d/2}$。在每个纤维上 Cauchy–Schwarz 给出
$$
|F_m(s,\tau)|^2\le c_{d,m}\frac{d(|f|^2\sigma_d)^{*m}}{ds\,d\tau}.
$$
后者总积分恰为 $\|f\|_2^{2m}$，从而 $F_m\in L^2$。由 Plancherel（先在分布意义识别 $(E_df)^m$，再用 $F_m\in L^2$）,
$$
\|E_df\|_{2m}^{2m}=(2\pi)^{d+1}\int |F_m|^2\,ds\,d\tau
\le (2\pi)^{d+1}c_{d,m}\|f\|_2^{2m}.
$$
代入分别得到 $(2\pi)^2\pi/\sqrt3$ 和 $(2\pi)^3\pi/2$。由 Schwartz 函数在 $L^2$ 稠密和所得线性算子界，$E_d$ 有唯一有界延拓；不需要预先假定一般 $L^2$ 输入的振荡积分逐点存在。若 $f(\xi)=e^{-a|\xi|^2}$，$a>0$，则纤维上 $\prod_j f(\xi_j)=e^{-a\tau}$ 为常数，故每个纤维的 Cauchy–Schwarz 都取等。证毕。

这同时证明更一般的 $f(\xi)=C e^{-a|\xi|^2+b\cdot\xi}$（$C\ne0$，$a\in\mathbb C$、$\operatorname{Re}a>0$，$b\in\mathbb C^d$）取等，因为乘积为 $C^m e^{-a\tau+b\cdot s}$。反过来从纤维取等条件分类所有可能的极值函数是一项新的刚性问题；本章不作无证明的全分类。

## 94.4 自由传播的归一化与局部观测

采用单位化逆 Fourier 变换，令初始数据 $u_0=\mathcal F_{\rm un}^{-1} f$，即
$$
u(x,t)=(2\pi)^{-d/2}E_df(x,t).
$$
那么 $u(\cdot,0)=u_0$、$\|u_0\|_2=\|f\|_2$，且 $i\partial_tu=\Delta u$（相反时间约定不影响全时空范数）。对 Schwartz 初值可逐项微分验证，$L^2$ 初值的传播由 Fourier 乘子构造。上一节得到
$$
\|u\|_{L^6_{x,t}(\mathbb R^2)}^6\le\frac1{2\sqrt3}\|u_0\|_2^6,\qquad
\|u\|_{L^4_{x,t}(\mathbb R^3)}^4\le\frac14\|u_0\|_2^4.
$$
一维常数来自 $(2\pi)^{-3}4\pi^3/\sqrt3$，二维来自 $(2\pi)^{-4}4\pi^4$。固定 $t$，乘子 $e^{it|\xi|^2}$ 模为 $1$，所以 $\|u(\cdot,t)\|_2=\|u_0\|_2$。这与时空增益并不矛盾：二次能量守恒与高次时空矩是两个不同问题。

以一维为例，$|u|^6$ 的全时空控制通过 Chebyshev 给出
$$
|\{(x,t):|u(x,t)|>\eta\}|\le \frac{\|u_0\|_2^6}{2\sqrt3\,\eta^6}.
$$
同时，若 $B\subset\mathbb R^2$ 是有限测度的观测区域，则由 Hölder 得 $\int_B |u|^2\le |B|^{2/3}\|u\|_6^2$。这些估计只需初值能量，不依赖初值最高频率。无额外假设时，不应把它们理解为所有时刻的逐点极大值界。

## 习题

<div data-mb-exercise="ch94-ex01">

证明尺度恒等式并导出全时空 $L^2\to L^q$ 有界性的必要指数。

</div>
<div data-mb-exercise="ch94-ex02">

使用正交坐标与极坐标严格求出 $\sigma_d^{*m}$ 的密度，特别计算 $(d,m)=(1,3),(2,2)$ 的常数，并解释能量边界无质量。

</div>
<div data-mb-exercise="ch94-ex03">

复现纤维 Cauchy–Schwarz 与 Plancherel 证明，得到两个锐不等式，说明从 Schwartz 延拓到 $L^2$ 的理由。

</div>
<div data-mb-exercise="ch94-ex04">

证明复 Gaussian 输入 $C e^{-a|\xi|^2+b\cdot\xi}$（$\operatorname{Re}a>0$）取等；解释为何这已经证明最佳常数却未证明全体极值分类。

</div>
<div data-mb-exercise="ch94-ex05">

用单位化 Fourier 约定推出两种自由传播的常数，证明二维初值对应的有限测度时空观测区域 $B$ 满足 $\int_B |u|^2\le \tfrac12|B|^{1/2}\|u_0\|_2^2$，并核对其固定时刻能量守恒。

</div>

[本章习题解答](SOLUTIONS.md#第九十四章)
