# 第七十七章　Schwartz 空间、缓增分布及 Fourier 变换

普通 Fourier 积分仅适用于满足相应可积性条件的函数。为将变换推广至分布，需要选取在 Fourier 变换下保持不变的测试函数空间。本章构造 Schwartz 空间及其连续线性对偶，定义缓增分布的 Fourier 变换，并建立导数和坐标乘法的变换公式。

## 77.1 Schwartz 函数与缓增分布

设 $\mathcal S(\mathbb R)$ 为所有光滑函数 $\varphi$，使对每个非负整数 $j,k$，
$$
                 p_{j,k}(\varphi)
                  =\sup_{x\in\mathbb R}(1+|x|)^j|\varphi^{(k)}(x)|<\infty .
 \tag{77.1}
$$
上述条件称为快速衰减性。取递增半范数 $P_m=\max_{0\le j,k\le m}p_{j,k}$ 即得到等价的可数分点半范数族。若 $(\varphi_n)$ 在各半范数下均 Cauchy，则各阶导数在每个紧区间一致收敛，由微积分基本定理知它们是某个光滑函数 $\varphi$ 的各阶导数。固定 $j,k$ 与 $\eta>0$，当 $n,\ell$ 充分大时有 $(1+|x|)^j|\varphi_n^{(k)}(x)-\varphi_\ell^{(k)}(x)|\le\eta$ 对所有 $x$ 成立。令 $\ell\to\infty$ 后对 $x$ 取上确界，得 $p_{j,k}(\varphi_n-\varphi)\le\eta$，且由三角不等式知 $p_{j,k}(\varphi)<\infty$。故 $\varphi\in\mathcal S$，原序列在此拓扑下收敛，从而 $\mathcal S$ 是 Fréchet 空间。

$\mathcal S'(\mathbb R)$ 为 $\mathcal S(\mathbb R)$ 的连续线性对偶，其元素称为 **缓增分布**。连续性等价于存在整数 $m\ge0$ 与 $C<\infty$，使 $|T(\varphi)|\le C P_m(\varphi)$。点质量及其各阶导数显然满足该条件；对于局部可积且在无穷远处至多多项式增长的 $f$，将配对积分分为紧区间和尾部，并在尾部使用足够高次的权重，可得相应半范数界。任一缓增分布限制到 $\mathcal D$ 即为通常分布，因为在固定紧支撑上 Schwartz 半范数由相应导数上确界控制。反之通常分布未必能延拓到 $\mathcal S'$，例如习题 77.5 中的指数增长函数。若延拓存在则唯一：取 $\chi\in C_c^\infty$ 在 $[-1,1]$ 上为一，令 $\chi_R(x)=\chi(x/R)$；由 Leibniz 公式及 $\varphi$ 的快速衰减性知 $\chi_R\varphi\to\varphi$ 于全部 Schwartz 半范数（误差仅在 $|x|\ge R$，截断导数为 $O(R^{-r})$）。故 $\mathcal D$ 在 $\mathcal S$ 中稠密。

## 77.2 Fourier 变换下的 Schwartz 空间及其对偶

本章采用下列 Fourier 变换约定：
$$
                 \widehat\varphi(\xi)=\int_{\mathbb R}
                                      e^{-ix\xi}\varphi(x)\,dx .
 \tag{77.2}
$$
在 Schwartz 空间中，
$$
 \partial_\xi^k\widehat\varphi=(-i)^k\widehat{x^k\varphi},
 \qquad (i\xi)^j\widehat\varphi=\widehat{\varphi^{(j)}}.
 \tag{77.3}
$$
前者来自求导入积分，后者来自分部积分，端点因为快速衰减而消失。对二式组合所得的量用 Fourier 积分的 $L^1$ 上界，再用权重 $(1+|x|)^{-2}$ 可积，便可将变换后的每个半范数控制在原函数的有限个半范数上。此时 $\varphi,\widehat\varphi$ 都属于 Schwartz 空间，特别都可积；经典 Fourier 反演定理（可积且其变换可积的连续函数满足 $\varphi(x)=(2\pi)^{-1}\int e^{ix\xi}\widehat\varphi(\xi)\,d\xi$）给 $\widehat{\widehat\varphi}(x)=2\pi\varphi(-x)$，所以变换是 $\mathcal S$ 上的连续线性同构。

按 [第七十五章](75_distributions_test_functions_and_jump_derivatives.md) 的**线性配对**约定，对 $T\in\mathcal S'$ 定义
$$
                            \widehat T(\varphi)=T(\widehat\varphi).
 \tag{77.4}
$$
右端采用式（77.2）的 Fourier 核，而非逆变换核。由于测试函数上的 Fourier 变换为连续线性同构，式（77.4）确实定义缓增分布，且在缓增分布空间上亦为双射；对任意 $\varphi\in\mathcal S$，有 $\widehat{\widehat T}(\varphi)=T(2\pi\varphi(-\cdot))$。若 $T=T_f$，$f\in L^1$，则 Fubini 定理适用（绝对二重积分不超过 $\|f\|_1\|\varphi\|_1$），得到 $\widehat T(\varphi)=\int\widehat f(\xi)\varphi(\xi)\,d\xi$。因此上述定义与普通 Fourier 变换相容。以下的分布收敛均指在相应测试函数空间上逐个配对收敛；由定义可知 Fourier 变换保持这种缓增分布收敛。

**命题 77.1（导数、坐标乘法与点质量）。** 在上述约定下，
$$
 \widehat{DT}=i\xi\,\widehat T,\qquad
 \widehat{xT}=iD_\xi\widehat T,\qquad
 \widehat{\delta_a}(\xi)=e^{-ia\xi},\qquad
 \widehat{1}=2\pi\delta_0 .
 \tag{77.5}
$$

**证明。** 对测试函数 $\varphi$，$(\widehat\varphi)'=\widehat{-i\xi\varphi}$，因此
$$
 \widehat{DT}(\varphi)=-T((\widehat\varphi)')
                     =\widehat T(i\xi\varphi).
$$
而 $x\widehat\varphi=-i\widehat{\varphi'}$，所以 $\widehat{xT}(\varphi)=-i\widehat T(\varphi')$，即得第二式。对点质量，计算 $\widehat\varphi(a)=\int e^{-ia\xi}\varphi(\xi)d\xi$。再由测试函数的反演公式，$\int\widehat\varphi(x)dx=2\pi\varphi(0)$，得到常数的变换。

## 77.3 Schwartz 乘子与分布收敛

若 $g\in C^\infty(\mathbb R)$，且对任意 $r\ge0$ 存在常数 $C_r,N_r$ 使 $|g^{(r)}(x)|\le C_r(1+|x|)^{N_r}$，由 Leibniz 公式可得 $p_{j,k}(g\varphi)\le\sum_{r=0}^k\binom kr C_rp_{j+N_r,k-r}(\varphi)$（可取 $N_r$ 为非负整数），故乘法是 $\mathcal S$ 上的连续操作，进而可按线性配对定义缓增分布乘以 $g$。求导亦为连续操作，故含多项式系数的微分算子保持 $\mathcal S$。任意光滑函数未必为此类乘子，例如 $e^{x^2}e^{-x^2}=1\notin\mathcal S$。缓增分布收敛蕴涵通常分布收敛而逆向不成立：例如 $T_n=e^{n^2}\delta_n$ 在每个固定紧支撑测试函数上最终为零，但对 Schwartz 函数 $\varphi(x)=e^{-x^2}$ 恒有 $T_n(\varphi)=1$。

## 习题

<div data-mb-exercise="ch77-ex01">

**77.1** 令 $\varphi(x)=e^{-x^2/2}$。说明它在 $\mathcal S$ 中，并用 $\varphi'=-x\varphi$ 和式（77.3）求出 $\widehat\varphi$。最后的常数由 $\widehat\varphi(0)$ 决定。

</div>

<div data-mb-exercise="ch77-ex02">

**77.2** 求 $\widehat{\delta_a^{(k)}}$ 与 $\widehat{e^{iax}}$。用第一个式子说明分布导数产生的符号与 Fourier 积分核求导产生的符号的关系。

</div>

<div data-mb-exercise="ch77-ex03">

**77.3** 令 $H=\mathbf1_{(0,\infty)}$。先对 $H_\varepsilon(x)=H(x)e^{-\varepsilon x}$ 算普通变换，再令 $\varepsilon\downarrow0$，证明在 $\mathcal S'$ 中
$$
              \widehat H=\pi\delta_0-i\,\operatorname{pv}(1/\xi),
$$
其中主值通过在零点两侧对称截断定义。提示：将实部写为 Poisson 核，对虚部，在零点邻域内先减去测试函数在零点的取值。

</div>

<div data-mb-exercise="ch77-ex04">

**77.4** 反复应用坐标乘法公式求多项式 $x^m$ 的 Fourier 变换。再对 $\xi$ 求一次分布导数，与 $x^{m+1}$ 的 Fourier 变换公式比较。

</div>

<div data-mb-exercise="ch77-ex05">

**77.5** 在紧支撑测试函数上，$e^{bx}$、$b>0$ 可通过积分定义分布。证明它不能延拓为缓增分布。提示：固定非负非零紧支撑光滑 $\psi$，用 $\varphi_n(x)=e^{-bn}\psi(x-n)$ 分别估计 Schwartz 半范数和该分布的取值。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
