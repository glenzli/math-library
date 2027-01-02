# 第七十七章　缓增分布的 Fourier 变换：不能逐点积分时，让测试函数先变换

普通 Fourier 积分仅适用于满足相应可积性条件的函数。为将变换推广至分布，需要选取在 Fourier 变换下保持不变的测试函数空间。本章构造 Schwartz 空间及其连续线性对偶，定义缓增分布的 Fourier 变换，并建立导数和坐标乘法的变换公式。

## 77.1 Schwartz 函数与缓增分布

设 $\mathcal S(\mathbb R)$ 为所有光滑函数 $\varphi$，使对每个非负整数 $j,k$，
$$
                 p_{j,k}(\varphi)
                  =\sup_{x\in\mathbb R}(1+|x|)^j|\varphi^{(k)}(x)|<\infty .
 \tag{77.1}
$$
即函数及其各阶导数均具有快速衰减性。用这些半范数定义拓扑，取有限多个半范数的最大值可构成递增序列。这是 Fréchet 空间：Cauchy 列的各阶导数在每个紧区间上一致收敛，由微积分基本定理可知极限间的求导关系；对每个权重，相应的加权 Cauchy 估计在逐点取极限后仍成立，故函数列在该半范数下收敛。

$\mathcal S'(\mathbb R)$ 是它的连续线性对偶，元素称为**缓增分布**。等价地，存在某个整数 $m$、常数 $C$，使 $|T(\varphi)|\le C\max_{j,k\le m}p_{j,k}(\varphi)$。点质量、其各阶导数以及具有多项式增长的局部可积函数所定义的分布均属于该空间。例如 $\int f\varphi$ 可取充分高次的权重，使 $|f(x)\varphi(x)|$ 由可积函数控制。相反，通常分布未必能延拓为 $\mathcal S'$：$\mathcal S$ 要求任意多项式阶的衰减，但一般不要求指数衰减。

## 77.2 Fourier 变换保留测试空间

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
前者来自求导入积分，后者来自分部积分，端点因为快速衰减而消失。对二式组合所得的量用 Fourier 积分的 $L^1$ 上界，再用权重 $(1+|x|)^{-2}$ 可积，便可将变换后的每个半范数控制在原函数的有限个半范数上。经典 Fourier 反演给 $\widehat{\widehat\varphi}(x)=2\pi\varphi(-x)$，所以变换是 $\mathcal S$ 上的连续线性同构。

按 [第七十五章](75_distributions_test_functions_and_jump_derivatives.md) 的**线性配对**约定，对 $T\in\mathcal S'$ 定义
$$
                            \widehat T(\varphi)=T(\widehat\varphi).
 \tag{77.4}
$$
这里右端仍用式（77.2）的核，而非逆 Fourier 变换的核。若 $T$ 由 $f\in L^1$ 给出，由 Fubini 定理可验证式（77.4）就是普通的 $\widehat f$ 所给的分布。故上述定义与普通 Fourier 变换相容。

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

## 77.3 操作的边界

设光滑函数及其各阶导数均具有至多多项式增长，它与 Schwartz 函数的乘积仍在 $\mathcal S$ 中，且相应的乘法算子连续。多项式系数的微分和本章的坐标乘法都是这种操作。反过来，任意光滑但增长太快的函数不一定是合格乘子。此外，通常分布空间中的收敛不同于缓增分布空间中的收敛；后者必须能对没有紧支撑、但有快速衰减的测试函数确定配对值。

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
