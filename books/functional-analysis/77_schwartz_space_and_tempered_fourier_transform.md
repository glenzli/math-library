# 第七十七章　缓增分布的 Fourier 变换：不能逐点积分时，让测试函数先变换

常数、点质量和阶跃都能表示重要信号，却不都能按普通可积函数的公式做 Fourier 变换。紧支撑测试函数虽然足以定义分布，变换以后通常不再紧支撑；需要换到一个既允许长尾、又在变换下保持不变的测试函数空间。本章构造这个空间，并固定分布配对中的符号，使变换、求导和乘上坐标之间的关系可以直接核对。

## 77.1 Schwartz 函数与缓增分布

设 $\mathcal S(\mathbb R)$ 为所有光滑函数 $\varphi$，使对每个非负整数 $j,k$，
$$
                 p_{j,k}(\varphi)
                  =\sup_{x\in\mathbb R}(1+|x|)^j|\varphi^{(k)}(x)|<\infty .
 \tag{77.1}
$$
即函数和每一阶导数都比任何固定负幂衰减得快。用这些半范数定义拓扑，可按有限最大值排成递增序列。这是 Fréchet 空间：Cauchy 列的各阶导数先在紧区间上一致收敛，再用微积分基本定理核对极限的导数；对每个权重，原有的加权 Cauchy 界在逐点极限后依然有效，因此收敛也发生在对应半范数下。

$\mathcal S'(\mathbb R)$ 是它的连续线性对偶，元素称为**缓增分布**。等价地，存在某个整数 $m$、常数 $C$，使 $|T(\varphi)|\le C\max_{j,k\le m}p_{j,k}(\varphi)$。点质量、它的导数和由多项式增长的局部可积函数产生的分布都在其中。例如 $\int f\varphi$ 可用足够高的权重把 $|f(x)\varphi(x)|$ 控制为可积尾部。相反，任意局部定义的分布不一定能延拓到 $\mathcal S'$：$\mathcal S$ 只要求超多项式衰减，不要求能压住所有指数增长。

## 77.2 Fourier 变换保留测试空间

本文取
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
这里右端仍用式（77.2）的核，而不是随意换成逆核。若 $T$ 由 $f\in L^1$ 给出，Fubini 直接验证式（77.4）就是普通的 $\widehat f$ 所给的分布。这也说明这个配对约定与普通积分的符号一致。

**命题 77.1（导数、坐标乘法与点质量）。** 在上述约定下，
$$
 \widehat{DT}=i\xi\,\widehat T,\qquad
 \widehat{xT}=iD_\xi\widehat T,\qquad
 \widehat{\delta_a}(\xi)=e^{-ia\xi},\qquad
 \widehat{1}=2\pi\delta_0 .
 \tag{77.5}
$$

**证明。** 对测试函数 $\varphi$，$(\widehat\varphi)'=\widehat{-i\xi\varphi}$，故
$$
 \widehat{DT}(\varphi)=-T((\widehat\varphi)')
                     =\widehat T(i\xi\varphi).
$$
而 $x\widehat\varphi=-i\widehat{\varphi'}$，所以 $\widehat{xT}(\varphi)=-i\widehat T(\varphi')$，正是第二式。对点质量直接取 $\widehat\varphi(a)=\int e^{-ia\xi}\varphi(\xi)d\xi$。最后由测试函数的反演公式，$\int\widehat\varphi(x)dx=2\pi\varphi(0)$，得到常数的变换。

## 77.3 操作的边界

若一个光滑函数及其所有阶导数各由某个多项式控制，它乘在 Schwartz 函数上仍在 $\mathcal S$ 中，且对应乘法连续。多项式系数的微分和本章的坐标乘法都是这种操作。反过来，任意光滑但增长太快的函数不一定是合格乘子。相似地，从小尺度窗口里得到的分布收敛与缓增分布收敛并不相同；后者必须能对没有紧支撑、但有快速衰减的测试函数给出读数。

## 习题

<div data-mb-exercise="ch77-ex01">

**77.1** 令 $\varphi(x)=e^{-x^2/2}$。说明它在 $\mathcal S$ 中，并用 $\varphi'=-x\varphi$ 和式（77.3）求出 $\widehat\varphi$。最后的常数由 $\widehat\varphi(0)$ 决定。

</div>

<div data-mb-exercise="ch77-ex02">

**77.2** 求 $\widehat{\delta_a^{(k)}}$ 与 $\widehat{e^{iax}}$。用第一个式子检查分布导数的负号是否已经与积分核里的负号抵消。

</div>

<div data-mb-exercise="ch77-ex03">

**77.3** 令 $H=\mathbf1_{(0,\infty)}$。先对 $H_\varepsilon(x)=H(x)e^{-\varepsilon x}$ 算普通变换，再令 $\varepsilon\downarrow0$，证明在 $\mathcal S'$ 中
$$
              \widehat H=\pi\delta_0-i\,\operatorname{pv}(1/\xi),
$$
其中主值以零为中心对称删去小段。提示：将实部识别为 Poisson 核，虚部先减去测试函数在零点的取值。

</div>

<div data-mb-exercise="ch77-ex04">

**77.4** 逐次用乘上坐标的公式求多项式 $x^m$ 的 Fourier 变换。再对 $\xi$ 求一次分布导数，与 $x^{m+1}$ 的公式比较。

</div>

<div data-mb-exercise="ch77-ex05">

**77.5** 在紧支撑测试函数上，$e^{bx}$、$b>0$ 可直接积分成一个分布。证明它不能延拓为缓增分布。提示：固定非负非零紧支撑光滑 $\psi$，用 $\varphi_n(x)=e^{-bn}\psi(x-n)$ 同时检查 Schwartz 半范数和该分布读数。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
