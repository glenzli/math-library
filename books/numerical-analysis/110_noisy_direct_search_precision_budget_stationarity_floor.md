# 第一百一十章 有界噪声下的方向轮询、精度预算与驻点分辨率

上一章的完整方向轮询不需要求导，但假定每一个函数值都准确。如果试探来自带数值误差的模拟器，直接用两次返回值之差接受一步，可能把纯噪声误认为实际下降。本章以确定性绝对误差描述这一问题，并建立可验证的真实下降、驻点分辨率及一个任何函数值算法都无法突破的同阶下界。

## 110.1 认证下降与失败点的两项误差

沿用第109章的 $f,L,D,m,\kappa,\sigma$。设在一次完整轮询中，所有返回值由一个误差水平 $\eta\ge0$ 保证
$$
|\widetilde f(z)-f(z)|\le\eta .
$$
各次评价误差可以不同、依赖于查询历史，无需独立或零均值。对基点 $x$ 只取一次返回值，比较各试探点 $x+\Delta d$，测得下降 $\widetilde A_d=\widetilde f(x)-\widetilde f(x+\Delta d)$ 与真实下降 $A_d=f(x)-f(x+\Delta d)$ 满足 $|\widetilde A_d-A_d|\le2\eta$。选测得下降最大的 $d$；这等于选测得试探值最小的方向。

为了认证实际下降，要求
$$
\widetilde A_d\ge\sigma\Delta^2+2\eta.
$$
此时真实下降 $A_d\ge\widetilde A_d-2\eta\ge\sigma\Delta^2$。故仍有第109章累积实际下降的账本，不必假设对应数据看起来单调。

反之若完整轮询失败，所有 $d$ 的测得下降 $<\sigma\Delta^2+2\eta$，因此真实下降 $<\sigma\Delta^2+4\eta$。由覆盖方向及下降引理，
$$
\kappa\|\nabla f(x)\|\Delta-\frac L2\Delta^2\le
\max_d A_d<\sigma\Delta^2+4\eta.
$$
得到可靠失败证书
$$
\boxed{\|\nabla f(x)\|\le\frac1\kappa
\left(B\Delta+\frac{4\eta}{\Delta}\right),\qquad B=\sigma+L/2.}
$$
它包含两个相反趋势的量：步长过大使局部线性近似偏差大；步长过小使函数值噪声除以步长后放大。这里两次误差预算分别用于认证下降和从测量失败推回真实失败，故不能把 $4\eta$ 随意改成 $2\eta$。

## 110.2 固定绝对噪声的最优尺度

当 $\eta>0$ 固定，函数 $B\Delta+4\eta/\Delta$ 在正轴取得最小值。由算术几何均值或微分，
$$
\Delta_* = 2\sqrt{\eta/B},\qquad
\min_{\Delta>0}\frac{B\Delta+4\eta/\Delta}{\kappa}
=\frac{4\sqrt{B\eta}}{\kappa}.
$$
因此可以固定 $\Delta=\Delta_*$，按第1节在每一点完整轮询，成功便接受、失败便终止。每成功步保证真实下降至少 $\sigma\Delta_*^2$，目标值有下界，故成功次数至多
$$
N_s\le\frac{f(x_0)-f_*}{\sigma\Delta_*^2}
=\frac{B(f(x_0)-f_*)}{4\sigma\eta}.
$$
之后必出现失败，输出上述噪声容差驻点。若每次都重新评价基点，每次轮询最多 $m+1$ 次函数评价，故预算为 $(m+1)(N_s+1)$。即使重复评价基点得到不同数，也没有破坏证明，因为质量认证使用同一次比较中的统一误差上界。

更一般地，若希望失败证书不超过指定 $\varepsilon$，需要
$$
 B\Delta^2-\kappa\varepsilon\Delta+4\eta\le0.
$$
判别式非负条件为 $\kappa^2\varepsilon^2\ge16B\eta$，此时步长可以选在
$$
\left[
\frac{\kappa\varepsilon-\sqrt{\kappa^2\varepsilon^2-16B\eta}}{2B},
\frac{\kappa\varepsilon+\sqrt{\kappa^2\varepsilon^2-16B\eta}}{2B}
\right].
$$
两端均正。若判别式为负，当前认证机制在固定噪声下无法给所需容差，但这不是说目标函数没有更精确的驻点，而是现有数据与算法的保证不充分。

## 110.3 可调精度恢复无噪声复杂度

如果函数求值可按请求减少误差，例如调整数值仿真的离散容差，则可以令第 $k$ 次完整轮询的误差上界 $\eta_k\le\gamma\Delta_k^2$，其中 $\gamma\ge0$；基点和所有试探点都要满足同一预算。按第1节认证并在失败处将步长乘 $\theta$，成功保持尺度。失败证书变成
$$
\|\nabla f(x_k)\|\le\frac{B+4\gamma}{\kappa}\Delta_k .
$$
所以取 $\delta_\varepsilon=\kappa\varepsilon/(B+4\gamma)$ 作为停止尺度，仍可逐字使用第109章的计数论证：令 $\underline\Delta=\min(\Delta_0,\theta\delta_\varepsilon)$，成功次数 $\le F_0/(\sigma\underline\Delta^2)$，失败次数（含终止）$\le1+\max(0,\lceil\log(\Delta_0/\delta_\varepsilon)/\log(1/\theta)\rceil)$。在固定 $\gamma$、其他常数不变及 $\varepsilon\downarrow0$ 时，轮询次数为 $O(\varepsilon^{-2})$，函数评价次数乘 $m+1$。

这里评价次数不是仿真工作量。若 $\gamma>0$ 且程序每次按精确请求 $\eta_k=\gamma\Delta_k^2$，一项评价的成本认证为至多 $C\eta_k^{-p}$（$p>0$），则 $\eta_k\ge\gamma\underline\Delta^2$，总工作可进一步上界为
$$
C(m+1)\gamma^{-p}\underline\Delta^{-2p}(N_s+N_f)
=O(\varepsilon^{-2-2p}).
$$
如果实际要求比 $\gamma\Delta_k^2$ 更小的精度，成本上界可能更大；上述估计针对按该预算请求并能提供对应误差保证的求值程序。也不能把它读为在这个模型下任意算法的成本下界。

此外可调误差仍允许全序列梯度收敛。记 $\widehat d$ 为测得下降最大的方向、$d_*$ 为真实下降最佳方向，则
$$
A_{\widehat d}\ge\widetilde A_{\widehat d}-2\eta_k
\ge\widetilde A_{d_*}-2\eta_k\ge A_{d_*}-4\eta_k .
$$
故任何成功步还有真实下降界
$$
f(x_k)-f(x_{k+1})\ge\kappa\|\nabla f(x_k)\|\Delta_k
-(L/2+4\gamma)\Delta_k^2.
$$
如果无限运行，充分下降使固定尺度下只能有限成功，因而失败无限、$\Delta_k\to0$，失败点梯度趋零。再以新的二次误差系数代替第109章证明中的 $L/2$：若某任意晚的梯度至少 $\varepsilon$，从它到首个梯度小于 $\varepsilon/2$ 的点，在足够小的尺度上所有成功步实际下降至少 $\kappa\varepsilon\Delta_i/4$，而 Lipschitz 梯度保证这段成功步长度和超过 $\varepsilon/(2L)$。故目标值下降超过 $\kappa\varepsilon^2/(8L)$，与晚期函数值单调收敛矛盾。因此全序列梯度趋零，不依赖噪声的独立性。

## 110.4 为什么平方根分辨率不是证明的偶然

设 $L,\eta>0$，考虑一维两个有下界的光滑函数
$$
f_1(x)=\eta\sin(\omega x),\qquad f_2(x)=\eta\cos(\omega x),\qquad
\omega=\sqrt{L/\eta}.
$$
它们二阶导数的绝对值均不超过 $\eta\omega^2=L$，所以梯度均 $L$-Lipschitz。对两者，完全相同的函数值返回规则 $\widetilde f(x)=0$ 都是合法的绝对误差 $\eta$ Oracle，因为函数振幅至多 $\eta$。

任何只查询这种函数值的确定性算法，如果在该共同返回记录上给出一个点 $x$，对两种真实函数都给出同一点；但
$$
|f_1'(x)|=\sqrt{L\eta}|\cos(\omega x)|,\quad
|f_2'(x)|=\sqrt{L\eta}|\sin(\omega x)|,
$$
所以两梯度至少有一个满足 $|f_i'(x)|\ge\sqrt{L\eta/2}$。这意味着无法对所有此类函数和误差 Oracle 保证严格小于 $\sqrt{L\eta/2}$ 的梯度范数容差，无论有限查询数有多少。扩展到高维，只让函数依赖第一坐标，即保留同一不可区分性。

对于随机化算法在共同返回记录上输出的随机点 $X$，其分布对两种潜在函数相同。恒等式 $|f_1'(X)|^2+|f_2'(X)|^2=L\eta$ 逐点成立，所以至少一个固定函数满足 $\mathbb E|f_i'(X)|^2\ge L\eta/2$，从而均方意义的最坏梯度分辨率也有同样的平方根下界。这里并非声称每次随机输出都对同一个固定函数失败，而是对最坏函数的均方保证给下界。

比较第2节，固定 $L$、方向集及 $\sigma$ 的认证算法达到 $O(\sqrt\eta)$，与上述信息下界在噪声幂次上相合。它给出为何若要进一步提高可靠精度，应先减少实际函数值误差，而不是单纯将差分或轮询尺度继续趋零。

## 习题

<div data-mb-exercise="ch110-ex01">

证明噪声认证规则的实际充分下降及失败梯度界，逐项解释 $2\eta$ 与 $4\eta$ 的来源。

</div>
<div data-mb-exercise="ch110-ex02">

求固定噪声的最佳认证尺度、最小驻点容差与相应固定尺度轮询的评价次数；解出目标容差下的可行尺度区间。

</div>
<div data-mb-exercise="ch110-ex03">

对于精度预算 $\eta_k=\gamma\Delta_k^2$（$\gamma>0$），证明可调精度的评价复杂度与在每项成本 $C\eta_k^{-p}$ 下的工作量界。

</div>
<div data-mb-exercise="ch110-ex04">

证明最佳测量方向的真实下降下界，并利用失败子序列和跨梯度阈值的下降证明无限运行时全序列梯度趋零。

</div>
<div data-mb-exercise="ch110-ex05">

用两种正弦相位目标函数构造不可区分的有界误差 Oracle，证明确定性及随机均方驻点分辨率的平方根下界，明确各自量词。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十章)
