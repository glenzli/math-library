# 第八十六章 Frolov 混合 Sobolev 求积误差与分离频率 Bessel 估计

第85章建立了 Frolov 代数格的坐标乘积下界及 Poisson 求积公式。要把这些结构转化为混合光滑性的收敛率，需要避免将连续的 Fourier 范数未经论证直接替换为格点采样和。本章证明一个对任意分离频率集的 Bessel 估计，再利用双曲十字分层控制倒权重和，从而获得固定维数下的确定性混合 Sobolev 求积误差。

## 86.1 紧支撑函数的分离频率采样

令 $\Omega=[0,1]^d$，$\Lambda\subset\mathbb R^d$ 是任意可数频率集，假设任意不同频率的最大坐标范数距离至少为1。对 $g\in L^2(\Omega)$ 延拓为零，有

$$
\sum_{\omega\in\Lambda}|\widehat g(\omega)|^2\le C_d\|g\|_2^2.
$$

为证，取实值 $\chi\in C_c^\infty(\mathbb R^d)$ 在 $\Omega$ 上恒为1。对任意有限子集 $\Lambda_0$ 及复系数 $c_\omega$，考虑合成函数 $\chi(x)\sum_{\omega\in\Lambda_0}c_\omega e^{2\pi i\omega\cdot x}$。其 $L^2$ 范数平方为 Gram 型和

$$
\sum_{\omega,\nu\in\Lambda_0}c_\omega\overline{c_\nu}\widehat{\chi^2}(\nu-\omega).
$$

由于 $\widehat{\chi^2}$ 快速衰减，取 $M>d+1$，有绝对值上界 $C_M(1+|\nu-\omega|_\infty)^{-M}$。分离性使给定 $\omega$ 的半径 $j+1$ 最大范数盒内最多 $C_d(j+2)^d$ 个频率：边长1的开小盒（中心为频率）内部不交且都含在略大盒中，用体积比较即可。因此矩阵绝对值的行和、列和统一有界。由 $2|c_\omega c_\nu|\le |c_\omega|^2+|c_\nu|^2$ 得合成范数平方不超过 $C_d\sum|c_\omega|^2$。

对 $g$ 与该合成函数配对，因 $\chi=1$ 在其支撑上，得到

$$
\left|\sum_{\omega\in\Lambda_0}\overline{c_\omega}\widehat g(\omega)\right|
\le C_d^{1/2}\|g\|_2\left(\sum|c_\omega|^2\right)^{1/2}.
$$

对单位系数向量取上确界，再增大有限子集，得到 Bessel 估计。所有常数与 $\Lambda$ 的具体排列及点数无关。这并非说不分离的点 Fourier 样本也自动具有同样估计。

## 86.2 混合导数与双曲权重的采样估计

固定整数光滑指数 $r\ge1$，对 $f\in C_c^\infty((0,1)^d)$ 定义

$$
\|f\|_{H_{\rm mix}^r}^2
=\sum_{S\subseteq\{1,\ldots,d\}}
\left\|\prod_{j\in S}\partial_j^r f\right\|_2^2,\qquad
w_r(\omega)=\prod_{j=1}^d(1+|2\pi\omega_j|^{2r}).
$$

空集对应函数自身。由 Plancherel，$\|f\|_{H_{\rm mix}^r}^2=\int w_r(\omega)|\widehat f(\omega)|^2d\omega$。第85章的 $\Lambda=T\mathbb Z^d$ 对 $N\ge1$ 有统一最大范数分离性；对每个混合导函数 $g_S$ 应用第86.1节，并利用 Fourier 微分公式，得到

$$
\sum_{\omega\in T\mathbb Z^d}w_r(\omega)|\widehat f(\omega)|^2
\le C_d\|f\|_{H_{\rm mix}^r}^2.
$$

这一步必须使用函数与其混合导数的固定支撑；一般 $L^2$ Fourier 函数的任意离散取样并不受连续 $L^2$ 范数控制。

## 86.3 倒权重和的双曲分层

对每个坐标使用不交分层：$s_i=0$ 对应 $|\omega_i|<1$，$s_i\ge1$ 对应 $2^{s_i-1}\le|\omega_i|<2^{s_i}$。令 $s=(s_1,\ldots,s_d)\in\mathbb N_0^d$，$l=|s|_1$。其对应的频率块包含在边长 $2^{s_i+1}$ 的轴平行盒中。在该块内 $w_r(\omega)^{-1}\le C_{r,d}2^{-2rl}$。对于非零格点，坐标乘积至少 $N$，而块内乘积小于 $2^l$，所以只有 $2^l\ge N$ 的层级可能非空（使用弱不等式放宽边界不影响上界）。

由第85.2节格点计数，块内点数至多 $1+2^{d+l}/N\le C_d 2^l/N$。而有 $l$ 这一总层级的多指标数为 $\binom{l+d-1}{d-1}\le C_d(1+l)^{d-1}$。令 $L=\lceil\log_2 N\rceil$，于是

$$
\begin{aligned}
\sum_{0\ne m\in\mathbb Z^d}w_r(Tm)^{-1}
&\le\frac{C_{r,d}}N\sum_{l\ge L}(1+l)^{d-1}2^{-(2r-1)l}\\
&\le C'_{r,d}N^{-2r}(1+\log N)^{d-1}.
\end{aligned}
$$

最后一步利用 $2r-1>0$：令 $l=L+j$，用 $(1+L+j)^{d-1}\le(1+L)^{d-1}(1+j)^{d-1}$，再求收敛的指数加权多项式级数。因 $2^L\ge N$ 且 $1+L$ 与 $1+\log N$ 常数可比，结论成立。

## 86.4 误差定理及零延拓空间

由第85.4节 Poisson 求和及带权 Cauchy–Schwarz，

$$
\begin{aligned}
|Q_N(f)-I(f)|
&\le\left(\sum_{m\ne0}w_r(Tm)^{-1}\right)^{1/2}
\left(\sum_{m\ne0}w_r(Tm)|\widehat f(Tm)|^2\right)^{1/2}\\
&\le C_{r,d}N^{-r}(1+\log N)^{(d-1)/2}\|f\|_{H_{\rm mix}^r}.
\end{aligned}
$$

此即 Frolov 格在固定维数与整数混合光滑度下的误差上界。若节点整体平移 $Bv$，Poisson 项只乘单位模因子，故同一确定性界仍成立，且第85章节点数上界亦可由平移盒给出。参数 $N$ 与节点数预算成比例时，误差具有同样的阶数（常数依赖维数及光滑度）。

定义 $H_{\rm mix,0}^r(\Omega)$ 为 $C_c^\infty((0,1)^d)$ 的零延拓在上述范数下的完备化。由于 $w_r^{-1}$ 在全频域可积（逐坐标一维积分有限），Cauchy–Schwarz 和 Fourier 反演给 $\|f\|_\infty\le C_{r,d}\|f\|_{H_{\rm mix}^r}$，且连续代表在整个实空间上一致受控。因此完备化中的点取值仍连续，支撑仍在 $\Omega$，有限节点求积及积分均连续。通过稠密性，误差定理延伸到整个 $H_{\rm mix,0}^r(\Omega)$。

这个空间有边界零延拓条件；不能不经处理地把结果解释为对任意立方体上非零边界迹的混合 Sobolev 函数都成立。对于更一般的非周期数据，需使用额外的变量变换、边界延拓或适合边界的数值规则。本章也只证明误差上界，不将它无条件声称为所有非周期函数类的最优下界。

## 习题

<div data-mb-exercise="ch86-ex01">

证明第86.1节中最大范数1分离的频率集在半径 $R$ 的盒内点数不超过 $(2R+1)^d$；再证明快速衰减 Gram 矩阵的行和、列和有统一上界。

</div>
<div data-mb-exercise="ch86-ex02">

对 $d=2,r=1$ 写出混合 Sobolev 范数的四项，并用 Fourier 微分公式说明第86.2节的带权采样和为何等于四个导函数的采样平方和。

</div>
<div data-mb-exercise="ch86-ex03">

在 $d=3,r=2$ 时，将双曲层级倒权重和估计写成显式收敛级数，并导出关于 $N$ 的阶数以及求积误差率。

</div>
<div data-mb-exercise="ch86-ex04">

证明平移所有原格节点不改变第86.4节误差上界。若平移参数任意变化，严格节点数预算的数量级是否仍保持？

</div>
<div data-mb-exercise="ch86-ex05">

利用 Fourier 权重证明 $H_{\rm mix,0}^r$ 的连续代表存在且零延拓的支撑保持；说明当 $r=0$ 时这一论证为什么失效，并举出点取值不能由纯 $L^2$ 范数控制的具体例子。

</div>

[本章习题解答](SOLUTIONS.md#第八十六章)
