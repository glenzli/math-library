# 第九十二章　正稳定倾斜分布的局部极限定理与密度鞍点渐近

第91章利用指数倾斜得到小值概率的对数首项。要进一步确定密度和分布函数的乘法渐近式，须加强倾斜分布的集中结论。本章固定稳定指数 $\alpha\in(0,1)$，利用复 Laplace 变换和全频 Fourier 积分估计，证明倾斜标准化密度的一致高斯局部极限，继而得到精确密度首项。

## 92.1　倾斜特征函数及标准化尺度

设 $X$ 为第89章的正稳定随机变量，满足 $\mathbb Ee^{-tX}=e^{-t^\alpha}$。第91章的倾斜概率在 $t>0$ 为

$$
d\mathbb P_t=e^{-tX+t^\alpha}\,d\mathbb P,\qquad
m_t=\alpha t^{\alpha-1},\quad
\sigma_t^2=\alpha(1-\alpha)t^{\alpha-2}.
$$

在右半平面取主值幂 $z^\alpha$。Laplace 积分在该半平面全纯（对任意紧子集，取小于其实部正下界的 $\epsilon>0$，各阶导数由有界函数 $X^ke^{-\epsilon X}$ 控制，故可在积分号下求导），由恒等定理有 $\mathbb Ee^{-zX}=e^{-z^\alpha}$。标准化变量 $Y_t=(X-m_t)/\sigma_t$ 在倾斜概率下的特征函数是

$$
\chi_t(u)=\exp\left[t^\alpha-(t-iu/\sigma_t)^\alpha-iu m_t/\sigma_t\right].
$$

记 $v=u/(t\sigma_t)$，则 $t\sigma_t=\sqrt{\alpha(1-\alpha)}\,t^{\alpha/2}\to\infty$。对固定 $u\in\mathbb R$，充分大的 $t$ 使 $|v|\le1/2$，此时 Taylor 展开具有统一余项

$$
(1-iv)^\alpha=1-i\alpha v+
\frac{\alpha(1-\alpha)}2v^2+O(|v|^3),
$$

中心化项抵消线性项，二次项等于 $-u^2/2$。余项为 $O(|u|^3 t^{-\alpha/2})$，故 $\chi_t(u)\to e^{-u^2/2}$。由特征函数连续性定理可得弱收敛，但尚不能直接推出密度的逐点收敛。

## 92.2　复幂实部的全频下界

定义偶函数

$$
H(v)=\operatorname{Re}(1-iv)^\alpha-1.
$$

对于 $v>0$，令 $\theta=\arctan v$、$r=\sqrt{1+v^2}$，利用 $(1-iv)^\alpha=r^\alpha e^{-i\alpha\theta}$ 及其复导数，得

$$
H'(v)=\alpha r^{\alpha-1}\sin((1-\alpha)\theta)>0.
$$

因此由 $H(0)=0$ 及偶性得 $H(v)>0$（$v\ne0$）。在零附近有 $H(v)/v^2\to\alpha(1-\alpha)/2$，而在无穷远有 $H(v)/|v|^\alpha\to\cos(\alpha\pi/2)>0$。结合其在远离零的紧区间上的连续性，存在只依赖 $\alpha$ 的 $c>0$，使

$$
H(v)\ge
\begin{cases}
c v^2,& |v|\le1,\\
c |v|^\alpha,& |v|\ge1.
\end{cases}
$$

由特征函数精确式知 $|\chi_t(u)|=\exp[-t^\alpha H(u/(t\sigma_t))]$。当 $t\ge1$，若 $|u|\le t\sigma_t$，有

$$
t^\alpha H(u/(t\sigma_t))\ge
\frac{c}{\alpha(1-\alpha)}u^2.
$$

在其余频率区域有 $t^\alpha H(u/(t\sigma_t))\ge c|u|^\alpha/\sigma_t^\alpha$。由于 $\sigma_t\le\sqrt{\alpha(1-\alpha)}$，适当减小常数即得

$$
|\chi_t(u)|\le e^{-c_1\min(u^2,|u|^\alpha)}
\qquad(t\ge1,\ u\in\mathbb R).
$$

右侧在整个实轴上可积，且常数与 $t$ 无关。此处固定 $\alpha$；当 $\alpha$ 向端点变化时，本论证不提供统一常数。

## 92.3　标准化密度及导数的一致局部极限

第90章已证明 $X$ 具有全实轴光滑密度（其原记号为 $g_\alpha$，本章记作 $f_\alpha$）。倾斜变量具有连续密度 $g_t(s)=e^{-ts+t^\alpha} f_\alpha(s)$，标准化变量密度为 $p_t(y)=\sigma_t g_t(m_t+\sigma_t y)$。由可积特征函数的 Fourier 反演定理得到

$$
p_t(y)=\frac1{2\pi}\int_{\mathbb R}e^{-iuy}\chi_t(u)\,du.
$$

将第92.1节的逐点极限与第92.2节全频一致可积控制函数合并，由支配收敛有 $\|\chi_t-e^{-u^2/2}\|_1\to0$。记 $\varphi(y)=(2\pi)^{-1/2}e^{-y^2/2}$，便有

$$
\sup_{y\in\mathbb R}|p_t(y)-\varphi(y)|
\le\frac1{2\pi}\|\chi_t-e^{-u^2/2}\|_1\longrightarrow0.
$$

同样，控制函数乘以任意固定阶的 $|u|^k$ 后仍可积，可在积分号下求导，得到 $\sup_y|p_t^{(k)}(y)-\varphi^{(k)}(y)|\to0$，这里 $k$ 为非负整数。特别地，由 Fourier 反演式及统一可积控制函数的积分界，$\sup_y p_t(y)\le C_\alpha$ 对 $t\ge1$，为下一章的积分渐近提供一致上界。

## 92.4　正稳定密度的乘法渐近式

令 $x>0$ 趋于零，并取唯一参数

$$
t=t_x=(\alpha/x)^{1/(1-\alpha)},\qquad
m_t=x,\quad I(x)=(1-\alpha)t_x^\alpha.
$$

由精确密度关系 $f_\alpha(x)=e^{-I(x)}p_{t_x}(0)/\sigma_{t_x}$ 与 $p_{t_x}(0)\to\varphi(0)>0$，

$$
f_\alpha(x)\sim \frac{e^{-I(x)}}{\sqrt{2\pi}\,\sigma_{t_x}}
=\frac{t_x^{(2-\alpha)/2}}{\sqrt{2\pi\alpha(1-\alpha)}}e^{-(1-\alpha)t_x^\alpha}.
$$

该公式同时确定指数项及其幂次前因子。指数 $1/2$ 的稳定情形 $\alpha=1/2$ 时 $t_x=1/(4x^2)$，等式右侧正好成为第90章的显式密度 $e^{-1/(4x)}/(2\sqrt\pi x^{3/2})$，此特例中的首项即为精确密度。

更一般地，若 $\mathbb Ee^{-tX}=e^{-a t^\alpha}$ 且 $a>0$，则 $X$ 与 $a^{1/\alpha}X_1$ 同分布，其中 $X_1$ 为标准变量。由密度缩放或重复相同论证，令 $t_x=(a\alpha/x)^{1/(1-\alpha)}$，首项为

$$
f(x)\sim\frac{t_x^{(2-\alpha)/2}}{\sqrt{2\pi a\alpha(1-\alpha)}}e^{-a(1-\alpha)t_x^\alpha}.
$$

上述证明使用了稳定复幂的全频估计。对于一般正则变化的 Bernstein 指数，仍须独立建立倾斜密度的局部极限定理，方可得到乘法首项。

## 92.5　习题

<div data-mb-exercise="ch92-ex01">

**习题 92.1（平方根实部的两端极限）。** 对 $\alpha=1/2$ 写出 $H(v)$ 的平方根显式表达式，直接求 $H(v)/v^2$ 在零处极限及 $H(v)/|v|^{1/2}$ 在无穷远的极限。

</div>
<div data-mb-exercise="ch92-ex02">

**习题 92.2（倾斜特征指数的三阶展开）。** 由复幂展开求 $\log\chi_t(u)$ 的三阶项，并说明固定有限区间 $|u|\le M$ 上的余项阶数。注意中心化线性项和 $i$ 的符号。

</div>
<div data-mb-exercise="ch92-ex03">

**习题 92.3（带权 Fourier 反演与密度导数）。** 证明对固定非负整数 $k$，$\|p_t^{(k)}-\varphi^{(k)}\|_\infty\to0$，并解释为什么逐点特征函数收敛本身不能使用这个反演证明。

</div>
<div data-mb-exercise="ch92-ex04">

**习题 92.4（指数三分之一的密度首项）。** 对于 $\alpha=1/3$ 的标准正稳定变量，写出密度在 $x\downarrow0$ 时的指数以及幂次前因子的完整常数。

</div>
<div data-mb-exercise="ch92-ex05">

**习题 92.5（比例参数与显式密度）。** 设 $a=4,\alpha=1/2$，从密度缩放计算 $f(x)$，并与鞍点渐近公式逐项比较。

</div>

[本章习题解答](SOLUTIONS.md#第九十二章)
