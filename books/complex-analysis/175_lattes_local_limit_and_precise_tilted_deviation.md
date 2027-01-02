# 第一百七十五章 Lattès 非格点局部极限与精确指数倾斜偏差

前两章建立了 Lattès 轨道观测的全实参数压力与非格点振荡谱隙。本章先利用具有紧频率支撑的 Fourier 测试函数证明局部极限定理，再借助一致的区间概率上界推广至固定宽度区间。最后通过指数倾斜推导非退化内部斜率处单侧偏差概率的精确渐近公式。

## 175.1 有限轨道倾斜的中心化特征函数

沿用实 Lipschitz 观测 $f$、原平衡概率 $\mu$、$S_n f=\sum_{j=0}^{n-1}f\circ T^j$ 与指数矩 $Z_n(z)=\mu(e^{zS_n f})$。假设 $\mu(f)=0$，并且满足上一章的非格点条件。固定实参数 $t$，记

$$
m=\Lambda'(t),\qquad \sigma^2=\Lambda''(t),\qquad
C_t=\mu(\Pi_t1)>0.
$$

这里 $\Pi_t$ 是原加权转移的主本征投影，$Z_n(t)\sim C_t e^{n\Lambda(t)}$。非格点条件保证 $\sigma^2>0$：若为零，第173章证明 $f=G\circ T-G$ 有 Lipschitz 实余边界形式，则 $e^{iu f(y)}e^{iu G(y)}=e^{iuG(Ty)}$ 对任意实 $u$ 都构成乘法余边界，矛盾。

定义有限时刻倾斜概率 $d\mu_{n,t}=e^{tS_n f}d\mu/Z_n(t)$ 及中心化变量 $Y_n=S_n f-nm$。它的特征函数为

$$
\chi_n(u)=\mathbb E_{n,t}e^{iuY_n}
=e^{-iunm}\frac{Z_n(t+iu)}{Z_n(t)}.
$$

利用第173章局部统一复谱分解，对于足够小的固定 $\eta>0$、$|u|\le\eta$，有

$$
\chi_n(u)=\frac{C(t+iu)}{C_t}
\exp\{n[\Lambda(t+iu)-\Lambda(t)-ium]\}+O(\theta^n),
$$

其中 $C(z)=\mu(\Pi_z1)$、$0<\theta<1$。误差的一致性来自局部复谱分解：解析本征值可取连续对数分支，第173章给出余谱幂的绝对界 $O(r^n)$，其中 $r<\lambda_t$；分母的相对误差为 $O(\theta^n)$，而主指数项的模不超过1（见下文），故相除后所得绝对误差仍一致地指数衰减。

Taylor 展开给 $\Lambda(t+iu)-\Lambda(t)-ium=-\sigma^2u^2/2+O(|u|^3)$，缩小 $\eta$ 后实部不超过 $-\sigma^2u^2/4$。因此存在常数 $C,c>0$ 使

$$
|\chi_n(u)|\le C(e^{-cnu^2}+\theta^n)\quad(|u|\le\eta),\qquad
\chi_n(v/\sqrt n)\to e^{-\sigma^2v^2/2}
$$

对每个固定 $v$ 成立。另一方面，对任意紧频带 $\eta\le |u|\le M$，由 $Z_n(t+iu)=\lambda_t^n\mu(h_t V_u^n(1/h_t))$ 及上一章的紧频率集衰减估计，得 $\sup_{\eta\le|u|\le M}|\chi_n(u)|\le C_M\theta_M^n$，其中 $\theta_M<1$。该结论限于有限的 $M$。

对足够大的 $n$，分母 $Z_n(t)/\lambda_t^n$ 位于 $C_t$ 的严格正邻域内，故倒数的相对误差仍为几何阶。对有限个小 $n$，利用 $Z_n(t)>0$ 与特征函数模不超过一，可统一扩大估计常数。若给定紧频带为空集，则相应远频部分无需估计。

## 175.2 有限频率测试函数的统一局部极限

采用傅里叶变换约定 $\widehat\phi(u)=\int_{\mathbb R} e^{-iuy}\phi(y)\,dy$。先取连续可积函数 $\phi$，其傅里叶变换可积并支撑于有限区间 $[-M,M]$。由傅里叶反演和 Fubini 定理，对任意平移 $b\in\mathbb R$，

$$
\sqrt n\,\mathbb E_{n,t}\phi(Y_n-b)
=\frac{\sqrt n}{2\pi}\int_{-M}^M
\widehat\phi(u)e^{-iub}\chi_n(u)\,du.
$$

远离零频率的部分由第1节的统一衰减趋零，与 $b$ 无关。近零部分作 $v=u\sqrt n$ 代换。$\widehat\phi(v/\sqrt n)\to\widehat\phi(0)=\int\phi$；去掉 $O(\theta^n)$ 部分的积分误差至多 $O(\sqrt n\,\theta^n)$。主项有可积高斯函数作为绝对上界，故支撑扩展后的主项在 $v$ 的 $L^1$ 中趋于 $\widehat\phi(0)e^{-\sigma^2 v^2/2}$。因为乘子 $e^{-ivb/\sqrt n}$ 的模恒为1，这个积分收敛误差对所有 $b$ 一致。计算高斯傅里叶积分，得

$$
\boxed{\sup_{b\in\mathbb R}\left|
\sqrt n\,\mathbb E_{n,t}\phi(Y_n-b)
-g_\sigma(b/\sqrt n)\int\phi
\right|\to0,\qquad
g_\sigma(x)=\frac{e^{-x^2/(2\sigma^2)}}{\sqrt{2\pi\sigma^2}}.}
$$

上述结论对所有平移参数一致；特别允许 $b$ 与 $\sqrt n$ 同阶变化。这里不要求 $Y_n$ 的分布具有密度。

## 175.3 一致局部质量界及对紧支撑函数的推广

令 $\phi_0(y)=(\sin y/y)^2$（在0处连续取1）。它非负且可积，其 Fourier 变换为具有紧支撑的三角形函数，可由区间示性函数的逆变换及乘积卷积公式得到。在 $[-1,1]$ 上该函数具有严格正的下界。因此对 $\phi_0$ 应用第2节的局部极限，并对有限个小 $n$ 单独扩大常数，可得常数 $C<\infty$，使对任意 $n\ge1$ 及 $b\in\mathbb R$，均有

$$
\boxed{\sqrt n\,\mu_{n,t}(Y_n\in[b,b+1])\le C.}
$$

该估计给出与局部极限尺度相容的逼近范数。对任意连续紧支撑函数 $\phi$，取 $K(y)=\pi^{-1}(\sin y/y)^2$，则 $K\ge0$、$\int K=1$（由三角形变换在零点的取值得到）。令 $K_R(y)=RK(Ry)$、$\phi_R=K_R*\phi$。所得函数连续可积，其 Fourier 变换 $\widehat K_R\widehat\phi$ 可积且紧支撑，满足第2节的假设。又 $\int\phi_R=\int\phi$，且 $\|\phi_R-\phi\|_\infty\to0$，这由 $\phi$ 的一致连续性及 $\int_{|y|>\delta}K_R(y)\,dy\to0$ 推出。

为把一致误差变为局部概率尺度下的误差，设 $\operatorname{supp}\phi\subset[-L,L]$。对于 $|y|>L+1$，由 $K_R(v)\le1/(\pi R v^2)$ 得

$$
|\phi_R(y)|\le\frac{\|\phi\|_1}{\pi R(|y|-L)^2}.
$$

将 $\mathbb R$ 按整数端点分为单位区间，在邻近 $[-L,L]$ 的有限个区间上使用一致逼近，在其余区间上应用上述可求和的平方反比尾界。因此

$$
\sum_{j\in\mathbb Z}\sup_{y\in[j,j+1]}|\phi_R(y)-\phi(y)|\to0
\quad(R\to\infty).
$$

由本节的单位区间概率界，可得对任意 $n,b$ 一致成立的误差估计：

$$
\sqrt n\,\mathbb E_{n,t}|\phi_R(Y_n-b)-\phi(Y_n-b)|
\le C\sum_j\sup_{[j,j+1]}|\phi_R-\phi|.
$$

先固定 $R$ 令 $n\to\infty$，再令 $R\to\infty$，便将第2节的局部极限定理推广至任意连续紧支撑函数 $\phi$。这里需在概率估计的 $\sqrt n$ 尺度上控制误差，不能只使用普通一致逼近。

具体地，采用第2节的变换约定，$1_{[-1,1]}$ 的逆变换为 $\sin y/(\pi y)$。由 Fourier 乘积卷积公式（也可先在 $L^2$ 中逼近区间示性函数），得到

$$
\widehat\phi_0(u)=\frac{\pi}{2}(2-|u|)_+,\qquad \int_{\mathbb R}\phi_0(y)\,dy=\pi.
$$

这里正部符号使变换支撑于 $[-2,2]$，且变换函数可积。因此 $K$ 的归一化常数及前述有限频率假设均已验证。

## 175.4 区间局部极限

给定固定 $\ell>0$，取非负连续紧支撑函数 $\phi_-,\phi_+$ 分别在下方和上方夹住 $1_{[0,\ell]}$，且 $\int\phi_-\ge \ell-\delta$、$\int\phi_+\le\ell+\delta$。它们可用端点附近线性斜坡构造，对开、半开区间也可用同一组上下夹逼（下函数端点取零，上函数覆盖闭区间）。使用已推广的局部极限及高斯密度统一上界，再令 $\delta\downarrow0$，得到

$$
\boxed{\lim_{n\to\infty}\sup_{b\in\mathbb R}
\left|\sqrt n\,\mu_{n,t}(Y_n\in[b,b+\ell])
-\ell g_\sigma(b/\sqrt n)\right|=0.}
$$

更换区间端点的开闭性不影响结论。固定宽度区间概率的主项由宽度和高斯密度确定，且平移参数上的绝对误差一致；这不意味着极远尾区间的相对误差亦一致。利用任意小的固定区间还可推出 $\sqrt n\sup_b\mu_{n,t}(\{Y_n=b\})\to0$。

## 175.5 一侧精确大偏差的主要常数

第173章给非退化压力的可达斜率区间 $(\alpha,\omega)$。对 $x\in(0,\omega)$，取唯一 $t>0$ 使 $\Lambda'(t)=x$，则 $I(x)=tx-\Lambda(t)$。原概率尾部由倾斜恒等式化为

$$
\mu(S_n f\ge nx)
=Z_n(t)e^{-tnx}\mathbb E_{n,t}
[e^{-tY_n}1_{\{Y_n\ge0\}}].
$$

下面将最后的期望估计到精确的 $n^{-1/2}$ 阶。在任意固定 $R>0$ 的区间 $[0,R]$ 上，用有限分割的上、下阶梯函数夹逼 $e^{-ty}$，逐段应用第4节，得到

$$
\sqrt n\,\mathbb E_{n,t}
[e^{-tY_n}1_{\{0\le Y_n<R\}}]
\to g_\sigma(0)\int_0^R e^{-ty}\,dy .
$$

对于 $Y_n\ge R$，第3节一致质量界与长度1分割给

$$
\sqrt n\,\mathbb E_{n,t}[e^{-tY_n}1_{\{Y_n\ge R\}}]
\le C\sum_{j=0}^\infty e^{-t(R+j)}
=\frac{Ce^{-tR}}{1-e^{-t}}.
$$

令 $R\to\infty$，可得完整期望的归一化极限 $g_\sigma(0)/t$。结合 $Z_n(t)\sim C_t e^{n\Lambda(t)}$，即得

$$
\boxed{\mu(S_n f/n\ge x)\sim
\frac{C_t}{t\sqrt{2\pi n\Lambda''(t)}}\,e^{-nI(x)}
\quad(0<x<\omega).}
$$

对于 $x\in(\alpha,0)$，对 $-f$ 使用同一证明，得 $\mu(S_n f/n\le x)\sim C_t e^{-nI(x)}/(|t|\sqrt{2\pi n\Lambda''(t)})$，此处 $t<0$ 仍是原观测的倾斜参数。严格和非严格尾部相同前因子，因为中心点原子在倾斜尺度下已证为 $o(n^{-1/2})$。此处仅对固定非零内部斜率、非格点条件成立；格点精细偏差、端点以及 $x$ 同时随样本量逼近零或边界等，都需另外分析。乘法前因子 $C_t$ 不能误省，因为原初始概率是 $\mu$ 而非倾斜后的不变概率。

## 习题

<div data-mb-exercise="ch175-ex01">

推导有限轨道倾斜特征函数的近零高斯估计与远离零紧频率集的指数界，说明非格点条件为什么蕴含正方差率。

</div>

<div data-mb-exercise="ch175-ex02">

通过傅里叶反演证明有限频率测试函数的统一局部极限，明确哪一步给出对全部平移的一致性。

</div>

<div data-mb-exercise="ch175-ex03">

构造单位区间质量界，再用平方正弦核的卷积将局部极限推广到连续紧支撑函数。

</div>

<div data-mb-exercise="ch175-ex04">

通过连续函数夹逼证明开、闭和半开固定宽度区间的统一局部极限，并证明最大原子质量为 $o(n^{-1/2})$。

</div>

<div data-mb-exercise="ch175-ex05">

通过指数倾斜、有限区间阶梯逼近及一致尾部界推导正负内部斜率的一侧精确偏差公式。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十五章)
