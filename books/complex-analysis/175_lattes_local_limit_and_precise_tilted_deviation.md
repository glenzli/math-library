# 第一百七十五章 Lattès 非格点局部极限与精确指数倾斜偏差

前两章已证明 Lattès 轨道观测的全实压力和非格点振荡谱隙。这里用有限频率支撑的傅里叶测试函数证明固定宽度的局部极限定理，再通过区间质量的统一上界控制逼近误差。最后建立原概率下非退化斜率内部的一侧尾概率前因子，从而区分指数级大偏差与精确到主要乘法常数的偏差估计。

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

其中 $C(z)=\mu(\Pi_z1)$、$0<\theta<1$。说明误差统一性的一个细节：局部解析本征值可取连续对数，且第173章谱分离给余谱幂的绝对界 $O(r^n)$、$r<\lambda_t$；分母的相对误差为 $O(\theta^n)$，除法时主指数的模不超过1（如下所证），故整体绝对误差仍一致指数小。

Taylor 展开给 $\Lambda(t+iu)-\Lambda(t)-ium=-\sigma^2u^2/2+O(|u|^3)$，缩小 $\eta$ 后实部不超过 $-\sigma^2u^2/4$。因此存在常数 $C,c>0$ 使

$$
|\chi_n(u)|\le C(e^{-cnu^2}+\theta^n)\quad(|u|\le\eta),\qquad
\chi_n(v/\sqrt n)\to e^{-\sigma^2v^2/2}
$$

对固定 $v$ 成立。另一方面对任一 $\eta\le |u|\le M$，由 $Z_n(t+iu)=\lambda_t^n\mu(h_t V_u^n(1/h_t))$ 和上一章的紧频率集衰减，得到 $\sup_{\eta\le|u|\le M}|\chi_n(u)|\le C_M\theta_M^n$，其中 $\theta_M<1$。这里只需要有限 $M$。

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

这比只有固定平移的中心局部极限更强；特别允许 $b$ 与 $\sqrt n$ 同阶移动。没有假设 $Y_n$ 本身具有密度。

## 175.3 一致局部质量界及对紧支撑函数的推广

取 $\phi_0(y)=(\sin y/y)^2$（在0处连续取1）。它非负可积，傅里叶变换为紧支撑的三角形函数，可由区间指标函数的逆傅里叶变换及乘积卷积公式得到。它在 $[-1,1]$ 上严格正且有正下界。因此第2节应用于 $\phi_0$，配合对有限个小 $n$ 的粗界，可取 $C<\infty$ 使对于所有 $n\ge1$、$b\in\mathbb R$，

$$
\boxed{\sqrt n\,\mu_{n,t}(Y_n\in[b,b+1])\le C.}
$$

这给出适合局部极限尺度的逼近范数。对任意连续紧支撑函数 $\phi$，令 $K(y)=\pi^{-1}(\sin y/y)^2$，则 $K\ge0$、$\int K=1$（上述三角形变换在零点给积分），取 $K_R(y)=RK(Ry)$、$\phi_R=K_R*\phi$。这些函数连续可积，傅里叶变换 $\widehat K_R\widehat\phi$ 可积并紧支撑，所以第2节广泛适用。又 $\int\phi_R=\int\phi$，且 $\|\phi_R-\phi\|_\infty\to0$，后者由 $\phi$ 一致连续和 $\int_{|y|>\delta}K_R(y)\,dy\to0$ 直接证明。

为把一致误差变为局部概率尺度下的误差，设 $\operatorname{supp}\phi\subset[-L,L]$。对于 $|y|>L+1$，由 $K_R(v)\le1/(\pi R v^2)$ 得

$$
|\phi_R(y)|\le\frac{\|\phi\|_1}{\pi R(|y|-L)^2}.
$$

于是将 $\mathbb R$ 以整数端点划为长度1的区间，有限个靠近 $[-L,L]$ 的区间上用一致逼近，远处用上述可求和的平方反比尾界，得到

$$
\sum_{j\in\mathbb Z}\sup_{y\in[j,j+1]}|\phi_R(y)-\phi(y)|\to0
\quad(R\to\infty).
$$

第3节的单位区间质量界遂给任意 $n,b$ 的误差上界

$$
\sqrt n\,\mathbb E_{n,t}|\phi_R(Y_n-b)-\phi(Y_n-b)|
\le C\sum_j\sup_{[j,j+1]}|\phi_R-\phi|.
$$

先固定 $R$ 让 $n\to\infty$，再令 $R\to\infty$，即可将第2节结论推广到一切连续紧支撑 $\phi$。这一步若仅用普通一致逼近、不控制 $\sqrt n$ 尺度，会多出不必要且发散的因子。

## 175.4 区间局部极限

给定固定 $\ell>0$，取非负连续紧支撑函数 $\phi_-,\phi_+$ 分别在下方和上方夹住 $1_{[0,\ell]}$，且 $\int\phi_-\ge \ell-\delta$、$\int\phi_+\le\ell+\delta$。它们可用端点附近线性斜坡构造，对开、半开区间也可用同一组上下夹逼（下函数端点取零，上函数覆盖闭区间）。使用已推广的局部极限及高斯密度统一上界，再令 $\delta\downarrow0$，得到

$$
\boxed{\lim_{n\to\infty}\sup_{b\in\mathbb R}
\left|\sqrt n\,\mu_{n,t}(Y_n\in[b,b+\ell])
-\ell g_\sigma(b/\sqrt n)\right|=0.}
$$

任意端点选择得到同样结论。其含义是固定宽度区间概率渐近由宽度和高斯密度决定，远离中心的移动也得到一致绝对误差；它并不保证极远尾区间的相对误差一致。通过对长度任意小的固定区间取该界，还可推知 $\sqrt n\sup_b\mu_{n,t}(\{Y_n=b\})\to0$。

## 175.5 一侧精确大偏差的主要常数

第173章给非退化压力的可达斜率区间 $(\alpha,\omega)$。对 $x\in(0,\omega)$，取唯一 $t>0$ 使 $\Lambda'(t)=x$，则 $I(x)=tx-\Lambda(t)$。原概率尾部由倾斜恒等式化为

$$
\mu(S_n f\ge nx)
=Z_n(t)e^{-tnx}\mathbb E_{n,t}
[e^{-tY_n}1_{\{Y_n\ge0\}}].
$$

要求最后的期望精确到 $n^{-1/2}$。在任意固定 $R>0$ 的区间 $[0,R]$，用有限分割的上下阶梯函数逼近 $e^{-ty}$，逐段应用第4节，得到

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

令 $R\to\infty$，得到完整期望的归一化极限 $g_\sigma(0)/t$。再用 $Z_n(t)\sim C_t e^{n\Lambda(t)}$ 即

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
