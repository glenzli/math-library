# 第一百二十四章　对数 Sobolev 不等式蕴含的超 Poincaré 不等式及高斯反例

上一章证明多项式型超 Poincaré 准则等价于相应的短时超收缩界。自然的问题是：如果误差函数 $\beta(r)$ 不是多项式而是增长得更快，仅仅知道它对每个正 $r$ 有限，能否仍推出半群从 $L^1$ 到 $L^\infty$ 的平滑？本章从对数 Sobolev 不等式计算指数型准则，再用标准 Gaussian 测度与 Ornstein–Uhlenbeck 半群给出否定答案。

## 124.1 由熵得到超 Poincaré

在概率空间上记非负函数 $h$ 的熵为

$$
\operatorname{Ent}_\mu(h)=\int h\log h\,d\mu-
\left(\int h\,d\mu\right)\log\left(\int h\,d\mu\right),
$$

约定 $0\log0=0$，可允许正无穷。对非零 $f\in L^2$，令 $w=\|f\|_2^2$，$a=\|f\|_1^2$，$u=w/a\ge1$。

**引理（熵下界）。** $\operatorname{Ent}_\mu(f^2)\ge w\log(w/a)$。

**证明。** 令概率 $\nu$ 的密度为 $f^2/w$。在 $\nu$ 的几乎处处意义下 $|f|>0$，且

$$
\int \frac{\sqrt w}{|f|}\,d\nu
=\frac{\|f\|_1}{\sqrt w}.
$$

对数函数凹，用 Jensen 得 $\int\log(\sqrt w/|f|)\,d\nu\le\log(\|f\|_1/\sqrt w)$。乘 $-2w$ 即得断言；若熵正无穷，不等式直接成立。若需处理对数不可积，可先将自变量截断，再利用对数正部被可积自变量控制，以及熵负部在概率空间上有界，取得扩展实数版本的 Jensen。

假设能量满足对数 Sobolev 不等式

$$
\operatorname{Ent}_\mu(f^2)\le C\mathcal E(f),\qquad C>0.
$$

上面的熵下界给 $e=\mathcal E(f)/a\ge C^{-1}u\log u$。故

$$
\frac{\|f\|_2^2-r\mathcal E(f)}{\|f\|_1^2}
\le u-\frac rC u\log u .
$$

在 $u\ge1$ 上求右侧最大。若 $r\le C$，驻点 $u_*=e^{C/r-1}\ge1$，最大值为 $(r/C)e^{C/r-1}$；若 $r>C$，函数在 $u\ge1$ 递减，最大为一。故

$$
\boxed{\beta_*(r)\le
\begin{cases}
(r/C)e^{C/r-1},&0<r\le C,\\
1,&r>C .
\end{cases}}
$$

这样对数 Sobolev 不等式自动给所有正 $r$ 的超 Poincaré 准则，但短时间参数增长可能是 $e^{C/r}$，远快于上一章多项式情形。

## 124.2 标准 Gaussian 测度的 Ornstein–Uhlenbeck 半群

令 $\gamma(dx)=(2\pi)^{-1/2}e^{-x^2/2}\,dx$。对 $t\ge0$ 定义

$$
P_tg(x)=\int g(e^{-t}x+\sqrt{1-e^{-2t}}\,y)\,d\gamma(y).
$$

这是 Mehler 表示。若 $X,Y$ 是独立标准正态变量，$e^{-t}X+\sqrt{1-e^{-2t}}Y$ 仍服从标准正态，故 $\int P_tg\,d\gamma=\int g\,d\gamma$。两个高斯卷积合成时，线性系数相乘且两独立噪声的方差相加为 $1-e^{-2(t+s)}$，所以 $P_tP_s=P_{t+s}$。联合正态对 $(X,e^{-t}X+\sqrt{1-e^{-2t}}Y)$ 关于交换对称（两者方差相同、协方差矩阵对称交换），这证明 $P_t$ 关于 $\gamma$ 自伴。其正性与保常数直接由概率积分得到，再由 Jensen 得各 $L^q$ 压缩。

对于光滑有界且导数有界的 $g$，可逐项求导 $\partial_x P_tg=e^{-t}P_tg'$。时间方向可对高斯积分求导与分部积分；写 $\alpha=e^{-t}$、$\sigma=\sqrt{1-\alpha^2}$，$t>0$ 时

$$
\partial_t P_tg
=-\alpha xP_tg'+\frac{\alpha^2}{\sigma}\int y g'(\alpha x+\sigma y)\,d\gamma(y)
=-\alpha xP_tg'+\alpha^2 P_tg''
=(\partial_x^2-x\partial_x)P_tg.
$$

这里使用 Gaussian 分部积分 $\int yh(y)d\gamma=\int h'(y)d\gamma$。对应加权能量为 $\mathcal E(g)=\int |g'|^2d\gamma$，因为对紧支撑光滑测试分部积分给 $-\int u(g''-xg')d\gamma=\int u'g'd\gamma$。这也与第122章构造的闭能量半群一致：若 $g\in C_c^\infty$，$P_tg$ 及其前两阶导数有界，$xP_tg'\in L^2(\gamma)$，因此 $P_tg$ 属于闭形式对应算子定义域，且生成元是上述微分表达式。此处紧支撑测试足以验证形式恒等式，因为在加权 Sobolev 形式范数中，先乘趋一的紧支撑截断（截断导数一致有界）再局部磨光可得 $C_c^\infty$ 稠密。初值由 Mehler 积分在 $L^2$ 中收敛，热方程的能量唯一性于是识别两个半群，再以稠密性推广。

## 124.3 直接证明 Gaussian 对数 Sobolev

先令 $g$ 为正的光滑函数，具有正下界、有限上界和有界前两阶导数，例如 $g=f^2+\varepsilon$、$f\in C_c^\infty$。设 $g_t=P_tg$。其正下界和上界、总积分保持；生成元计算与 Gaussian 分部积分给

$$
\frac d{dt}\operatorname{Ent}_\gamma(g_t)
=-\int\frac{|g_t'|^2}{g_t}\,d\gamma .
$$

此分部积分可用紧支撑截断取极限，因参与的函数与导数有界，Gaussian 尾足以使截断边界项消失。由导数交换和概率积分的 Cauchy–Schwarz，

$$
\frac{|g_t'|^2}{g_t}
=e^{-2t}\frac{|P_tg'|^2}{P_tg}
\le e^{-2t}P_t\left(\frac{|g'|^2}{g}\right).
$$

当 $t\to\infty$ 时，$g_t(x)\to\int g\,d\gamma$，因为 Mehler 参数趋于 $0,1$，可用有界连续性及支配收敛。因此熵趋于零；积分上面熵导数与点态估计，得

$$
\operatorname{Ent}_\gamma(g)\le\frac12\int\frac{|g'|^2}{g}\,d\gamma .
$$

对 $g=f^2+\varepsilon$，右端至多 $2\int |f'|^2d\gamma$，令 $\varepsilon\downarrow0$ 得 $\operatorname{Ent}_\gamma(f^2)\le2\mathcal E(f)$ 对 $f\in C_c^\infty$ 成立。推广到一般形式域：以前节的紧支撑截断和局部磨光在形式范数中逼近，再取几乎处处收敛子列。$\int f_n^2\to\int f^2$，且 $s\log s\ge-1/e$，Fatou 引理给熵的下半连续性；右边能量收敛，从而不等式保持。故标准 Gaussian 可取第1节的常数 $C=2$。

## 124.4 Gaussian 指数型超 Poincaré 界的上下侧

第1节给 $0<r\le2$ 时 $\beta_*(r)\le (r/2)e^{2/r-1}$。为核对其量级确实不是多项式，使用实指数测试 $f_\lambda(x)=e^{\lambda x}$。Gaussian 矩母函数 $\int e^{sx}d\gamma=e^{s^2/2}$（完成平方）给

$$
\|f_\lambda\|_1^2=e^{\lambda^2},\quad
\|f_\lambda\|_2^2=e^{2\lambda^2},\quad
\mathcal E(f_\lambda)=\lambda^2 e^{2\lambda^2}.
$$

这些函数属于加权形式域。因此最佳常数至少满足

$$
\beta_*(r)\ge (1-r\lambda^2)e^{\lambda^2}.
$$

对 $0<r\le1$ 选择 $\lambda^2=1/r-1$，得到 $r e^{1/r-1}$。联合可写为

$$
r e^{1/r-1}\le\beta_*(r)\le (r/2)e^{2/r-1},\qquad 0<r\le1 .
$$

所以 $\log\beta_*(r)\asymp r^{-1}$ 当 $r\downarrow0$，排除了多项式上界。但这里没有确定指数中的最佳系数，不能从两侧不同的系数断言最佳 $\beta_*$ 的精确渐近式。

## 124.5 为什么不存在任何有限时间的 $L^1\to L^2$ 界

同一指数测试在 Mehler 积分下仍是指数函数：

$$
P_t f_\lambda(x)=\exp\left(\lambda e^{-t}x+\frac{\lambda^2}{2}(1-e^{-2t})\right).
$$

用矩母函数再算平方范数，

$$
\frac{\|P_t f_\lambda\|_2^2}{\|f_\lambda\|_1^2}
=\frac{e^{\lambda^2(1-e^{-2t})}e^{2\lambda^2 e^{-2t}}}{e^{\lambda^2}}
=e^{\lambda^2 e^{-2t}} .
$$

固定任意有限 $t>0$，让 $\lambda\to\infty$，比例趋于无穷。因此 $P_t$ 的 $L^1(\gamma)\to L^2(\gamma)$ 范数为无穷。若 $L^1\to L^\infty$ 有界，概率归一化立即给 $L^1\to L^2$ 有界，故超收缩性也失败。这是一个具有所有 $r>0$ 的超 Poincaré 准则且具有对数 Sobolev 的对称 Markov 半群，却无任何有限时刻的上述平滑界的具体例子。

上一章中，证明统一平滑要将大值阶段的不等式积分到有限时间。现在由对数 Sobolev 可得到的形式是 $v'\le-(2/C)v\log v$（沿半群取固定初值 $L^1$ 归一化，并用 $L^1$ 压缩）。对应标量方程解为 $v(t)=v(0)^{e^{-2t/C}}$，对任意有限 $t$ 仍随初值无界。这解释了指数型准则与多项式型准则在该证明机制中的区别；真实的 Mehler 反例则证明这不是仅因估计粗糙而产生的逻辑空缺。

## 习题

<div data-mb-exercise="ch124-ex01">

由密度 $f^2/\|f\|_2^2$ 和 Jensen 证明熵下界，再从对数 Sobolev 不等式优化得到指数型超 Poincaré 准则。

</div>

<div data-mb-exercise="ch124-ex02">

核对 Mehler 表示的半群、Gaussian 不变性、自伴性与导数交换公式。

</div>

<div data-mb-exercise="ch124-ex03">

对正有界的光滑初值严格推导熵耗散式与 Fisher 信息衰减上界，从而证明标准 Gaussian 的对数 Sobolev 常数上界为二。

</div>

<div data-mb-exercise="ch124-ex04">

对 $e^{\lambda x}$ 完成平方算出两个范数和能量，并优化 $\lambda$，给出小 $r$ 的指数型超 Poincaré 下界。

</div>

<div data-mb-exercise="ch124-ex05">

计算指数测试的 Mehler 演化比例 $\|P_tf_\lambda\|_2^2/\|f_\lambda\|_1^2$，说明为什么所有有限正时间均无 $L^1\to L^2$ 有界性；再求解熵控制对应的标量微分方程。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十四章)
