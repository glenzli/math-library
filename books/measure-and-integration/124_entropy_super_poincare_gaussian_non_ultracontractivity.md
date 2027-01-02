# 第一百二十四章　对数 Sobolev 不等式蕴含的超 Poincaré 不等式及高斯反例

上一章在多项式增长条件下建立了超 Poincaré 不等式与半群超有界性的等价关系。本章研究系数函数 $\beta(r)$ 在正参数趋于零时具有更快增长的情形，检验其对每个正 $r$ 有限是否足以保证半群从 $L^1$ 到 $L^\infty$ 的有界性。先由对数 Sobolev 不等式建立指数型超 Poincaré 不等式，再以标准高斯测度的 Ornstein–Uhlenbeck 半群给出反例。

## 124.1 熵下界与指数型超 Poincaré 不等式

在概率空间上记非负函数 $h$ 的熵为

$$
\operatorname{Ent}_\mu(h)=\int h\log h\,d\mu-
\left(\int h\,d\mu\right)\log\left(\int h\,d\mu\right),
$$

约定 $0\log0=0$，可允许正无穷。对非零实值 $f\in L^2$，令 $w=\|f\|_2^2$，$a=\|f\|_1^2$，$u=w/a\ge1$。

**引理（熵下界）。** $\operatorname{Ent}_\mu(f^2)\ge w\log(w/a)$。

**证明。** 令概率 $\nu$ 的密度为 $f^2/w$。在 $\nu$ 的几乎处处意义下 $|f|>0$，且

$$
\int \frac{\sqrt w}{|f|}\,d\nu
=\frac{\|f\|_1}{\sqrt w}.
$$

对数函数凹，由 Jensen 不等式得 $\int\log(\sqrt w/|f|)\,d\nu\le\log(\|f\|_1/\sqrt w)$。乘 $-2w$ 即得断言；若熵正无穷，不等式直接成立。为严格处理对数可积性，记 $Y=\sqrt w/|f|$（在 $\nu$ 零测集上任意定义），应用对数凹函数 Jensen 于 $Y+\eta$，$0<\eta\le1$。此时对数负部有界，正部由 $Y+1$ 控制；令 $\eta\downarrow0$，利用单调收敛于负部和支配收敛于正部，得到上述扩展实数不等式。

沿用第123章的形式域与能量，假设对任意实值形式域函数满足对数 Sobolev 不等式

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

## 124.2 标准高斯测度的 Ornstein–Uhlenbeck 半群

令 $\gamma(dx)=(2\pi)^{-1/2}e^{-x^2/2}\,dx$。对 $t\ge0$ 定义

$$
P_tg(x)=\int g(e^{-t}x+\sqrt{1-e^{-2t}}\,y)\,d\gamma(y).
$$

这是 Mehler 表示。若 $X,Y$ 是独立标准正态变量，$e^{-t}X+\sqrt{1-e^{-2t}}Y$ 仍服从标准正态，故 $\int P_tg\,d\gamma=\int g\,d\gamma$。两次 Mehler 算子的复合中，线性系数相乘且经过线性系数加权的两独立噪声方差之和为 $e^{-2s}(1-e^{-2t})+(1-e^{-2s})=1-e^{-2(t+s)}$，所以 $P_tP_s=P_{t+s}$。联合高斯向量 $(X,e^{-t}X+\sqrt{1-e^{-2t}}Y)$ 在两坐标交换下分布不变（两者方差相同、协方差矩阵对称交换），由此可知 $P_t$ 关于 $\gamma$ 自伴。其保非负性及保持常数的性质由概率积分得到，对 $1\le q<\infty$ 由 Jensen 不等式和不变性得各 $L^q$ 收缩性，对 $q=\infty$ 由概率积分直接得到；初值 $t=0$ 时为恒等算子。

对于光滑有界且一、二阶导数有界的 $g$，可在积分号下求导 $\partial_x P_tg=e^{-t}P_tg'$。对时间参数求导并作高斯分部积分；写 $\alpha=e^{-t}$、$\sigma=\sqrt{1-\alpha^2}$，$t>0$ 时

$$
\partial_t P_tg
=-\alpha xP_tg'+\frac{\alpha^2}{\sigma}\int y g'(\alpha x+\sigma y)\,d\gamma(y)
=-\alpha xP_tg'+\alpha^2 P_tg''
=(\partial_x^2-x\partial_x)P_tg.
$$

此处使用高斯分部积分 $\int yh(y)d\gamma=\int h'(y)d\gamma$。对应加权能量为 $\mathcal E(g)=\int |g'|^2d\gamma$，因为对紧支撑光滑测试分部积分给 $-\int u(g''-xg')d\gamma=\int u'g'd\gamma$。这也与第122章构造的闭形式对应的半群一致：若 $g\in C_c^\infty$，$P_tg$ 及其前两阶导数有界，$xP_tg'\in L^2(\gamma)$，因此 $P_tg$ 属于闭形式对应算子定义域，且生成元是上述微分表达式。此处紧支撑测试足以验证形式恒等式，因为在加权 Sobolev 形式范数中，先乘光滑紧支撑截断 $\chi_R$（$0\le\chi_R\le1$，当 $|x|\le R$ 时为一，$\chi_R'$ 一致有界且仅在远离原点的区间非零），由支配收敛控制 $f\chi_R$ 及导数 $f'\chi_R+f\chi_R'$，再局部光滑卷积逼近可得 $C_c^\infty$ 稠密。由 Mehler 积分可知初值在 $L^2$ 中实现强收敛（先对紧支撑光滑函数逐点及支配收敛）。在正时间区间，由生成元公式，Mehler 解的点态时间导数绝对值以常数乘 $1+|x|$ 控制，其平方在高斯测度下可积，故时间微分在 $L^2$ 中成立。与闭形式谱半群解相减，差 $h(t)$ 满足 $\partial_t h=-Ah$，从而 $\frac d{dt}\|h(t)\|_2^2=-2\mathcal E(h(t))\le0$；让初始时刻趋零即得两解相同，再由稠密性推广。

## 124.3 标准高斯的对数 Sobolev 不等式

先令 $g$ 为正的光滑函数，具有正下界、有限上界和有界前两阶导数，例如 $g=f^2+\varepsilon$（$\varepsilon>0$、$f\in C_c^\infty$ 为实值）。设 $g_t=P_tg$。半群保持给定的正下界、上界及总积分；在任意紧正时间区间内，由生成元公式，时间导数的绝对值以常数乘 $1+|x|$ 控制，且 $\log g_t$ 有界，故可在熵积分下求导；再由高斯分部积分得

$$
\frac d{dt}\operatorname{Ent}_\gamma(g_t)
=-\int\frac{|g_t'|^2}{g_t}\,d\gamma .
$$

此分部积分可用紧支撑截断取极限，由于参与的函数与导数均有界，高斯尾部衰减保证截断产生的余项趋于零。由导数交换和概率积分的 Cauchy–Schwarz，

$$
\frac{|g_t'|^2}{g_t}
=e^{-2t}\frac{|P_tg'|^2}{P_tg}
\le e^{-2t}P_t\left(\frac{|g'|^2}{g}\right).
$$

当 $t\to\infty$ 时，$g_t(x)\to\int g\,d\gamma$，因为 Mehler 表示中的两个参数分别趋于 $0,1$，可用有界连续性及支配收敛。由共同正下界、上界与不变性，支配收敛给熵趋于零；同理 $t\downarrow0$ 时熵趋于初值熵。将熵导数的恒等式与点态估计在时间上积分，得

$$
\operatorname{Ent}_\gamma(g)\le\frac12\int\frac{|g'|^2}{g}\,d\gamma .
$$

对 $g=f^2+\varepsilon$，右端至多 $2\int |f'|^2d\gamma$，由有界性和 $s\log s$ 在零处的连续延拓，令 $\varepsilon\downarrow0$ 得 $\operatorname{Ent}_\gamma(f^2)\le2\mathcal E(f)$ 对 $f\in C_c^\infty$ 成立。推广到一般形式域：利用第124.2节的紧支撑截断和局部光滑卷积，在形式范数中逼近，再取几乎处处收敛子列。$\int f_n^2d\gamma\to\int f^2d\gamma$，且 $s\log s\ge-1/e$，Fatou 引理给熵的下半连续性；右侧能量收敛，从而不等式保持。故标准高斯测度可取第124.1节的常数 $C=2$。

## 124.4 高斯超 Poincaré 最优系数的指数阶

由第124.1节得 $0<r\le2$ 时 $\beta_*(r)\le (r/2)e^{2/r-1}$。为给出指数型增长的下界，取实指数测试函数 $f_\lambda(x)=e^{\lambda x}$。高斯矩母函数 $\int e^{sx}d\gamma=e^{s^2/2}$（完成平方）给

$$
\|f_\lambda\|_1^2=e^{\lambda^2},\quad
\|f_\lambda\|_2^2=e^{2\lambda^2},\quad
\mathcal E(f_\lambda)=\lambda^2 e^{2\lambda^2}.
$$

这些函数属于加权形式域。因此最优系数满足下界

$$
\beta_*(r)\ge (1-r\lambda^2)e^{\lambda^2}.
$$

对 $0<r\le1$，将 $s=\lambda^2\ge0$ 代入，下界的导数为 $(1-r-rs)e^s$，故在 $s=1/r-1$ 取最大值，即选择 $\lambda^2=1/r-1$，得到 $r e^{1/r-1}$。结合上界得

$$
r e^{1/r-1}\le\beta_*(r)\le (r/2)e^{2/r-1},\qquad 0<r\le1 .
$$

所以 $\log\beta_*(r)\asymp r^{-1}$ 当 $r\downarrow0$，故不存在多项式上界。但上下界指数的系数不同，不能据此确定最优 $\beta_*$ 的精确渐近式。

## 124.5 有限时间 $L^1\to L^2$ 有界性的反例

同一指数测试函数在 Mehler 积分下仍是指数函数：

$$
P_t f_\lambda(x)=\exp\left(\lambda e^{-t}x+\frac{\lambda^2}{2}(1-e^{-2t})\right).
$$

应用矩母函数计算平方范数，

$$
\frac{\|P_t f_\lambda\|_2^2}{\|f_\lambda\|_1^2}
=\frac{e^{\lambda^2(1-e^{-2t})}e^{2\lambda^2 e^{-2t}}}{e^{\lambda^2}}
=e^{\lambda^2 e^{-2t}} .
$$

固定任意有限 $t>0$，令 $\lambda\to\infty$，所得比值趋于无穷。因此 $P_t$ 的 $L^1(\gamma)\to L^2(\gamma)$ 范数为无穷。若 $L^1\to L^\infty$ 有界，由概率归一化可得 $L^1\to L^2$ 有界，故不具有超有界性。因此具有所有 $r>0$ 的超 Poincaré 不等式和对数 Sobolev 不等式的对称 Markov 半群，未必具有任何有限正时间的上述范数上界。

![OU 半群指数测试的范数比值](assets/figures/ch124-ou-exponential-norm-ratio.svg)

图124.1　对指数测试函数 fλ，纵轴为归一化平方范数比的自然对数 λ²e⁻²ᵗ。三个固定时间的曲线随 λ 均无界；减小二次系数并不能将其变为统一有限的上界。

上一章中，从较大初值下降至有界阈值所需的时间需要统一控制。对数 Sobolev 不等式蕴含的微分不等式为 $v'\le-(2/C)v\log v$（对非零初值取 $a=\|f\|_1^2$，$v=\|P_tf\|_2^2/a$。由熵下界及 $L^1$ 收缩性得 $\operatorname{Ent}_\mu((P_tf)^2)\ge a v\log v$，结合方差型平方范数导数公式即得）。对应标量方程解为 $v(t)=v(0)^{e^{-2t/C}}$，当 $t$ 为有限值时，该解仍随初值增长至无穷。所以该微分比较不能给出独立于初值的统一范数上界。上述 Mehler 计算则给出了真实的反例。

## 124.6 习题

<div data-mb-exercise="ch124-ex01">

由密度 $f^2/\|f\|_2^2$ 和 Jensen 证明熵下界，再从对数 Sobolev 不等式优化得到指数型超 Poincaré 准则。

</div>

<div data-mb-exercise="ch124-ex02">

证明 Mehler 表示的半群律、高斯测度的不变性、自伴性与导数交换公式。

</div>

<div data-mb-exercise="ch124-ex03">

对具有统一正下界、有限上界及有界一、二阶导数的光滑初值严格推导熵耗散式与 Fisher 信息衰减上界，从而证明标准高斯测度的对数 Sobolev 常数上界为二。

</div>

<div data-mb-exercise="ch124-ex04">

对 $e^{\lambda x}$ 完成平方算出两个范数和能量，并优化 $\lambda$，给出小 $r$ 的指数型超 Poincaré 下界。

</div>

<div data-mb-exercise="ch124-ex05">

计算指数测试的 Mehler 演化范数比值 $\|P_tf_\lambda\|_2^2/\|f_\lambda\|_1^2$，证明有限正时间不存在 $L^1\to L^2$ 的有界性；再求解熵控制对应的标量微分方程。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十四章)
