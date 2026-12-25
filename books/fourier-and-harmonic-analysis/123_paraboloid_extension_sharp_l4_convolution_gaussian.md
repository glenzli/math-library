# 第一百二十三章 二维抛物面的锐利四次延拓界、卷积密度与 Gaussian 取等

上一章从核的曲率衰减和 TT* 论证得到球面严格次临界限制界，端点需要额外结构。这里考虑另一条曲面：二维抛物面。它的两次表面测度卷积密度恰为常数，这使 $L^4$ 延拓估计不仅能够到达临界指数，还能得到最优常数和一个显式取等函数。证明同时揭示频率相互作用的几何。

## 123.1 抛物面延拓与尺度

定义 $\mathbb R^3$ 中的抛物面 $\{(\xi,|\xi|^2):\xi\in\mathbb R^2\}$。采用参数测度 $\mu$，即 Lebesgue 测度 $d\xi$ 通过上述图像映射的推前；它不同于诱导表面积元。对 Schwartz 的 $g:\mathbb R^2\to\mathbb C$ 定义

$$
Eg(x,t)=\int_{\mathbb R^2}e^{i(x\cdot\xi+t|\xi|^2)}g(\xi)d\xi,
\qquad (x,t)\in\mathbb R^2\times\mathbb R.
$$

这正是第96章的自由 Schrödinger 传播积分（随 Fourier 归一化及时间符号可能有常数变化）。

先看尺度：更一般参数维数 $n$ 时，定义 $g_\lambda(\xi)=\lambda^{-n/2}g(\xi/\lambda)$，则 $\|g_\lambda\|_2=\|g\|_2$，而

$$
Eg_\lambda(x,t)=\lambda^{n/2}Eg(\lambda x,\lambda^2t),\qquad
\|Eg_\lambda\|_q=\lambda^{n/2-(n+2)/q}\|Eg\|_q.
$$

统一全时空的有限 $q$ 延拓估计若对所有 $\lambda>0$ 成立，必须有 $q=2(n+2)/n$（取一个不为零且输出确有有限范数的输入，或在声称的估计下任取非零 Schwartz 输入）。当 $n=2$，临界指数恰为四。

## 123.2 两次表面测度卷积

在卷积中令频率变量为 $\xi,\eta\in\mathbb R^2$，换元

$$
\zeta=\xi+\eta,\qquad v=(\xi-\eta)/2,\qquad
\xi=\zeta/2+v,\quad \eta=\zeta/2-v.
$$

该线性变换绝对 Jacobian 等于一（每个坐标上的二乘二行列式绝对值为一），能量变为

$$
s=|\xi|^2+|\eta|^2=|\zeta|^2/2+2|v|^2.
$$

对任意非负紧支撑连续测试函数 $\varphi$，

$$
\int\varphi\,d(\mu*\mu)
=\int_{\mathbb R^2}\int_{\mathbb R^2}
\varphi(\zeta,|\zeta|^2/2+2|v|^2)\,dv\,d\zeta.
$$

对 $v$ 取极坐标 $v=r\omega(\theta)$，其中 $r\ge0,\theta\in[0,2\pi)$。此时 $dv=r\,dr\,d\theta$ 且 $ds=4r\,dr$。于是

$$
\int\varphi\,d(\mu*\mu)
=\frac{\pi}{2}\int_{\mathbb R^2}\int_{|\zeta|^2/2}^\infty
\varphi(\zeta,s)\,ds\,d\zeta .
$$

所以卷积测度有 Lebesgue 密度，几乎处处为

$$
\boxed{(\mu*\mu)(\zeta,s)=\frac\pi2\mathbf1_{\{s>|\zeta|^2/2\}}.}
$$

边界自身是零测集，没有额外原子：$r=0$ 在 $v$ 平面是零测。严格说等号表示其密度，而非在每一点指定测度的函数值。

## 123.3 加权卷积与 Cauchy–Schwarz

将复测度 $g\mu$ 定义为带参数密度 $g(\xi)d\xi$ 的推前。Schwartz 输入保证它有限；同一换元给其自卷积的 a.e. 密度 $G(\zeta,s)$，当 $s>|\zeta|^2/2$ 时，

$$
G(\zeta,s)=\frac14\int_0^{2\pi}
g(\zeta/2+r\omega(\theta))g(\zeta/2-r\omega(\theta))\,d\theta,\qquad
r=\sqrt{\frac{s-|\zeta|^2/2}{2}}.
$$

在区域之外密度为零。类似记 $H=(|g|^2\mu)*(|g|^2\mu)$ 的密度，它将积分中的两个因子替换为各自模平方。对角参数测度 $d\theta/4$ 作 Cauchy–Schwarz，得

$$
|G(\zeta,s)|^2\le\frac\pi2 H(\zeta,s).
$$

原因是均匀角测度总质量 $2\pi/4=\pi/2$。另一方面非负性、Tonelli 或卷积总质量公式给

$$
\int_{\mathbb R^3} H(\zeta,s)\,d\zeta ds
=\left(\int_{\mathbb R^2}|g(\xi)|^2d\xi\right)^2.
$$

因此 $G\in L^2(\mathbb R^3)$，且 $\|G\|_2^2\le(\pi/2)\|g\|_2^4$。这一步只用两个频率位置在固定总动量与总能量下形成一个圆，以及该圆对推前测度贡献的质量恰好为常数。

## 123.4 Plancherel 与锐常数

仍沿用非单位 Fourier 变换 $\widehat F(\omega)=\int e^{-iy\cdot\omega}F(y)dy$，其 Plancherel 公式为 $\|\widehat F\|_2^2=(2\pi)^3\|F\|_2^2$（三维）。由有限复测度卷积的 Fourier 恒等式，

$$
(Eg(x,t))^2=\int_{\mathbb R^3}e^{i(x\cdot\zeta+ts)}G(\zeta,s)d\zeta ds.
$$

$G$ 同时可积（因为原复测度有限）和平方可积，所以右侧的连续 Fourier 积分也代表 Plancherel 意义下的变换。于是

$$
\|Eg\|_4^4=(2\pi)^3\|G\|_2^2
\le(2\pi)^3\frac\pi2\|g\|_2^4=4\pi^4\|g\|_2^4.
$$

得到

$$
\boxed{\|Eg\|_{L^4(\mathbb R^3)}\le\sqrt2\,\pi\|g\|_{L^2(\mathbb R^2)}.}
$$

Schwartz 在 $L^2$ 中稠密，估计使输出在 $L^4$ 中 Cauchy，故它定义唯一有界的延拓算子到所有 $L^2$ 输入。对于不一定可积的输入，这个定义应理解为该范数延拓，而不要求原逐点积分绝对收敛。

## 123.5 Gaussian 取等及直接校验

取任意 $a>0$，$g(\xi)=e^{-a|\xi|^2}$。在上面的总能量纤维内，

$$
g(\xi)g(\eta)=e^{-a(|\xi|^2+|\eta|^2)}=e^{-as},
$$

与角参数无关；所以第3节的 Cauchy–Schwarz 处处取等，其他步骤都是等式。于是常数 $\sqrt2\pi$ 确实最优。这个论证证明存在 Gaussian 最优函数，但不宣称分类了所有可能的取等函数。

还可以用传播积分完全独立地核对数值。令 $b=a-it$，由于 $\operatorname{Re}b>0$，复 Gaussian 公式给

$$
Eg(x,t)=\frac{\pi}{a-it}\exp\left(-\frac{|x|^2}{4(a-it)}\right).
$$

故

$$
|Eg(x,t)|^4=\frac{\pi^4}{(a^2+t^2)^2}
\exp\left(-\frac{a|x|^2}{a^2+t^2}\right).
$$

先对 $\mathbb R^2$ 的 $x$ 积分，结果 $\pi^5/[a(a^2+t^2)]$，再对整条实轴的 $t$ 积分，得到 $\|Eg\|_4^4=\pi^6/a^2$。而 $\|g\|_2^2=\pi/(2a)$，所以两端比值恰满足 $\|Eg\|_4^4/\|g\|_2^4=4\pi^4$，验证前面的常数及归一化。

## 123.6 为什么二维恰好特殊

对一般参数维数 $n\ge1$，第2节的线性 Jacobian 仍为一，而径向体积为 $r^{n-1}dr\,d\sigma_{n-1}$。仍有 $ds=4rdr$，故卷积密度几乎处处为

$$
(\mu_n*\mu_n)(\zeta,s)=
\frac{|S^{n-1}|}{4}
\left(\frac{s-|\zeta|^2/2}{2}\right)^{(n-2)/2}
\mathbf1_{\{s>|\zeta|^2/2\}}.
$$

$n=1$ 可把 $S^0$ 理解为两个方向、每个质量为一。只有 $n=2$，能量差幂次为零，纤维总质量为常数。这与第1节尺度相容：一般维数全时空临界指数不是四。直接重复此处的常数卷积论证，不能无条件得到其他维数的相同无权四范数。方法能否推广，需要改进使用的多线性结构而非忽略阶数变化。

## 习题

<div data-mb-exercise="ch123-ex01">

对参数维数 $n$ 推导保持 $L^2$ 输入范数的尺度变换及必要临界时空指数，解释 $n=2$ 的特殊性。

</div>

<div data-mb-exercise="ch123-ex02">

用推前测度的测试函数公式严格推导二维抛物面自卷积密度，特别核对 Jacobian 和常数 $\pi/2$。

</div>

<div data-mb-exercise="ch123-ex03">

证明加权密度 $G,H$ 的 Cauchy–Schwarz 界和 Plancherel 关系，建立完整的 $L^2\to L^4$ 估计及一般 $L^2$ 延拓。

</div>

<div data-mb-exercise="ch123-ex04">

证明 Gaussian 在纤维 Cauchy–Schwarz 中取等，并以显式传播积分独立计算两边范数比例，验证最优常数。

</div>

<div data-mb-exercise="ch123-ex05">

计算一般维数 $n$ 的表面测度自卷积密度，说明其何时有一致有界且非零的常数密度，以及怎样和尺度条件吻合。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十三章)
