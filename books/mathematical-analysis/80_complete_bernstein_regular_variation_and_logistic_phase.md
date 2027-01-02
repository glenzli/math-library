# 第八十章　完全 Bernstein 函数的正则变化与对数尺度相位平均

本章研究完全 Bernstein 函数在零和无穷远处的正则变化。通过对数坐标变换，将对数斜率表示为相位密度与固定概率核的卷积，并证明正则变化等价于对数斜率具有极限。最后给出相位密度不收敛而其核平均收敛的反例。

## 80.1　对数尺度上的 Logistic 核

设非零完全 Bernstein 函数 $F$ 的相位密度为 $0\le\xi(s)\le1$，由第七十九章：

$$
(\log F)'(x)=\int_0^\infty\frac{\xi(s)}{(x+s)^2}ds
\qquad(x>0).
$$

令 $t=\log x$、$s=e^{t+u}$，定义

$$
\eta(v)=\xi(e^v),\qquad
g(t)=\log F(e^t),\qquad
K(u)=\frac{e^u}{(1+e^u)^2}.
$$

因为 $dx/dt=x$，换元可得

$$
\boxed{g'(t)=\frac{e^t F'(e^t)}{F(e^t)}
=\int_{\mathbb R}K(u)\eta(t+u)\,du.}
$$

核 $K$（Logistic 密度）是对称的非负概率密度：$K(-u)=K(u)$，且它是 $e^u/(1+e^u)$ 的导数，因此积分为一。于是 $0\le g'\le1$。此外 $K$ 在负半轴递增、正半轴递减，$K(0)=1/4$，$K(\pm\infty)=0$，故 $\int_{\mathbb R}|K'(u)|du=1/2$。

改写为 $g'(t)=\int K(v-t)\eta(v)dv$，利用平移差估计与 $|\eta|\le1$，

$$
\begin{aligned}
|g'(t+h)-g'(t)|
&\le\int_{\mathbb R}|K(v-t-h)-K(v-t)|\,dv\\
&\le |h|\int_{\mathbb R}|K'(u)|du
=\frac{|h|}{2}.
\end{aligned}
$$

第二个不等式由微积分基本定理和 Tonelli 定理得到。这个全局 Lipschitz 界不要求 $\eta$ 本身连续或平滑。

## 80.2　对数斜率与正则变化的等价性

称正函数 $F$ 在无穷远正则变化且指数为 $\alpha$，若对每个 $a>0$，

$$
\frac{F(ax)}{F(x)}\longrightarrow a^\alpha\qquad(x\to\infty).
$$

在零处的正则变化则把 $x\to\infty$ 改为 $x\downarrow0$。设 $F$ 在相应端点邻域内为正。对 $\alpha\in\mathbb R$，令 $h=\log a$，这等价于 $g(t+h)-g(t)\to \alpha h$，极限方向分别为 $t\to\infty$ 或 $t\to-\infty$。

**定理 80.1。** 对非零完全 Bernstein 函数，两种方向中任取一种，以下等价：

- $F$ 在相应端点正则变化，指数为 $\alpha$；
- $xF'(x)/F(x)\to\alpha$ 在相应端点成立。

此外，若极限存在，则 $0\le\alpha\le1$。

**证明。** 若 $g'(t)\to\alpha$，对固定 $h$ 由积分 $\int_0^h g'(t+v)dv$（负 $h$ 时按有向积分理解）得到 $g(t+h)-g(t)\to\alpha h$，再指数化。

反之，给定任意固定 $h>0$，由 80.1 的 Lipschitz 界，

$$
\left|g'(t)-\frac{g(t+h)-g(t)}h\right|
\le\frac1h\int_0^h|g'(t)-g'(t+v)|dv
\le h/4.
$$

若正则变化成立，上述差商趋于 $\alpha$，因此 $\limsup|g'(t)-\alpha|\le h/4$。令 $h\downarrow0$，便得斜率极限。因斜率始终在 $[0,1]$ 中，指数只能在同一区间。逆命题依赖对数斜率的一致连续性；一般可微的正则变化函数未必具有相应的对数斜率极限。

## 80.3　相位密度的端点极限

若 $\xi(s)\to\alpha$ 随 $s\to\infty$，则 $\eta(t+u)\to\alpha$ 对每个固定 $u$ 成立（取具有所述普通极限的代表元）；由 $K$ 可积及相位有界，应用支配收敛定理得到 $g'(t)\to\alpha$。若 $\xi(s)\to\alpha$ 随 $s\downarrow0$，同理对应 $t\to-\infty$。由于密度只在几乎处处意义下确定，条件应理解为存在有此普通极限的可测版本（即相应端点的本质极限存在；可在一个零测集上重新定义密度以取得普通极限）。

例如对 $\xi(s)=\mathbf1_{(a,b)}(s)$，$0<a<b<\infty$，指数表示给

$$
F(x)=F(1)\frac{b+1}{a+1}\frac{x+a}{x+b}.
$$

其两端均有有限非零极限，故指数均为零；这与相位在零和无穷均趋于零相符。若取 $\xi(s)=\mathbf1_{(a,\infty)}(s)$，积分等于 $\log((a+x)/(a+1))$，故 $F(x)=F(1)(a+x)/(a+1)$，在无穷端的指数为一，零端为零。该例表明，相位密度在零及无穷远处的取值可以分别决定相应端点的增长指数。

## 80.4　快速振荡相位的平滑反例

正则变化一般不蕴含相位密度具有极限。取

$$
\xi(s)=\frac12+\frac12\sin((\log s)^2)\qquad(s>0).
$$

它连续且在 $[0,1]$ 内，按第七十八章的指数表示，给定任意 $F(1)>0$ 即确定一个非零完全 Bernstein 函数。此相位在两个端点均无极限，也无本质极限：可令 $(\log s)^2$ 分别等于 $\pi/2+2\pi n$ 与 $3\pi/2+2\pi n$，且在这些点的邻域内保持接近相应极值的函数值；邻域具有正 Lebesgue 测度。

然而对数斜率为

$$
g'(t)=\frac12+\frac12\operatorname{Im}\left(
e^{it^2}\int_{\mathbb R}K(u)e^{iu^2}e^{2itu}du\right).
$$

积分中的 $K(u)e^{iu^2}$ 属于 $L^1(\mathbb R)$，由 Riemann–Lebesgue 引理，其在频率 $2t$ 的 Fourier 积分随 $|t|\to\infty$ 趋于零。也可直接证明：先截去 $|u|>R$ 的尾部使其积分任意小，再对有限区间中的光滑振幅作分部积分得到 $O_R(1/|t|)$。所以 $g'(t)\to1/2$ 在两个端点均成立。由定理 80.1，$F$ 在零端和无穷端都以指数 $1/2$ 正则变化，尽管未经平滑的相位没有极限。此例表明，正实轴对数斜率的端点极限不能直接确定负实轴相位密度是否收敛。

## 80.5 习题

<div data-mb-exercise="ch80-ex01">

**习题 80.1（Logistic 核的基本性质）。** 从第七十九章对数导数公式作对数换元，验证 Logistic 核的概率归一化和对称性，并证明 $\int|K'|=1/2$。

</div>

<div data-mb-exercise="ch80-ex02">

**习题 80.2（平移估计与差商误差）。** 通过核的平移差证明 $g'$ 的全局 Lipschitz 界，并用它导出固定正步长的差商误差不超过 $h/4$。

</div>

<div data-mb-exercise="ch80-ex03">

**习题 80.3（正则变化与对数斜率）。** 证明完全 Bernstein 函数在零或无穷处的正则变化与对数斜率极限等价，说明指数范围。

</div>

<div data-mb-exercise="ch80-ex04">

**习题 80.4（区间相位的显式积分）。** 对 $\xi=\mathbf1_{(a,b)}$ 及 $\xi=\mathbf1_{(a,\infty)}$ 分别计算 $F$，并核对两端正则变化指数。

</div>

<div data-mb-exercise="ch80-ex05">

**习题 80.5（振荡相位的反例）。** 对 80.4 的振荡相位证明两个端点均无本质极限，但相应的 $F$ 在两端都具有正则变化指数 $1/2$（可使用 Riemann–Lebesgue 引理，也可使用截尾分部积分）。

</div>

[本章习题解答](SOLUTIONS.md#第八十章)
