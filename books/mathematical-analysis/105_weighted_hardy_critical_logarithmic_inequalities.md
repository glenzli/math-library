# 第一百零五章 加权 Hardy 不等式与临界对数权

上一章的 Poincaré 型不等式使用导数能量控制整个区间的平方振幅。若要控制函数靠近零点时的振幅，就会遇到 $1/x$ 一类奇性权重。本章用积分分部与 Hölder 不等式建立一般 $p$ 次加权 Hardy 界，准确确定最佳常数及其适用的权指数范围；然后通过对数坐标得到临界指数上的一种替代估计。尤其要区分端点条件，因为权的奇性会使形式一样的积分在不同端点条件下表现完全不同。

## 105.1 加权端点小量

固定 $L>0$、$p>1$ 和 $\alpha<p-1$。令 $\beta=p-1-\alpha>0$，并假设 $f:[0,L]\to\mathbb R$ 绝对连续、$f(0)=0$、$E=\int_0^L x^\alpha|f'(x)|^pdx<\infty$。使用加权 Hölder，
$$
\begin{aligned}
|f(x)|
&=\left|\int_0^x f'(t)dt\right|\\
&\le\left(\int_0^x t^\alpha|f'|^pdt\right)^{1/p}
\left(\int_0^x t^{-\alpha/(p-1)}dt\right)^{(p-1)/p}\\
&=\left(\frac{p-1}{\beta}\right)^{(p-1)/p}
x^{\beta/p}\left(\int_0^x t^\alpha|f'|^pdt\right)^{1/p}.
\end{aligned}
$$
积分有限的必要条件正是 $\alpha<p-1$。所以
$$
x^{-\beta}|f(x)|^p\le
\left(\frac{p-1}{\beta}\right)^{p-1}\int_0^x t^\alpha|f'(t)|^pdt\to0
$$
当 $x\downarrow0$。这是一阶导数的局部能量控制端点边界项的加权版本；粗略的点态上界 $f=O(x^{\beta/p})$ 还不足以单独证明边界项为零，所以这里保留局部积分趋零这一信息。

## 105.2 加权 Hardy 的锐不等式

**定理。** 在上述条件下，
$$
\boxed{
\int_0^L x^{\alpha-p}|f(x)|^pdx\le
\left(\frac{p}{p-1-\alpha}\right)^p\int_0^L x^\alpha |f'(x)|^pdx.
}
$$
常数最佳。非零且满足假设的函数不能取等。

证明：令 $A_\epsilon=\int_\epsilon^L x^{-\beta-1}|f|^pdx$。利用 $d(x^{-\beta})/dx=-\beta x^{-\beta-1}$ 分部积分，
$$
\beta A_\epsilon
=-L^{-\beta}|f(L)|^p+\epsilon^{-\beta}|f(\epsilon)|^p
+p\int_\epsilon^L x^{-\beta}|f|^{p-2}f f'\,dx.
$$
实函数 $|f|^p$ 在 $p>1$ 时为绝对连续复合（$f$ 有界、幂函数在有界区间上 $C^1$）。保留端点误差 $r_\epsilon=\epsilon^{-\beta}|f(\epsilon)|^p\to0$，丢弃非正右端点项，并由 Hölder 得
$$
\beta A_\epsilon\le r_\epsilon+pA_\epsilon^{(p-1)/p}E^{1/p}.
$$
这里权因子核对为
$$
x^{-\beta}=x^{(-\beta-1)(p-1)/p}x^{\alpha/p}
$$
因为 $\alpha=p-1-\beta$。这避免了在尚不知道奇性积分 $A$ 有限时就直接在整个区间使用 Hölder。为看出 $A_\epsilon$ 一致有界，可在 $A_\epsilon\ge1$ 时除以 $A_\epsilon^{(p-1)/p}$，得 $\beta A_\epsilon^{1/p}\le r_\epsilon+pE^{1/p}$；其余 $A_\epsilon<1$ 本已受控。故由单调收敛 $A=\int_0^L x^{-\beta-1}|f|^p<\infty$。令 $\epsilon\downarrow0$，有 $\beta A\le pA^{(p-1)/p}E^{1/p}$，若 $A>0$ 除后取 $p$ 次方即证。

为了证明最佳常数，令 $f_\delta(x)=x^{\beta/p+\delta}$，$\delta>0$。它绝对连续且零端点满足条件，并且
$$
A=\int_0^L x^{p\delta-1}dx=\frac{L^{p\delta}}{p\delta},
\qquad E=(\beta/p+\delta)^p A.
$$
因此 $A/E\to(p/\beta)^p$ 当 $\delta\downarrow0$，任何更小常数都不可能统一成立。

若非零函数取等，$A,E>0$，上面的分部积分和 Hölder 中的所有不等式都必须成为等号。事实上取极限后仍保留 $-L^{-\beta}|f(L)|^p$，故 $f(L)=0$；Hölder 等号使 $|f'|=C |f|/x$ 几乎处处，符号估计取等使 $ff'\ge0$ 几乎处处。由 $(|f|^p)'=p|f|^{p-2}ff'\ge0$，$|f|^p$ 非减，和 $f(L)=0$ 一起得到 $f=0$，矛盾。因此最佳常数并非由任何非零函数实际取得。证毕。

## 105.3 无权情形与两个边界例子

当 $\alpha=0$ 时，不等式为
$$
\left\|\frac f x\right\|_{L^p(0,L)}\le\frac p{p-1}\|f'\|_{L^p(0,L)}.
$$
尤其 $p=2$ 时平方系数为 $4$。写 $f(x)=\int_0^x g(t)dt$，得到 Hardy 平均算子 $Hg(x)=x^{-1}\int_0^x g(t)dt$ 的 $L^p$ 范数恰为 $p/(p-1)$：上界由本章，锐性由上节 $f_\delta$ 的导数。对于 $g\in L^p(0,L)$，它也属于 $L^1$，所以原函数绝对连续，假设满足。

若将 $p>1$ 换成 $p=1$，不能仍有有限常数。取 $g=1_{(0,\epsilon)}$、$f=\min(x,\epsilon)$（$0<\epsilon<L$），则 $\int g=\epsilon$ 而
$$
\int_0^L \frac{f(x)}x dx=\epsilon+\epsilon\log(L/\epsilon).
$$
比值趋于无穷。另一方面在 $p>1$ 时若省略 $f(0)=0$，常数函数 $f=1$ 的导数能量为零，但无权奇性积分发散。故两个条件都不是装饰性假设。

因为 105.2 的常数与 $L$ 无关，将任意 $f$ 在正半轴的有限区间上应用无权式，令 $L\uparrow\infty$，就得到同样常数的半轴 Hardy 式（$f$ 局部绝对连续、$f(0)=0$、导数能量有限）。这一步只需单调收敛。

## 105.4 临界指数为什么失败

若 $\alpha=p-1$，则 $\beta=0$，105.2 的公式不能直接延续到此处。实际上使用临界权 $x^{p-1}$ 后，原估计所要求的左端是 $\int_0^L |f|^p dx/x$。取 $f_\delta(x)=x^\delta$，$\delta>0$，则它绝对连续且 $f_\delta(0)=0$，
$$
\frac{\int_0^L |f_\delta|^p\,dx/x}{\int_0^L x^{p-1}|f_\delta'|^pdx}=\delta^{-p}\to\infty.
$$
故不存在有限统一常数。若 $\alpha>p-1$ 同样不存在原来的带零端点 Hardy 界：取 $f_\delta(x)=x^\delta$，能量两端均有限，且其比值仍恰为 $\delta^{-p}$，因为共同幂指数为 $\alpha-p+p\delta>-1$。这说明非临界公式中的指数限制不能扩张为所有实 $\alpha$。

## 105.5 对数变量与另一种临界估计

在临界权 $\alpha=p-1$ 上，改为固定右端点 $f(L)=0$。设 $f$ 在 $(0,L]$ 的每个内紧区间局部绝对连续（含右端点），且 $\int_0^L x^{p-1}|f'|^pdx<\infty$。不要求 $f$ 在 $0$ 有零值或有限极限。令 $y=\log(L/x)$、$g(y)=f(Le^{-y})$，则 $g(0)=0$，局部绝对连续，$g'(y)=-x f'(x)$。因此
$$
\int_0^\infty |g'(y)|^pdy=\int_0^L x^{p-1}|f'(x)|^pdx.
$$
在 $y$ 半轴上应用无权 Hardy 式并换元，就得到
$$
\boxed{
\int_0^L\frac{|f(x)|^p}{x[\log(L/x)]^p}dx
\le\left(\frac p{p-1}\right)^p\int_0^L x^{p-1}|f'(x)|^pdx .
}
$$
注意左端的对数分母在固定端点 $x=L$ 趋零，在 $x\downarrow0$ 趋无穷；正是右端点条件对应于 $g(0)=0$。不能将这一条和 105.4 中固定左端点的失败结论混淆。

验证锐性：在半轴取 $g_\delta(y)=y^{a}$（$0\le y\le1$）、$g_\delta(y)=1$（$y\ge1$），其中 $a=1-1/p+\delta$、$\delta>0$，连续拼接且局部绝对连续。其能量 $a^p/(p\delta)$，Hardy 左侧积分 $1/(p\delta)+1/(p-1)$，比值随 $\delta\downarrow0$ 趋于 $(p/(p-1))^p$。经对数换元得到上述临界权类中的锐常数。本章用明确函数类和换元证明了一种临界对数 Hardy 不等式，而不是声称它覆盖所有可能的临界端点约束。

## 习题

<div data-mb-exercise="ch105-ex01">

由加权 Hölder 推出端点小量 $x^{-\beta}|f(x)|^p\to0$，解释 $\alpha<p-1$ 在积分中的作用。

</div>
<div data-mb-exercise="ch105-ex02">

在截断区间上严格推导加权 Hardy 式，先证明奇性积分有限，再取极限给精确常数。

</div>
<div data-mb-exercise="ch105-ex03">

用幂函数族证明常数最佳，并由取等条件证明非零函数不能达到该常数。

</div>
<div data-mb-exercise="ch105-ex04">

推出无权 Hardy 平均算子的最佳 $L^p$ 范数，给 $p=1$ 的反例及 $\alpha\ge p-1$ 时原加权式的反例。

</div>
<div data-mb-exercise="ch105-ex05">

用对数坐标推导固定右端点的临界对数 Hardy，验证半轴截断幂函数族的能量与误差及常数锐性。

</div>

[本章习题解答](SOLUTIONS.md#第一百零五章)
