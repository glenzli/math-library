# 第一百零五章　加权 Hardy 不等式与临界对数权

本章研究含奇异权的加权 Hardy 不等式。通过加权 Hölder 不等式及截断分部积分，确定非临界权指数下的最佳常数及其不可达性；在临界权指数下，通过对数变量代换得到含对数权的估计。端点条件在两类不等式中有不同作用。

## 105.1　加权端点估计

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
当 $x\downarrow0$。此估计以局部导数能量控制端点项；仅有点态上界 $f=O(x^{\beta/p})$ 不足以保证边界项趋于零。

## 105.2　加权 Hardy 不等式及最佳常数

**定理。** 在第105.1节的条件下，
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
当 $p>1$ 时，复合函数 $|f|^p$ 绝对连续（$f$ 有界、函数 $v\mapsto|v|^p$ 在有界区间上为 $C^1$）；以下将 $|f|^{p-2}f$ 在 $f=0$ 处定义为零。保留端点误差 $r_\epsilon=\epsilon^{-\beta}|f(\epsilon)|^p\to0$，丢弃非正右端点项，并由 Hölder 得
$$
\beta A_\epsilon\le r_\epsilon+pA_\epsilon^{(p-1)/p}E^{1/p}.
$$
所用权因子的分解为
$$
x^{-\beta}=x^{(-\beta-1)(p-1)/p}x^{\alpha/p}
$$
因为 $\alpha=p-1-\beta$。截断积分避免了对尚未证明有限的积分直接应用 Hölder 不等式。为看出 $A_\epsilon$ 一致有界，可在 $A_\epsilon\ge1$ 时除以 $A_\epsilon^{(p-1)/p}$，得 $\beta A_\epsilon^{1/p}\le r_\epsilon+pE^{1/p}$；而 $A_\epsilon<1$ 时显然有界。故由单调收敛 $A=\int_0^L x^{-\beta-1}|f|^p<\infty$。令 $\epsilon\downarrow0$，有 $\beta A\le pA^{(p-1)/p}E^{1/p}$，若 $A>0$ 除后取 $p$ 次方即证。

为了证明最佳常数，令 $f_\delta(x)=x^{\beta/p+\delta}$，$\delta>0$。它绝对连续且零端点满足条件，并且
$$
A=\int_0^L x^{p\delta-1}dx=\frac{L^{p\delta}}{p\delta},
\qquad E=(\beta/p+\delta)^p A.
$$
因此 $A/E\to(p/\beta)^p$ 当 $\delta\downarrow0$，任何更小常数都不可能统一成立。

若非零函数取等，$A,E>0$，上述各步不等式均须取等。事实上取极限后仍保留 $-L^{-\beta}|f(L)|^p$，故 $f(L)=0$；Hölder 等号使 $|f'|=C |f|/x$ 几乎处处，符号估计取等使 $ff'\ge0$ 几乎处处。由 $(|f|^p)'=p|f|^{p-2}ff'\ge0$，$|f|^p$ 非减，和 $f(L)=0$ 一起得到 $f=0$，矛盾。因此最佳常数并非由任何非零函数实际取得。证毕。

## 105.3　无权 Hardy 算子与边界反例

当 $\alpha=0$ 时，不等式为
$$
\left\|\frac f x\right\|_{L^p(0,L)}\le\frac p{p-1}\|f'\|_{L^p(0,L)}.
$$
特别地，$p=2$ 时的平方范数估计中系数为 $4$。令 $f(x)=\int_0^x g(t)dt$，得到 Hardy 平均算子 $Hg(x)=x^{-1}\int_0^x g(t)dt$ 的 $L^p$ 范数恰为 $p/(p-1)$：上界由本章，锐性由上节 $f_\delta$ 的导数。对于 $g\in L^p(0,L)$，它也属于 $L^1$，所以原函数绝对连续，假设满足。

若将 $p>1$ 换成 $p=1$，不存在有限的统一常数。取 $g=1_{(0,\epsilon)}$、$f=\min(x,\epsilon)$（$0<\epsilon<L$），则 $\int g=\epsilon$ 而
$$
\int_0^L \frac{f(x)}x dx=\epsilon+\epsilon\log(L/\epsilon).
$$
比值趋于无穷。另一方面在 $p>1$ 时若省略 $f(0)=0$，常数函数 $f=1$ 的导数能量为零，但无权奇性积分发散。故 $p>1$ 与零端点条件均不可直接省略。

因为 105.2 的常数与 $L$ 无关，将任意 $f$ 在正半轴的有限区间上应用无权式，令 $L\uparrow\infty$，就得到同样常数的半轴 Hardy 式（$f$ 局部绝对连续、$f(0)=0$、导数能量有限）。这一步只需单调收敛。

## 105.4　临界及超临界权指数的反例

若 $\alpha=p-1$，则 $\beta=0$，105.2 的公式不能直接延续到此处。实际上使用临界权 $x^{p-1}$ 后，原估计所要求的左端是 $\int_0^L |f|^p dx/x$。取 $f_\delta(x)=x^\delta$，$\delta>0$，则它绝对连续且 $f_\delta(0)=0$，
$$
\frac{\int_0^L |f_\delta|^p\,dx/x}{\int_0^L x^{p-1}|f_\delta'|^pdx}=\delta^{-p}\to\infty.
$$
故不存在有限统一常数。若 $\alpha>p-1$ 同样不存在原来的带零端点 Hardy 界：取 $f_\delta(x)=x^\delta$，能量两端均有限，且其比值仍恰为 $\delta^{-p}$，因为共同幂指数为 $\alpha-p+p\delta>-1$。这说明非临界公式中的指数限制不能扩张为所有实 $\alpha$。

## 105.5　临界对数 Hardy 不等式

对于临界权指数 $\alpha=p-1$，改为固定右端点 $f(L)=0$。设 $f$ 在 $(0,L]$ 的每个紧子区间上绝对连续（允许包含右端点），且 $\int_0^L x^{p-1}|f'|^pdx<\infty$。不要求 $f$ 在 $0$ 有零值或有限极限。令 $y=\log(L/x)$、$g(y)=f(Le^{-y})$，则 $g(0)=0$，局部绝对连续，$g'(y)=-x f'(x)$。因此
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
注意因子 $\log(L/x)$ 在固定端点 $x=L$ 趋于零，在 $x\downarrow0$ 时趋于无穷；整个分母 $x[\log(L/x)]^p$ 在两个端点均趋于零。右端点条件通过换元对应于 $g(0)=0$。不能将这一条和 105.4 中固定左端点的失败结论混淆。

为证明最佳常数，在半轴取 $g_\delta(y)=y^{a}$（$0\le y\le1$）、$g_\delta(y)=1$（$y\ge1$），其中 $a=1-1/p+\delta$、$\delta>0$，连续拼接且局部绝对连续。其能量 $a^p/(p\delta)$，Hardy 左侧积分 $1/(p\delta)+1/(p-1)$，比值随 $\delta\downarrow0$ 趋于 $(p/(p-1))^p$。经对数换元得到上述临界权类中的锐常数。以上最佳常数对应于本节固定右端点的函数类。

## 105.6　习题

<div data-mb-exercise="ch105-ex01">

**习题 105.1（加权端点估计）。** 由加权 Hölder 推出端点小量 $x^{-\beta}|f(x)|^p\to0$，解释 $\alpha<p-1$ 在积分中的作用。

</div>
<div data-mb-exercise="ch105-ex02">

**习题 105.2（截断 Hardy 不等式）。** 在截断区间上严格推导加权 Hardy 式，先证明奇性积分有限，再取极限给精确常数。

</div>
<div data-mb-exercise="ch105-ex03">

**习题 105.3（最佳常数与不可达性）。** 用幂函数族证明常数最佳，并由取等条件证明非零函数不能达到该常数。

</div>
<div data-mb-exercise="ch105-ex04">

**习题 105.4（无权范数及临界反例）。** 推出无权 Hardy 平均算子的最佳 $L^p$ 范数，给 $p=1$ 的反例及 $\alpha\ge p-1$ 时原加权式的反例。

</div>
<div data-mb-exercise="ch105-ex05">

**习题 105.5（临界对数权）。** 用对数坐标推导固定右端点的临界对数 Hardy，验证半轴截断幂函数族的能量及最佳常数。

</div>

[本章习题解答](SOLUTIONS.md#第一百零五章)
