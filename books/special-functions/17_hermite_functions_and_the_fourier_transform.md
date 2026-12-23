# 第十七章　Hermite 函数：振子本征基与 Fourier 对角化

在全直线上，偶函数和奇函数可以分别用半直线的变化来表示。高斯权重特别适合这样做：以 $y=x^2$ 换元以后，偶、奇两部分化成上一章两个不同参数的 Laguerre 空间。同时，乘上半个高斯因子后，这组多项式不只给出展开坐标，还把谐振子的二阶微分算子和 Fourier 变换一起化成对角形式。本章从高斯函数出发，每升一阶用一次同一个一阶算子，并跟踪这一步怎样改变微分能量和 Fourier 相位。

## 17.1 从高斯函数逐步生成

定义 Hermite 多项式与归一化 Hermite 函数
$$
H_n(x)=(-1)^n e^{x^2}\frac{d^n}{dx^n}e^{-x^2},\qquad
h_n(x)=\frac{e^{-x^2/2}H_n(x)}{\pi^{1/4}\sqrt{2^n n!}} .
$$
这里采用最高项为 $2^n x^n$ 的 Hermite 约定。在 Schwartz 函数上令
$$
a=\frac{x+\partial_x}{\sqrt 2},\qquad
a^*=\frac{x-\partial_x}{\sqrt 2},\qquad
\mathcal A=-\partial_x^2+x^2 .
$$
乘 $x$ 与求导满足 $\partial_x x-x\partial_x=1$。分部积分说明两一阶算子互为形式伴随，并有 $[a,a^*]=I$ 及 $\mathcal A=2a^*a+I$。

**定理 17.1（升降与正交归一）。** $h_0=\pi^{-1/4}e^{-x^2/2}$，且
$$
a^*h_n=\sqrt{n+1}\,h_{n+1},\qquad ah_n=\sqrt n\,h_{n-1},\qquad
\mathcal A h_n=(2n+1)h_n .
$$
第二式在 $n=0$ 表示 $ah_0=0$。这些函数正交归一。

**证明。** 由 Rodrigues 定义直接求导给 $H_{n+1}=2xH_n-H_n'$。这既归纳证明最高项系数 $2^n$、奇偶性与 $n$ 一致，也给 $a^*h_n=\sqrt{n+1}h_{n+1}$。直接微分高斯给 $ah_0=0$；因 $[a,a^*]=I$，归纳得 $a(a^*)^n h_0=n(a^*)^{n-1}h_0$，除归一化系数得下降式。于是 $\mathcal A=2a^*a+I$ 给本征方程。不同本征值的函数正交，因为 $\mathcal A$ 在此函数类上对称。高斯积分给 $\|h_0\|_2=1$，伴随关系给 $\|a^*h_n\|_2^2=\langle h_n,aa^*h_n\rangle=(n+1)\|h_n\|_2^2$，故全部已归一。

## 17.2 偶、奇两部分接上半直线

**定理 17.2（两种 Laguerre 参数与完备性）。** 两组多项式之间有
$$
H_{2n}(x)=(-1)^n 2^{2n}n! L_n^{-1/2}(x^2),\qquad
H_{2n+1}(x)=(-1)^n 2^{2n+1}n! x L_n^{1/2}(x^2).
$$
因此 $\{h_n:n\ge0\}$ 是 $L^2(\mathbb R)$ 的正交归一基。

**证明。** 由前一定理，$H_n$ 在权重 $e^{-x^2}$ 下彼此正交，且次数逐次增加且最高项非零，故与任意低次多项式正交。把偶多项式 $H_{2n}(x)$ 写成 $P_n(x^2)$。与低次偶幂的正交性在换元 $y=x^2$ 后，恰是 $P_n$ 在 $y^{-1/2}e^{-y}$ 权重下与低次多项式正交。类似地，写 $H_{2n+1}(x)=xQ_n(x^2)$，与低次奇幂的正交性在同一换元下给 $y^{1/2}e^{-y}$ 权重。分别比较最高项与[第十六章](16_laguerre_weighted_polynomials_and_completeness.md)中 Laguerre 的最高项，得到两式。

再把任意加权函数分成偶、奇部分。偶部分可写成 $P(x^2)$，奇部分可写成 $xQ(x^2)$，后式在 $x=0$ 处的取值不影响积分。全线加权范数分别等于 $P,Q$ 在上述两个半线权重下的范数（两个半轴的系数 $2$ 正好消掉换元因子 $1/2$）。由第十六章的完备性，两部分分别由相应 Laguerre 系列逼近。最后乘 $e^{-x^2/2}$ 是从 $L^2(e^{-x^2}dx)$ 到普通 $L^2(dx)$ 的等距满射，故得到 Hermite 函数全基。

## 17.3 Fourier 相位与封闭振子算子

**推论 17.3（同一组基对角化 Fourier 变换）。** 取酉约定 $(\mathcal F f)(\xi)=(2\pi)^{-1/2}\int_{\mathbb R} f(x)e^{-ix\xi}\,dx$，则 $\mathcal F h_n=(-i)^nh_n$。

**证明。** 对 Schwartz 函数有 $\mathcal F(xf)=i\partial_\xi\mathcal Ff$、$\mathcal F(\partial_xf)=i\xi\mathcal Ff$，故 $\mathcal F a^*=-i a^*\mathcal F$。由 $h_0'+x h_0=0$ 可得其 Fourier 变换也满足同一个高斯方程；在零频用高斯积分计算常数，得 $\mathcal Fh_0=h_0$。逐阶使用升算子即得。

对振子本身，可以在这组基上指定闭算子：当且仅当 $\sum_n(2n+1)^2|\langle f,h_n\rangle|^2<\infty$ 才让 $\mathcal A f$ 有 $L^2$ 含义，输出的第 $n$ 项系数为 $(2n+1)\langle f,h_n\rangle$（约定内积第一变量线性）。这在 $\ell^2$ 中是实对角乘法。用有限支撑序列测试伴随，得到伴随的同一定义域和同样作用，所以自伴。有限线性组合在图范数下稠密，因为尾部权重可和；而 Schwartz 函数上的原表达式由分部积分给同样系数。因此该闭算子正是 Schwartz 类上振子算子的闭包，而非任意改动边界后的新问题。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 用一次、两次升算子求 $h_1,h_2$，再核对 $ah_2=\sqrt2\,h_1$。

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 用第十六章的 $L_2^{-1/2}$ 算出 $H_4$，并用半直线积分核对未归一化的范数 $\int_{\mathbb R} H_4(x)^2 e^{-x^2}\,dx$。

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 求 $f=h_0+2h_1-h_2$ 的 Fourier 变换和二次 Fourier 变换，核对后者等于 $f(-x)$。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 从升降式得出 $x h_n$ 在 Hermite 基上的展开，并求 $\int x^2|h_n(x)|^2dx$。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 对任意 Schwartz 函数 $f$ 证明 $\int(|f'|^2+x^2|f|^2)\,dx\ge\|f\|_2^2$，给出等号的全部情形。

</div>
