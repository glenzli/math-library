# 第二十一章　振子在相空间转一圈，为什么波函数仍会多一个负号

在经典相空间里，简谐振子只是位置与频率组成的向量匀速旋转。波函数看上去复杂得多：某些时刻由振荡积分读出，过了半圈又好像退化成反射。上一章的中点核给了一条可跟踪的路线，把同一段演化拆成剪切、Fourier 变换与缩放，既能验证它怎样转动符号，也能看见相空间图本身记录不下来的整体相位。

## 21.1 先由 Hermite 基定义整个时间轴的演化

取 $D=-i\,\mathrm d/\mathrm dx$、$Xf(x)=xf(x)$，简谐振子是 $H=(D^2+X^2)/2$。对归一化的 Hermite 基 $h_n$，有 $Hh_n=(n+\tfrac12)h_n$。具体地，$h_n$ 是 $H_n(x)e^{-x^2/2}$ 的归一化，其中 $H_n(x)=(-1)^n e^{x^2}\frac{\mathrm d^n}{\mathrm dx^n}e^{-x^2}$。在 $e^{-x^2}$ 的积分里分部积分 $n$ 次，得到多项式的正交性及平方范数 $2^nn!\sqrt\pi$；由 Hermite 方程 $H_n''-2xH_n'+2nH_n=0$ 代回振子即可得本征值。为看完备性，若 $f\in L^2$ 对所有 $h_n$ 正交，则整函数 $\int f(x)e^{-x^2/2}e^{zx}\,\mathrm dx$ 的每个 Taylor 系数都为零（$H_n$ 的最高项是 $2^nx^n$）。在虚轴上用 Fourier 唯一性得 $f=0$。Fourier 归一化沿用[上一章](20_weyl_wigner_and_linear_symplectic_covariance.md)。对 $f\in L^2$ 定义
$$
 U(t)f=\sum_{n=0}^\infty e^{-it(n+1/2)}
               \langle f,h_n\rangle h_n .
 \tag{21.1}
$$
基的完备性与系数乘子模为一，给出酉性和 $U(t+t')=U(t)U(t')$。对给定 $f$，有限模态和在 $L^2$ 中逼近且尾项范数不随 $t$ 增大，故 $U$ 强连续。这里不用先在有奇性的核里处理 $t=0$：时间演化已由无奇性的谱式定义。

## 21.2 从一个复高斯同时检验整套 Mehler 核

**定理 21.1（振荡形式的 Mehler 核）。** 若 $0<t<\pi$，则对 Schwartz 函数 $f$，
$$
 U(t)f(x)=
 \frac{e^{-i\pi/4}}{\sqrt{2\pi\sin t}}
 \int_{\mathbb R}
    \exp\!\left(\frac{i[(x^2+y^2)\cos t-2xy]}{2\sin t}\right) f(y)\,\mathrm dy .
 \tag{21.2}
$$
在这个区间，相位前因子选定为 $e^{-i\pi/4}$，不能自行按绝对值省去。

**证明。** 记 $s=\sin t>0$、$b=\cot t$。右边的算子恰写成
$$
 e^{-i\pi/4}C_b V_s\mathcal F C_b ,
 \tag{21.3}
$$
所以有酉延拓。令 $F_z(y)=e^{-y^2/2+2yz-z^2}$：这是物理学约定的 Hermite 多项式乘 $e^{-y^2/2}$ 的生成函数，生成式见 [NIST 的 Hermite 生成函数](https://dlmf.nist.gov/18.12.E15)。把它代入右端，关于 $y$ 的高斯二次系数是 $A=1-i\cot t$，线性系数为 $2z-ix/s$。由于 $\operatorname{Re}A=1$，可使用从正实轴延拓的高斯公式
$$
 \int e^{-Ay^2/2+By}\,\mathrm dy
       =\sqrt{2\pi}\,A^{-1/2}e^{B^2/(2A)}.
$$
用 $1/A=is e^{-it}$ 展开平方项，连同核中外部的指数，输出指数成为 $-x^2/2+2xz e^{-it}-z^2 e^{-2it}$；由 $A=e^{i(t-\pi/2)}/s$ 及 $0<t<\pi$ 的根号支，前因子是 $e^{-it/2}$。故整个输出为 $e^{-it/2}F_{z e^{-it}}(x)$。

在 $z=0$ 逐阶微分（紧参数范围内可由高斯主导，亦可在 $L^2$ 中微分），逐个得到 $h_n$ 的乘子 $e^{-it(n+1/2)}$。两算子在完备基上相同，因而在 $L^2$ 中相等。Schwartz 输入的积分式在每个 $x$ 连续，选这一代表即得 (21.2)。$\square$

## 21.3 精确的旋转共轭与图外的相位

按照 (21.3)，相空间矩阵由[上一章](20_weyl_wigner_and_linear_symplectic_covariance.md)的 (20.5) 相乘：
$$
 S_b D_s J S_b=
 \begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}=:R_t.
 \tag{21.4}
$$
这是经典振子的 Hamilton 方程 $\dot x=\xi,\ \dot\xi=-x$ 的流。对 Schwartz 符号，(20.6) 因而给出精确等式
$$
 U(t)^*\operatorname{Op}^{w}(a)U(t)
                 =\operatorname{Op}^{w}(a\circ R_t),\qquad
 W(U(t)f,U(t)g)=W(f,g)\circ R_{-t}
 \tag{21.5}
$$
（初始先对 Schwartz 函数）。对任意实 $t$，将它拆成有限个长度小于 $\pi$ 的同向步；负步由正步取逆，复合用群律和旋转矩阵的乘法即可。各因子保持 Schwartz 类，所以这些 Wigner 算式在所述函数类内有意义。这是二次 Hamilton 量下的精确 Egorov 关系，不需要把高阶余项估成小量，也不说明一般的非二次演化能照样精确。

$t=\pi$ 时核式的 $\sin t$ 变为零，但谱式没有奇点。由 Hermite 奇偶性，$U(\pi)f(x)=e^{-i\pi/2}f(-x)$；由 (21.1)，$U(2\pi)=-I$。相空间矩阵 $R_{2\pi}$ 恰为恒等，Wigner 函数也回到原来，因为共同相位在两份波函数中抵消。这说明若要把几段演化相拼后比较波函数，整体相位不能只靠相空间轨迹推断。

## 习题

<div data-mb-exercise="ch21-ex01">

**21.1　四次真的回到原样吗。** 从核式算 $U(\pi/2)$，和 Fourier 变换比较。由此数出四次和八次复合的整体算子。

</div>

<div data-mb-exercise="ch21-ex02">

**21.2　旋转斜椭圆后，位置方差会变多少。** 对归一化 $f_\kappa(x)=(\kappa/\pi)^{1/4}e^{-\kappa x^2/2}$，其中 $\kappa>0$，用 Wigner 图求 $U(t)f_\kappa$ 的位置二阶矩。说明 $\kappa=1$ 时为什么与 $t$ 无关。

</div>

<div data-mb-exercise="ch21-ex03">

**21.3　一个平移过的高斯往哪里走。** 设初值 $f(x)=e^{i\eta x}h_0(x-b)$，其中 $h_0$ 是上一章习题 20.1 的高斯。找出演化后 Wigner 图的中心与形状。它们能否决定输出波函数的整体相位？

</div>

<div data-mb-exercise="ch21-ex04">

**21.4　只依赖位置的乘子转成什么。** 对 Schwartz 函数 $\varphi:\mathbb R\to\mathbb C$，不用把 $\varphi(x)$ 当作二维 Schwartz 符号，直接证明 $U(\pi/2)^*\varphi(X)U(\pi/2)=\varphi(D)$。说明这里右边是什么意思。

</div>

<div data-mb-exercise="ch21-ex05">

**21.5　从谱式过焦点。** 证明当 $t\uparrow\pi$ 时，(21.2) 所定义的算子在 $L^2$ 意义下强趋于 $e^{-i\pi/2} f(-x)$。不能把 $\sin t=0$ 直接放进积分核；给出不用积分核的正当极限论证。

</div>
