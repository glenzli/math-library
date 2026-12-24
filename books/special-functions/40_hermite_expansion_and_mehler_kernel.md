# 第四十章　Hermite 展开与 Mehler 核

Hermite 函数把谐振子化成了一个对角算子，但知道每个基向量如何变化，不等于已经知道任意输入在某一点怎样被平滑。本章从两份相关的 Gaussian 变量出发，构造一个自然的积分算子。它依次对 Hermite 模式乘上 $1,r,r^2,\ldots$，又可以完全写成一个正的积分核。把这两种表达合在一起，就得到 Mehler 公式；同时可以精确看出什么时候级数收敛到一个平方可积的核。

## 40.1 从两套 Hermite 记号接到标准 Gaussian

令 $\gamma(dx)=(2\pi)^{-1/2}e^{-x^2/2}\,dx$，定义概率论约定的 Hermite 多项式

$$
\mathrm{He}_n(x)=(-1)^n e^{x^2/2}\frac{d^n}{dx^n}e^{-x^2/2},
\qquad e_n(x)=\frac{\mathrm{He}_n(x)}{\sqrt{n!}} .
$$

与 [第十七章](17_hermite_functions_and_the_fourier_transform.md) 的物理学约定相比，$\mathrm{He}_n(x)=2^{-n/2}H_n(x/\sqrt2)$。用 $x/\sqrt2$ 作换元，其正交完备性给出 $\{e_n\}$ 是 $L^2(\gamma)$ 的正交归一基。Rodrigues 公式也立即给出生成函数：对平移概率密度作 Taylor 展开，

$$
e^{t x-t^2/2}=\sum_{n\ge0}\mathrm{He}_n(x)\frac{t^n}{n!}.
$$

这里的 $e_n$ 是多项式；第十七章中的 $h_n$ 是乘上 Gaussian 因子以后位于普通 $L^2(dx)$ 中的函数。两个空间都将用到，不能省掉缩放或权重。

## 40.2 相关 Gaussian 的核

给定 $|r|<1$，对 $Z\sim\gamma$ 定义 $T_r f(x)=\mathbb E f(rx+\sqrt{1-r^2}Z)$。条件 Gaussian 密度除以 $\gamma$ 的密度，得到对称核

$$
K_r(x,y)=\frac{1}{\sqrt{1-r^2}}
  \exp\!\left(\frac{2rxy-r^2(x^2+y^2)}{2(1-r^2)}\right),
\qquad T_r f(x)=\int K_r(x,y)f(y)\,d\gamma(y).
$$

它为正且每行积分为一。由对称性每列也是一，因而 $\gamma$ 不变，Jensen 不等式给 $\|T_r f\|_{L^2(\gamma)}\le\|f\|_{L^2(\gamma)}$。Gaussian 的指数矩则给出

$$
T_r(e^{t\,\cdot-t^2/2})(x)=e^{rtx-(rt)^2/2}.
$$

比较 $t$ 的幂系数（在 $t$ 的有界集上有可积的 Gaussian 支配），得 $T_r e_n=r^n e_n$。因此“一个噪声步”不仅平滑函数，而且按阶数先压低高阶的 Hermite 模式。

## 40.3 Mehler 展开的两种收敛

首先 $K_r$ 在 $L^2(\gamma\otimes\gamma)$ 内：将 $K_r^2$ 乘上两个标准 Gaussian 密度，取坐标 $u=(x+y)/\sqrt2,\ v=(x-y)/\sqrt2$，指数化为

$$
-\frac{1-r}{2(1+r)}u^2-\frac{1+r}{2(1-r)}v^2 .
$$

两个精度参数的乘积为一，积分给 $\|K_r\|_2^2=1/(1-r^2)$。而在正交基 $e_m(x)e_n(y)$ 上，系数由 $T_r e_n=r^n e_n$ 给出，只有 $m=n$ 的系数非零。因此

$$
K_r(x,y)=\sum_{n\ge0}r^n e_n(x)e_n(y)
$$

首先在 $L^2(\gamma\otimes\gamma)$ 意义下成立。

对 $0<r<1$，设 $q=\sqrt r$。从两次独立 Gaussian 过渡直接得到 $T_qT_q=T_r$，且合成的核对每对 $x,y$ 都是 $K_r(x,y)$（也可在核表达式中完成一个平方）。对每个固定 $x$，$K_q(x,\cdot)$ 单独属于 $L^2(\gamma)$；其第 $n$ 个系数为 $q^n e_n(x)$。由对称性和 Parseval，对两行求内积，便得到上述级数对每对 $x,y$ 都成立。Cauchy–Schwarz 保证级数绝对收敛。$r=0$ 核恒为一；$r<0$ 时由 $K_r(x,y)=K_{|r|}(-x,y)$ 及 Hermite 的奇偶性得到同样结论。

## 40.4 习题

<div data-mb-exercise="ch40-ex01">

**1. 前几个模式。** 从生成函数求 $\mathrm{He}_0,\ldots,\mathrm{He}_3$，用标准 Gaussian 的前六个矩核对 $e_1,e_3$ 的范数和它们的内积。

</div>

<div data-mb-exercise="ch40-ex02">

**2. 两步仍是一步。** 不使用 Hermite 展开，仅用独立 Gaussian 线性组合证明 $T_rT_s=T_{rs}$（$|r|,|s|<1$）。

</div>

<div data-mb-exercise="ch40-ex03">

**3. 核的平方范数。** 由核的合成与对称性证明 $\int K_r(x,y)^2\,d\gamma(y)=K_{r^2}(x,x)$，再把对角线积分，核对 $\|K_r\|_2^2=1/(1-r^2)$。

</div>

<div data-mb-exercise="ch40-ex04">

**4. 两种方式作用到三次函数。** 求 $T_r(y^3+2y)(x)$，分别用 Gaussian 矩和 Hermite 模式计算。

</div>

<div data-mb-exercise="ch40-ex05">

**5. 紧集上的收敛速度。** 固定 $|r|<R<1$。用 $K_R(x,x)$ 与 $K_R(y,y)$ 控制 Mehler 级数在 $n>N$ 的绝对尾和，推出在 $(x,y)$ 的任意紧集上一致收敛。

</div>

[本章习题解答](SOLUTIONS.md#第四十章)
