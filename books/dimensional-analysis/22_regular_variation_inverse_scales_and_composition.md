# 第二十二章　由目标响应反求尺度：正则变动的反函数与复合律

量纲分析得到的正则变动比例有时不是最终想求的量。一个时间尺度经过函数 $F$ 决定了累积效应，真正的未知量却是达到指定效应所需的时间。上一章讨论从已知响应推断积分，这里进一步反过来求尺度：正指数的连续严格递增响应有渐近幂律反函数，即使原函数还含不可以忽略的对数校正。再将两个尺度变换串联起来，可以辨认复合规律的指数和渐近常数，并看出为什么指数零必须单独处理。

## 22.1 正指数的严格单调反函数

设 $F:[x_0,\infty)\to(0,\infty)$ 连续、严格递增，以指数 $\alpha>0$ 正则变动，记 $F\in R_\alpha$。由固定倍率二的极限，充分大的 $x$ 满足 $F(2x)/F(x)>2^{\alpha/2}>1$。沿二进尺度迭代并使用单调性，得到 $F(x)\to\infty$。因此在 $y\ge F(x_0)$ 上存在严格递增的反函数 $G(y)=F^{-1}(y)$，且 $G(y)\to\infty$。

**定理 22.1（反函数的尺度指数）。** 上述反函数满足

$$
G\in R_{1/\alpha}.
$$

即对每个固定 $c>0$，$G(cy)/G(y)\to c^{1/\alpha}$。这个极限对 $c$ 在任意固定紧正区间内一致。

**证明。** 令 $x=G(y)$，于是 $F(x)=y$ 且 $x\to\infty$。对任意 $0<a<c^{1/\alpha}<b$，有 $a^\alpha<c<b^\alpha$。由正则变动，在充分大的 $x$ 上

$$
F(ax)<cF(x)<F(bx).
$$

两边应用严格递增的 $G$，即 $ax<G(cy)<bx$。除以 $x=G(y)$，让 $a$ 从下方及 $b$ 从上方任意趋近 $c^{1/\alpha}$，得到点态极限。因为 $G$ 严格递增，上一章引理21.2 关于单调正则函数的紧倍率一致收敛立即适用，给出后一结论。$\square$

这个证明不需要提前知道反函数可微；原函数的渐近比例和严格单调顺序已足够。严格递增可以仅在充分大尺度上成立，此时从那里开始截取定义域，再构造反函数即可，不影响任何渐近结论。

## 22.2 验证候选逆尺度与渐近误差

除了直接求解 $F(x)=y$，还可以猜测一个容易计算的候选逆尺度，然后只验证将它代回时是否达到正确的主阶。

**定理 22.2（渐近右逆的充分判据）。** 保持定理22.1 的假设。设正函数 $V(y)\to\infty$ 且

$$
\frac{F(V(y))}{y}\longrightarrow1.
$$

则 $V(y)/G(y)\to1$。反过来，若 $V(y)/G(y)\to1$，同样有 $F(V(y))/y\to1$。

**证明。** 对任意 $0<\varepsilon<1$，前一假设使充分大的 $y$ 满足 $(1-\varepsilon)y<F(V(y))<(1+\varepsilon)y$。应用反函数给

$$
\frac{G((1-\varepsilon)y)}{G(y)}
<\frac{V(y)}{G(y)}<
\frac{G((1+\varepsilon)y)}{G(y)}.
$$

根据定理22.1，两端分别趋于 $(1-\varepsilon)^{1/\alpha}$ 和 $(1+\varepsilon)^{1/\alpha}$；让 $\varepsilon\downarrow0$ 就得第一方向。反过来，若 $V(y)/G(y)\to1$，则相应地将 $V(y)$ 夹在 $(1-\varepsilon)G(y)$ 与 $(1+\varepsilon)G(y)$ 之间，应用单调的 $F$，再除以 $F(G(y))=y$。两端趋于 $(1-\varepsilon)^\alpha$ 和 $(1+\varepsilon)^\alpha$，再次让 $\varepsilon\downarrow0$ 即可。$\square$

一个直接推论是：若 $\widetilde F$ 也是最终连续严格递增的正响应，且 $\widetilde F(x)\sim F(x)$，则 $\widetilde F^{-1}(y)\sim F^{-1}(y)$。理由是取 $V=\widetilde F^{-1}$，这个函数趋于无穷且 $\widetilde F(V(y))=y$，所以 $F(V(y))/y=F(V(y))/\widetilde F(V(y))\to1$。不需要先单独计算 $\widetilde F$ 的反函数尺度指数。

更一般地，若代回后的相对比值不是一而是固定正数 $c$，即 $F(V(y))/y\to c$，应用定理22.2 于新变量 $cy$ 便得到 $V(y)\sim G(cy)\sim c^{1/\alpha}G(y)$。因此候选公式的常数错误会在取逆后变成 $c^{1/\alpha}$ 的尺度倍数，而不是自动消失。

## 22.3 两个连续尺度变换怎样组合

设正函数 $F\in R_\alpha$ 最终单调（这里 $\alpha$ 可以为任意实数），正函数 $H\in R_\beta$ 满足 $H(x)\to\infty$。当 $x$ 充分大时，复合 $F(H(x))$ 已处于 $F$ 的定义域。

**定理 22.3（正则变动的复合与渐近替换）。** 在上述条件下，

$$
F\circ H\in R_{\alpha\beta}.
$$

如果另一正函数 $\widetilde H(x)\sim H(x)$，则还有 $F(\widetilde H(x))\sim F(H(x))$。后一句无需假定 $\widetilde H$ 本身单调。

**证明。** 对每个固定 $c>0$，令 $\lambda_x=H(cx)/H(x)$。根据 $H$ 的比例律，$\lambda_x\to c^\beta>0$，且 $H(x)\to\infty$。因此 $\lambda_x$ 最终落在某个紧正倍率区间内。应用引理21.2 的紧倍率一致性，

$$
\frac{F(H(cx))}{F(H(x))}
=\frac{F(\lambda_x H(x))}{F(H(x))}
=\lambda_x^\alpha+o(1)
\longrightarrow c^{\alpha\beta}.
$$

这证明复合律。对替换律令 $\lambda_x=\widetilde H(x)/H(x)\to1$，用同一论证得到比值趋一。$\square$

应区分指数零和输入趋于无穷这两个条件。慢变函数可能趋于无穷、趋于零或趋于一个正常数。本定理只要求内层输入真正进入外层的渐近区域，不能用 $\beta=0$ 单独代替这一点。例如 $H(x)=1+1/x$ 指数为零却趋于一。令 $F(t)=2+\sin(\log(t-1))$ 于 $1<t<2$，并在 $t\ge2$ 取 $F(t)=2$，则 $F$ 最终常值，指数也为零。然而 $F(H(x))=2-\sin(\log x)$，当倍率取 $e^\pi$ 时，复合比值可沿 $\log x=\pi/2+2k\pi$ 趋向三，沿 $\log x=3\pi/2+2k\pi$ 趋向 $1/3$，不具有比例极限。

## 22.4 带对数因子的反尺度

考虑常用的无量纲响应

$$
F(x)=x^\alpha(\log x)^\gamma,\qquad
\alpha>0,\quad \gamma\in\mathbb R,\quad x>1.
$$

由对数导数 $xF'/F=\alpha+\gamma/\log x$，它最终严格递增且以指数 $\alpha$ 正则变动。猜测逆尺度为

$$
V(y)=C y^{1/\alpha}(\log y)^{-\gamma/\alpha}.
$$

则 $V(y)\to\infty$，且

$$
\frac{\log V(y)}{\log y}\longrightarrow\frac1\alpha.
$$

代回原函数，

$$
\frac{F(V(y))}{y}
=C^\alpha\left(\frac{\log V(y)}{\log y}\right)^\gamma
\longrightarrow C^\alpha\alpha^{-\gamma}.
$$

选择 $C=\alpha^{\gamma/\alpha}$ 使极限为一，定理22.2 推出

$$
F^{-1}(y)\sim
\alpha^{\gamma/\alpha}y^{1/\alpha}(\log y)^{-\gamma/\alpha}.
$$

这一步不能仅由倒数指数得到：对数幂和前面的常数都必须保留。如果原响应还带一个正乘法常数 $K$，即 $\widetilde F(x)=K F(x)$，那么新反函数是 $G(y/K)$，由定理22.1 得到额外的主阶因子 $K^{-1/\alpha}$。

在指数零处反函数的结论不再成立。例如 $F(x)=\log x$ 是连续严格递增且无界的慢变函数，但 $F^{-1}(y)=e^y$ 满足 $F^{-1}(2y)/F^{-1}(y)=e^y\to\infty$，因而没有有限的正则变动指数。对数反演成为指数增长，确实越出了普通幂律尺度坐标。

## 习题

<div data-mb-exercise="ch22-ex01">

设 $F(x)=3x^2\log x$（$x>1$）。给出其反函数的完整渐近主项，包括前置常数。

</div>

<div data-mb-exercise="ch22-ex02">

设 $F(x)=x^{3/2}(1+x^{-1/3})$（$x\ge1$）。证明它严格递增且求 $F^{-1}(y)$ 的渐近主项；不要求直接解方程。

</div>

<div data-mb-exercise="ch22-ex03">

取 $F(x)=x^2/\log x$、$H(x)=x^{1/3}(\log x)^2$，定义域取充分大尺度。求 $F(H(x))$ 的完整主项，并由复合律核验其指数。

</div>

<div data-mb-exercise="ch22-ex04">

设满足定理22.1 的 $F\in R_4$，有候选逆尺度 $V(y)\to\infty$ 却只能做到 $F(V(y))/y\to16$。与真正逆尺度相比，候选者的相对常数是什么？如何纠正？

</div>

<div data-mb-exercise="ch22-ex05">

令 $F(x)=(\log x)^2$，$x>1$。说明它的正则变动指数、精确反函数，并证明反函数没有任何有限正则变动指数。指出定理22.1 的哪一条件缺失。

</div>

[查看习题解答](SOLUTIONS.md#第二十二章)
