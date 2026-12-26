# 习题解答

## 第一章

[返回本章习题](01_hyperreal_field_and_standard_part.md#习题)

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 逐坐标运算给 $x=(2H+1)/(H+3)$，所以
$$
x-2=\frac{2H+1-2(H+3)}{H+3}=-\frac{5}{H+3}.
$$
对任意正实数 $\eta$，$H+3>5/\eta$，故 $|x-2|<\eta$。因此 $x\approx2$。特别地取 $\eta=1$，有 $|x|<3$，所以 $x$ 有限且 $\operatorname{st}(x)=2$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 由 $0<\varepsilon<1$ 乘以正数 $\varepsilon$ 得 $0<\varepsilon^2<\varepsilon$。$\varepsilon\ne0$，所以 $\varepsilon/\varepsilon^2=1/\varepsilon=H$。$H+\varepsilon$ 与 $H$ 相差无穷小 $\varepsilon$，故无穷接近。$H+1$ 与 $H$ 相差 $1$，其绝对值大于实界 $1/2$，故二者并不无穷接近。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 偶数指标集与奇数指标集互补，固定超滤子恰把一个判为大集。若偶数集为大集，代表列在大集上等于常数 $1$，所以 $u=1$、$\operatorname{st}(u)=1$。若奇数集为大集，则在大集上等于常数 $-1$，故 $u=-1$、$\operatorname{st}(u)=-1$。两个情形里，$u$ 的类都是一个常值实数。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** $H>1$，故 $H-1\ne0$，在域中可逆。对任一实数 $M$，$H>M+1$，所以 $H-1>M$，由此 $2/(H-1)$ 是正无穷小。于是
$$
\frac{H+1}{H-1}=1+\frac{2}{H-1}\approx1,
$$
其标准部为 $1$。有限非零的 $\varepsilon=1/H$ 的倒数为 $H$，它大于每个实数，故非有限。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 若 $x\le y$，则 $t\le x$ 的实数 $t$ 都满足 $t\le y$，所以标准部证明中的集合满足 $L_x\subseteq L_y$。对这两个有界且非空的实数集合取上确界，得 $\operatorname{st}(x)\le\operatorname{st}(y)$。取 $x=0$、$y=\varepsilon=1/H$，有 $x<y$，但二者的标准部都为 $0$。

</div>

## 第二章

[返回本章习题](02_derivatives_and_uniform_continuity.md#习题)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 任取非零无穷小 $h$。展开并约去 $h$ 得
$$
\frac{(a+h)^3-a^3}{h}=3a^2+3ah+h^2 .
$$
因为 $3a$ 有限且 $h$ 是无穷小，$3ah$ 的标准部为零。$h^2$ 也为无穷小，因为 $h$ 既有限又是无穷小。由标准部的加法性，差商的标准部为 $3a^2$，与非零无穷小 $h$ 的选择无关。定理 2.2 给出 $f'(a)=3a^2$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 若 $x\approx0$，则 $|x|$ 是无穷小，故 $f^*(x)=|x|\approx 0=f(0)$。由命题 2.1 得连续性。取 $h=H^{-1}>0$，差商 $|h|/h=1$。取 $h=-H^{-1}<0$，差商为 $-1$。两者标准部不同，违反定理 2.2 的要求，所以 $f$ 在 $0$ 不可导。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 取实数 $a\in(0,1)$ 与 $x\in{}^*I$ 且 $x\approx a$。由 $|x-a|<a/2$ 得 $x>a/2$，所以 $1/(ax)$ 有实数上界 $2/a^2$。于是
$$
f^*(x)-f(a)=\frac1x-\frac1a=\frac{a-x}{ax}
$$
是无穷小，故连续。对 $x=1/H$、$y=1/(H+1)$，两列在每个 $n\ge2$ 的取值都在 $(0,1)$，故 $x,y\in{}^*I$。它们的差 $1/(H(H+1))$ 为无穷小，但 $f^*(x)=H$、$f^*(y)=H+1$，相差 $1$。按定理 2.5，$f$ 在 $I$ 上不一致连续。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 取 $x,y\in{}^*[-M,M]$ 且 $x\approx y$，有 $|x|,|y|\le M$。因此
$$
|f^*(x)-f^*(y)|=|x+y|\cdot |x-y|\le 2M|x-y| .
$$
对任意正实数 $\eta$，$|x-y|<\eta/(2M)$，故输出差小于 $\eta$。由定理 2.5，$f$ 在 $[-M,M]$ 上一致连续。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 对每个非零无穷小 $h$，都有 $a+h\in{}^*I$。由式 (2.1) 逐坐标得 $(fg)^*(a+h)=f^*(a+h)g^*(a+h)$。加减同一个中间项 $f(a)g^*(a+h)$ 得
$$
\frac{(fg)^*(a+h)-f(a)g(a)}{h}
=\frac{f^*(a+h)-f(a)}h\,g^*(a+h)
+f(a)\frac{g^*(a+h)-g(a)}h .
$$
两个右侧差商有限，标准部分别是 $f'(a)$ 与 $g'(a)$。因为 $g$ 在 $a$ 可导，所以由推论 2.4 与命题 2.1，$g^*(a+h)\approx g(a)$，它有限且标准部为 $g(a)$。两项乘积均有限，定理 1.4 的加法性、乘法性给出整个差商的标准部为 $f'(a)g(a)+f(a)g'(a)$。对任意非零无穷小 $h$ 都成立，再由定理 2.2 得乘法求导公式。

</div>
