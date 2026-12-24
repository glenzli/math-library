# 第四十六章　二重对数函数的变换恒等式与分支切线

普通对数的幂级数带一个整数分母；把分母再多放一个整数因子，就得到二重对数函数。它积分时仍与普通对数相连，所以很多看似不容易求值的级数，可以通过换变量、求导和确定一个常数处理。到了复变量，还必须把实轴上的变换和绕开切线后的取值区分开来，否则两份只相差一个分支项的公式就会被误认为矛盾。

## 46.1 从普通对数积分一次

对 $|z|<1$ 定义

$$
\operatorname{Li}_2(z)=\sum_{n=1}^\infty\frac{z^n}{n^2}.
$$

利用绝对局部一致收敛，逐项求导得

$$
\operatorname{Li}_2'(z)=\frac{-\log(1-z)}{z},\qquad
\operatorname{Li}_2(0)=0.
$$

取 $\log(1-z)$ 为 $\Omega=\mathbb C\setminus[1,\infty)$ 上由零点值零确定的主支。上式右边在 $z=0$ 可去，且 $\Omega$ 关于零点星形，故有唯一的全纯原函数取零值：

$$
\operatorname{Li}_2(z)=-\int_0^z \frac{\log(1-w)}w\,dw.
$$

积分可沿线段，也可沿 $\Omega$ 中的另一条路径而不改变值。这个原函数将原幂级数延拓到切割平面。记 $\zeta(m)=\sum_{n\ge1}n^{-m}$ 对整数 $m>1$。沿实线 $z\uparrow1$，由非负各项的单调收敛，$\operatorname{Li}_2(z)\to\zeta(2)$。因此虽然导数有对数发散，函数值本身仍有有限边界值。

## 46.2 反射恒等式来自差是常数

对 $0<x<1$，将 $\operatorname{Li}_2(x)+\operatorname{Li}_2(1-x)+\log x\log(1-x)$ 求导，用 46.1 可发现导数恒为零。取 $x\downarrow0$，第一项趋零，第二项趋 $\zeta(2)$；乘积对数由于 $\log(1-x)=O(x)$ 也趋零。因此

$$
\operatorname{Li}_2(x)+\operatorname{Li}_2(1-x)
=\zeta(2)-\log x\log(1-x).
$$

在 $x=1/2$，两份二重对数值相同，立刻给 $\operatorname{Li}_2(1/2)=(\zeta(2)-(\log2)^2)/2$。这里先把实数区间与对数分支固定好；若要推广到别的复区域，应先核对各个 $\log$ 取的支，不能只依靠形式求导断言所有分支上的常数相同。

## 46.3 另一个把负参数转回正参数的公式

对实数 $x<1$，令 $w=x/(x-1)$，仍有 $w<1$，且 $1-w=1/(1-x)$。由链式法则，对 $x\ne0$ 有

$$
\frac{d}{dx}\operatorname{Li}_2\left(\frac{x}{x-1}\right)
=\frac{\log(1-x)}{x(1-x)}.
$$

另一方面 $-\operatorname{Li}_2(x)-\tfrac12\log^2(1-x)$ 的导数也是这个值。两侧在零点可去且值均为零，所以

$$
\operatorname{Li}_2\left(\frac{x}{x-1}\right)
=-\operatorname{Li}_2(x)-\tfrac12\log^2(1-x),\qquad x<1.
$$

这是一个 Landen 型恒等式。例如 $x=1/2$ 给左侧 $\operatorname{Li}_2(-1)$。结合前一节，得到 $\operatorname{Li}_2(-1)=-\zeta(2)/2$，与从交错级数中分开奇偶项的直接计算一致。

## 46.4 上下切线的值相差一个确定的量

对实 $x>1$，以 $\operatorname{Li}_2(x\pm i0)$ 表示沿上、下半平面接近切线的极限。注意 $z$ 从上方到 $x$ 时，$1-z$ 却从下方到负实轴，所以

$$
\log(1-(x+i0))=\log(x-1)-i\pi.
$$

因此上侧的二重对数导数是 $(-\log(x-1)+i\pi)/x$；下侧则将 $+i\pi$ 换成 $-i\pi$。两侧在 $x=1$ 的值都趋 $\zeta(2)$：绕过 $1$ 的小半圆弧上，被积式的量级至多是 $O(1+|\log\rho|)$，弧长为 $\pi\rho$，其积分趋零。沿切线其余部分，两侧导数都有固定的一侧全纯延拓，故可取各自边界积分。相减得到

$$
\operatorname{Li}_2(x+i0)-\operatorname{Li}_2(x-i0)=2\pi i\log x.
$$

由于系数与零点归一化实数，上下值互为共轭，故上侧的虚部为 $+\pi\log x$。下侧的虚部符号相反。在跨越切线做变换时，这个非零差不能被当作数值误差。下一章会把这项对数结构推广到高阶整数多对数函数，并同时给出靠近一时的实渐近。

## 46.5 习题

<div data-mb-exercise="ch46-ex01">

由幂级数证明 $\operatorname{Li}_2(z)+\operatorname{Li}_2(-z)=\tfrac12\operatorname{Li}_2(z^2)$ 当 $|z|<1$，再令 $z\uparrow1$ 求 $\operatorname{Li}_2(-1)$。说明为什么可以做到端点极限。

</div>

<div data-mb-exercise="ch46-ex02">

令 $x=1/2$，直接用反射式计算 $\operatorname{Li}_2(1/2)$；再说明如果只验证反射式两边导数相等，少了什么条件。

</div>

<div data-mb-exercise="ch46-ex03">

逐步核对 Landen 变换中 $w'(x)$ 的符号，用此公式独立验证 $\operatorname{Li}_2(-1)=-\zeta(2)/2$。

</div>

<div data-mb-exercise="ch46-ex04">

直接计算 $\int_0^1-\log(1-x)\,dx/x$，不用并未证明的二重对数积分换元；说明端点处被积式虽无界，逐项积分为什么仍合法。

</div>

<div data-mb-exercise="ch46-ex05">

证明 $x>1$ 时主支上下切线值的一般差给出 $x=2$ 处的虚部分别为 $\pm\pi\log2$。再问：若误把 $\log(1-(x+i0))$ 的虚部写为 $+\pi$，会使最终差的符号发生什么变化？

</div>

[本章习题解答](SOLUTIONS.md#第四十六章)
