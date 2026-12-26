# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 第一步为 $(-2/3)^3+5=-8/27+135/27=127/27$。$127$ 不被 $3$ 整除，所以已经既约。定理 1.1 给出第二步的既约分母为 $27^3=3^9$。同样也可从原分母直接用 $b^{d^2}=3^{3^2}$ 得到。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 这里 $R=2$。由命题 1.2，候选点只有整数 $-1,0,1$。直接计算 $-1\mapsto0$、$0\mapsto-1$、$1\mapsto0$，说明三点都预周期。$-1,0$ 在同一个长度为二的周期上，而 $1$ 一步进入这个周期。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 这里 $R=2$，所以有理预周期点只能是 $-1,0,1$。零与一都是不动点。若 $d$ 为奇数，$f(-1)=-1$，所以 $-1$ 也固定。若 $d$ 为偶数，$f(-1)=1$，所以 $-1$ 一步进入不动点 $1$。故无论奇偶，三个候选都预周期，差别在于 $-1$ 是否已经在周期上。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 有理不动点首先是预周期点，故由定理 1.1 它必是整数。若这个整数为 $k$，则等式 $k^2+c=k$ 给 $c=k-k^2$。反过来，若存在整数 $k$ 使 $c=k-k^2$，则 $f(k)=k$。所以所求充要条件是 $c$ 能写成 $k-k^2$。等价地，判别式 $1-4c=(2k-1)^2$ 是奇数的平方。$c=-6$ 时，$(x-3)(x+2)=x^2-x-6$，故所有有理不动点是 $3,-2$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 配方得到

$$
f(x)-x=(x-1/2)^2+c-1/4\ge c-1/4\ge3/4.
$$

从任意实初值出发，每次迭代至少增加 $3/4$，所以 $f^n(x)\ge x+3n/4$。轨道趋于正无穷，因而不存在实预周期点。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 若 $x=a/b$ 已既约，$f(x)=a^d/b^d$ 既约，且 $\max(|a|^d,b^d)=\max(|a|,b)^d$，所以 $h(f(x))=d h(x)$。归纳得 $d^{-n}h(f^n(x))=h(x)$，从而 $\widehat h_f=h$。于是 $\widehat h_f(-2/3)=\log3>0$，该点不预周期。$\widehat h_f(-1)=\log1=0$，它是预周期点，与第一章的直接轨道判断相符。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 在 $3\mapsto7\mapsto47$ 之后，$f(47)=47^2-2=2207$。以 $m=3$ 用 (2.2)，中心估计为 $\log2207/8$，误差至多 $\log3/8$。所以

$$
\frac18\log(2207/3)\le\widehat h_f(3)\le\frac18\log(2207\cdot3).
$$

新区间宽度为 $\log3/4$，而例 2.3 的宽度为 $\log3/2$。多算一步使估计区间的宽度减半。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** $f([-2,2])=[-2,2]$，所以这些初值的实轨道都受 $2$ 控制。若 $x=a/b$ 已既约，定理 2.4 的第二条等价式给 $\widehat h_f(x)=\log b$；也可直接用 $h(f^n(x))$ 位于 $2^n\log b$ 与 $2^n\log b+\log2$ 之间，除以 $2^n$ 取极限核对。$x=2/3$ 的分母是 $3$，故规范高度为 $\log3$，所以它不预周期。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 当 $d$ 为偶数时，$f(-x)=f(x)$。由伸缩关系，

$$
d\widehat h_f(-x)=\widehat h_f(f(-x))=\widehat h_f(f(x))=d\widehat h_f(x).
$$

除以 $d$ 得对称性，并用零高度的预周期判据得第二条结论。对 $f(x)=x^2-1$，可取 $x=-1$，它在 $-1\mapsto0\mapsto-1$ 的周期上；$-x=1$ 先到 $0$，此后在 $0,-1$ 之间往复，再也不回到 $1$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 由 (2.2) 在 $m=0$ 的情形，若 $\widehat h_f(x)\le H_0$，则 $h(x)\le H_0+C/(d-1)$。对任一这样的 $x=a/b$，既约写法满足 $|a|\le M$、$1\le b\le M$。整数 $a$ 至多有 $2M+1$ 个选择，整数 $b$ 至多有 $M$ 个选择。即使暂时把所有不互素的数对也计入，总数仍至多为 $(2M+1)M$；既约表示的唯一性使这个数成为有理点个数的上界。

</div>
