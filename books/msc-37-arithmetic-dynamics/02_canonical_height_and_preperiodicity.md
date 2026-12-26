# 第二章　规范高度与预周期判据

对于上章留在 $[-2,2]$ 的有理轨道，若只看实绝对值，就会错过分母的增长；若只看分母，又会错过整数轨道的逃逸。把这两部分合成一个尺度，可以观察每一步真正放大了多少。这个尺度在原方程里带有一项有界误差，但经过归一之后，误差可以累积成一个收敛的级数，留下一个按次数精确伸缩的量。

## 2.1 一步迭代的高度误差

沿用[第一章](01_rational_orbits_and_denominator_growth.md)的 $d\ge2$、$c\in\mathbb Z$ 与 $f(x)=x^d+c$。若 $x=a/b$ 是既约分数，$b>0$，定义其对数**高度**为

$$
h(x)=\log\max\{|a|,b\}=\log b+\log\max\{1,|x|\},
$$

其中 $\log$ 为自然对数。$h$ 只依赖于 $x$，而且非负，因为 $b\ge1$。对任意 $H_0\ge0$，满足 $h(x)\le H_0$ 的有理数只有有限多个，因为其既约分子满足 $|a|\le e^{H_0}$，既约分母满足 $1\le b\le e^{H_0}$。

<a id="arithmetic-dynamics-naive-height-distortion"></a>

**命题 2.1（一步的统一误差）。** 令 $C=\log(1+|c|)$，则对所有 $x\in\mathbb Q$，

$$
|h(f(x))-d h(x)|\le C. \tag{2.1}
$$

**证明。** 对既约的 $x=a/b$，定理 1.1 保证 $f(x)=(a^d+c b^d)/b^d$ 已既约。设 $M=\max(|a|,b)$、$M'=\max(|a^d+c b^d|,b^d)$。由 $|a^d+c b^d|\le(1+|c|)M^d$、$b^d\le M^d$，有 $M'\le(1+|c|)M^d$。反方向由

$$
|a|^d\le |a^d+c b^d|+|c|b^d\le(1+|c|)M'
$$

和 $b^d\le M'$，得 $M^d\le(1+|c|)M'$。对这两个正数不等式取对数，即得 (2.1)。$\square$

这里的误差只有 $c$ 决定。虽然 $h(f^n(x))$ 本身可能很大，除以 $d^n$ 后，相邻项的差越来越小。

## 2.2 用望远镜和得到规范高度

<a id="arithmetic-dynamics-canonical-height-limit"></a>

**定理 2.2（规范高度及误差界）。** 对所有 $x\in\mathbb Q$，极限

$$
\widehat h_f(x)=\lim_{n\to\infty}d^{-n} h(f^n(x))
$$

存在且非负，并且满足 $\widehat h_f(f(x))=d\widehat h_f(x)$。任意整数 $m\ge0$ 都有

$$
\left|\widehat h_f(x)-d^{-m}h(f^m(x))\right|
\le \frac{C}{(d-1)d^m}. \tag{2.2}
$$

在所有实值函数 $H\colon\mathbb Q\to\mathbb R$ 中，$\widehat h_f$ 是唯一同时满足 $H(f(x))=d H(x)$ 与 $\sup_x|H(x)-h(x)|<\infty$ 的函数。

**证明。** 记 $h_n(x)=d^{-n}h(f^n(x))$。将 (2.1) 用于 $f^n(x)$，得到 $|h_{n+1}(x)-h_n(x)|\le C d^{-(n+1)}$。故对 $k>m$，用相邻差相加得到

$$
|h_k(x)-h_m(x)|\le C\sum_{n=m}^{k-1} d^{-(n+1)}\le\frac{C}{(d-1)d^m}.
$$

这组界不依赖 $x$，所以 $h_n(x)$ 对每个 $x$ 都收敛，且 $k\to\infty$ 得 (2.2)。每个 $h_n$ 非负，故极限非负。由 $h_n(f(x))=d h_{n+1}(x)$ 取极限得到伸缩公式。

若 $H$ 是另一个满足条件的函数，记 $M=\sup_x|H(x)-h(x)|$。反复使用伸缩公式，有 $H(x)=d^{-n}H(f^n(x))$，所以 $|H(x)-h_n(x)|\le M d^{-n}$。令 $n\to\infty$，得到 $H(x)=\widehat h_f(x)$。$\square$

**例 2.3。** 取 $f(x)=x^2-2$、$x=3$。两步轨道为 $3\mapsto7\mapsto47$，所以取 $m=2$，中心估计为 $\log47/4$。由于 $C=\log3$，误差至多 $\log3/4$，即

$$
\frac14\log(47/3)\le\widehat h_f(3)\le\frac14\log(47\cdot3).
$$

下界已经严格为正。增加完整的迭代步数可按 (2.2) 缩小区间宽度。

## 2.3 零高度如何辨认有限轨道

<a id="arithmetic-dynamics-height-zero-preperiodic"></a>

**定理 2.4（预周期与实有界轨道）。** 对任意有理点 $x=a/b$ 的既约表示，有 $\widehat h_f(x)\ge\log b$，而且

$$
\begin{aligned}
\widehat h_f(x)=0 &\quad\Longleftrightarrow\quad x\text{ 是预周期点},\\
\widehat h_f(x)=\log b &\quad\Longleftrightarrow\quad (f^n(x))_{n\ge0}\text{ 在实绝对值下有界}.
\end{aligned} \tag{2.3}
$$

**证明。** 若 $x$ 预周期，则 $h(f^n(x))$ 只取有限多个值，所以 $d^{-n}h(f^n(x))\to0$。反过来，若 $\widehat h_f(x)=0$，伸缩关系给 $\widehat h_f(f^n(x))=0$ 对所有 $n$ 成立。用 (2.2) 在 $m=0$ 且初值取 $f^n(x)$，得 $h(f^n(x))\le C/(d-1)$。由于高度有界的有理集合有限，整条轨道是有限集。

由既约分母公式和高度的分解式，有

$$
h(f^n(x))=d^n\log b+\log\max\{1,|f^n(x)|\}.
$$

除以 $d^n$ 取极限，后一项始终非负，故 $\widehat h_f(x)\ge\log b$。若实轨道有界，最后一项归一后趋于零，得到等号。若等号成立，利用伸缩关系和 $m=0$ 的误差界，$h(f^n(x))\le d^n\log b+C/(d-1)$。代回上式得 $\log\max\{1,|f^n(x)|\}\le C/(d-1)$ 对所有 $n$ 成立，故实轨道有界。$\square$

对 $x^2-2$ 的 $[-2,2]$ 内有理初值，实轨道始终有界，故规范高度恰是既约分母的对数。例如开头 $x=1/2$ 的轨道有 $\widehat h_f(1/2)=\log2$。它可以同时在实绝对值下有界，并且每一步都变成一个新的有理数。这里的区分来自两个不同的高度等号条件。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 对 $f(x)=x^d$，证明 $h(f(x))=d h(x)$ 并求 $\widehat h_f(x)$。计算 $\widehat h_f(-2/3)$ 和 $\widehat h_f(-1)$，说明两点的预周期判定。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 对 $f(x)=x^2-2$ 和初值 $x=3$，再向前算一步，利用 $m=3$ 的高度误差界给出包含 $\widehat h_f(3)$ 的区间。将新区间的宽度与例 2.3 的宽度比较。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 仍取 $f(x)=x^2-2$。证明对所有 $x\in[-2,2]\cap\mathbb Q$，$\widehat h_f(x)$ 等于其既约分母的对数。求 $x=2/3$ 的规范高度，判断它是否预周期。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 当 $d$ 为偶数时，证明 $\widehat h_f(-x)=\widehat h_f(x)$ 对每个有理点成立。如果此时 $x$ 预周期，$-x$ 也预周期。对于 $f(x)=x^2-1$，举一个 $x$ 是周期点而 $-x$ 只在其后到达周期的例子。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 固定 $H_0\ge0$，令 $M=\lfloor\exp(H_0+C/(d-1))\rfloor$。证明 $\{x\in\mathbb Q:\widehat h_f(x)\le H_0\}$ 的基数至多为 $(2M+1)M$，并解释这个估计从哪些既约参数得到。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
