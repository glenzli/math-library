# 习题解答

## 第一章

<div data-mb-solution="solve-saddle-ch01-ex01" data-mb-for="saddle-ch01-ex01">

**习题 1.1 解。** 第一组的支撑差包含 $3,5$，因此最大公因数是 $1$。若模长等于一，则 $e^{3iu}=e^{5iu}=1$，从 $2\cdot3-5=1$ 得到 $e^{iu}=1$，所以在 $[-\pi,\pi]$ 内只能是 $u=0$。

第二组的支撑差是 $3$ 或 $6$ 及其相反数，跨度为 $3$。全部支撑相位一致恰好要求 $e^{3iu}=1$，所以在该区间可取 $-2\pi/3,0,2\pi/3$。每个读数都与 $1$ 模 $3$ 同余，故 $S_n$ 必定与 $n$ 模 $3$ 同余。凡在两个端点之间但不满足该同余式的整数，其概率也为零。

</div>

<div data-mb-solution="solve-saddle-ch01-ex02" data-mb-for="saddle-ch01-ex02">

**习题 1.2 解。** 原优势比 $p/(1-p)=1/2$，倾斜把它乘上 $e^t$。要成为公平硬币，需要 $t=\log2$，而 $v(t)=1/4$。此时 $M(t)=2/3+(1/3)2=4/3$，所以

$$
I(1/2)=\tfrac12\log2-\log(4/3)=\tfrac12\log(9/8).
$$

局部公式给

$$
\mathbb P(S_n=n/2)=\sqrt{\frac{2}{\pi n}}\,(8/9)^{n/2}\bigl(1+O(n^{-1/2})\bigr).
$$

令 $n=2m$。原分布在 $m$ 的精确质量为 $\binom{2m}{m}(2/9)^m$，公平时是 $\binom{2m}{m}(1/4)^m$。两者之比恰为 $(8/9)^m$，与换测度的 $e^{-nI(1/2)}$ 一致。

</div>

<div data-mb-solution="solve-saddle-ch01-ex03" data-mb-for="saddle-ch01-ex03">

**习题 1.3 解。** 支撑直径 $D=1$，所以小弧半径 $\delta=1$。倾斜成功概率是 $q=e^t/(1+e^t)$，参数区间对应 $q\in[1/4,3/4]$。方差 $q(1-q)$ 的最小值是 $v_*=3/16$。

中心化只乘一个模为一的数，故

$$
|\psi_t(u)|^2=|1-q+qe^{iu}|^2
=1-2q(1-q)(1-\cos u)=1-4q(1-q)\sin^2(u/2).
$$

在 $1\le |u|\le\pi$ 上，$\sin^2(u/2)$ 的最小值是 $\sin^2(1/2)$。又 $q(1-q)$ 在区间端点达到最小，两处可同时取到，因此 $\rho=\sqrt{1-\tfrac34\sin^2(1/2)}$。

</div>

<div data-mb-solution="solve-saddle-ch01-ex04" data-mb-for="saddle-ch01-ex04">

**习题 1.4 解。** 这些倾斜参数在某个紧区间内。向下取整造成的误差在 $[-1,0]$，所以 $(k_n-nm(t_n))/\sqrt n\to c$、$(\ell_n-nm(t_n))/\sqrt n\to0$，并且 $v(t_n)\to v(t)>0$。用第 1.3 节的一致局部误差，再乘 $\sqrt n$，其误差至多为 $C_K/\sqrt n$。因此

$$
\sqrt n\,\mathbb P_{t_n}(S_n=k_n)\ \longrightarrow\
\frac{e^{-c^2/(2v(t))}}{\sqrt{2\pi v(t)}}.
$$

同理，$\ell_n$ 的归一质量趋于 $1/\sqrt{2\pi v(t)}>0$。分母因而最终为正，所求比值趋于 $e^{-c^2/(2v(t))}$。

</div>

<div data-mb-solution="solve-saddle-ch01-ex05" data-mb-for="saddle-ch01-ex05">

**习题 1.5 解。** 目标成功概率的优势比是 $a_n/(1-a_n)=n-1$。因而 $e^{t_n}=(n-1)(1-p)/p$，参数 $t_n$ 趋于 $+\infty$。倾斜后恰好一次失败的概率是

$$
n(1-a_n)a_n^{n-1}=(1-1/n)^{n-1}\longrightarrow e^{-1}.
$$

另一方面，$n v(t_n)=n a_n(1-a_n)=1-1/n\to1$。若用高斯中心项，会得到 $1/\sqrt{2\pi n v(t_n)}\to1/\sqrt{2\pi}$，与真实极限不同。虽然目标在每个 $n$ 都位于支撑内点，匹配参数却不在任何固定紧区间，正是局部界不能直接用来给出相对近似的地方。

</div>

## 第二章

<div data-mb-solution="solve-saddle-ch02-ex01" data-mb-for="saddle-ch02-ex01">

**习题 2.1 解。** 原优势比为 $1/3$，要使成功概率为一半，需 $t=\log3$。右尾近似除以点质量近似得到极限 $1/(1-e^{-t})=3/2$。

也可记 $b_n(r)=\mathbb P(S_n=r)$，直接用二项分布计算

$$
\frac{b_n(r+1)}{b_n(r)}=\frac{n-r}{r+1}\cdot\frac13,\qquad 0\le r<n.
$$

当 $r\ge k=n/2$，比值至多为 $1/3$。对固定 $j\ge0$，从 $k$ 起乘上 $j$ 个这样的比值，得到 $b_n(k+j)/b_n(k)\to 3^{-j}$。超过支撑的项按零处理，且所有这些比值都受 $3^{-j}$ 支配。故可对 $j$ 求和后取极限，得到 $\sum_{j\ge0}3^{-j}=3/2$。

</div>

<div data-mb-solution="solve-saddle-ch02-ex02" data-mb-for="saddle-ch02-ex02">

**习题 2.2 解。** 偶数 $n$ 时，非严格阈值从 $2n$ 开始，严格阈值从下一个格点 $2n+2$ 开始。两式使用同一个未取整平均值 $2$，唯一不同的主因子是分别取 $e^{-t(2)\cdot0}$ 和 $e^{-t(2)\cdot2}$。故比值趋于 $e^{-2t(2)}=1/3$。奇数 $n$ 时，$2n$ 本身不在支撑格点上，两事件都等于 $\{S_n\ge2n+1\}$，所以比值逐项等于一。

</div>

<div data-mb-solution="solve-saddle-ch02-ex03" data-mb-for="saddle-ch02-ex03">

**习题 2.3 解。** 要使倾斜均值为 $2$，取值 $3$ 的概率应为 $2/3$，优势比为 $2$。原优势比为 $1$，倾斜时乘 $e^{3t}$，所以 $t(2)=(\log2)/3$。方差为 $9(2/3)(1/3)=2$，且 $M(t)=(1+e^{3t})/2=3/2$，故

$$
I(2)=\tfrac23\log2-\log(3/2).
$$

这里 $x_0=0,h=3$，几何部分连同跨度给 $h/(1-e^{-h t})=6$。当 $n\bmod3$ 分别为 $0,1,2$，$2n$ 到上方第一个格点的距离依次为 $0,1,2$。按题设归一化后，三个极限因此为 $6,6\cdot2^{-1/3},6\cdot2^{-2/3}$。

</div>

<div data-mb-solution="solve-saddle-ch02-ex04" data-mb-for="saddle-ch02-ex04">

**习题 2.4 解。** 对公平 Bernoulli，$S_n$ 与 $n-S_n$ 同分布。若 $n$ 为偶数，故有

$$
\mathbb P(S_n\ge n/2)
=\tfrac12+\tfrac12\mathbb P(S_n=n/2).
$$

这里 $t=0$，第 1.3 节给中心点质量为 $\sqrt{2/(\pi n)}+O(n^{-1})$，所求概率趋于 $1/2$。平均阈值等于原均值，匹配倾斜参数是零。此时换测度中的 $e^{-tj}$ 对所有 $j$ 恒为一，而第 2.1 节用来求和的几何衰减来自 $t$ 的正下界。这说明中心尾部还要计入随 $n$ 扩大的高斯范围。

</div>

<div data-mb-solution="solve-saddle-ch02-ex05" data-mb-for="saddle-ch02-ex05">

**习题 2.5 解。** 令 $Y=-X$，支撑步长仍为 $h$，原偏移可取 $-x_0$。记 $a_n=k_n/n$。由于 $\kappa_Y(s)=\kappa(-s)$，匹配 $Y$ 的平均阈值 $-a_n$ 的参数是 $s=-t(a_n)>0$，其方差为 $v(t(a_n))$，且 $I_Y(-a_n)=I(a_n)$。事件 $\sum Y_i\ge-k_n$ 与原左尾相同。代入精确右尾公式，得到

$$
\mathbb P(S_n\le k_n)=
\frac{h\,e^{-nI(a_n)}}{\sqrt{2\pi n v(t(a_n))}\,(1-e^{h t(a_n)})}
\bigl(1+O(n^{-1/2})\bigr).
$$

对参数 $3/4$ 的 Bernoulli，倾斜到一半需把原优势比 $3$ 降到 $1$，所以 $t=-\log3$。$h=1$，几何乘数为 $1/(1-e^t)=3/2$。$M(t)=1/4+(3/4)/3=1/2$，故速率是 $I(1/2)=\log2-\tfrac12\log3=\log(2/\sqrt3)$，倾斜方差为 $1/4$。

</div>
