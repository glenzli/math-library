# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 写成 $a(u)=\bar a+Au$，其中
$$
\bar a=\begin{pmatrix}2\\1\end{pmatrix},
\qquad
A=\begin{pmatrix}1&1\\2&0\end{pmatrix}.
$$
于是 $\bar a^\top x=1$，$A^\top x=(-1,1)^\top$，$\|A^\top x\|_2=\sqrt 2$。由命题 1.3，所求条件是 $b\ge 1+\sqrt 2$，最小值为 $1+\sqrt 2$。由引理 1.1，取
$$
u^\star=\frac{1}{\sqrt 2}(-1,1)^\top.
$$
它属于 $B_2$，且使 $u^\top(A^\top x)=\sqrt 2$，故使 $a(u)^\top x=1+\sqrt 2$。任何更小的 $b$ 都会在这个扰动下失效。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 因为 $x_i\ge 0$ 且 $u_i\le 1$，对每个 $u\in Q$ 都有
$$
(1+u_1)x_1+(1+u_2)x_2\le 2(x_1+x_2).
$$
这里 $(1,1)^\top$ 属于 $Q$，代入就达到上界。因此，在非负投入的前提下，确定性条件恰为 $2(x_1+x_2)\le 1$。

取 $x_1=x_2=\frac27$。由命题 1.3，在 $B_2$ 上的最大占用为
$$
x_1+x_2+\sqrt{x_1^2+x_2^2}
=\frac{4+2\sqrt 2}{7}<1,
$$
其中 $2\sqrt 2<3$，因为两边为正且 $8<9$。这组投入在 $B_2$ 上稳健可行；在 $Q$ 上的最大占用却是 $\frac87>1$，所以不满足对 $Q$ 的要求。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 沿用例题 1.5 的 $s=x_1+x_2$ 和 $d=x_1-x_2$。由 $x_1\ge 2x_2$ 得 $s\ge 3x_2$，从而
$$
d=s-2x_2\ge \frac{s}{3}\ge 0.
$$
再用式（1.3），得到
$$
x_1^2+x_2^2=\frac{s^2+d^2}{2}
\ge \frac{5s^2}{9}.
$$
等号成立当且仅当 $d=s/3$，也就是 $x_1=2x_2$。因此，对给定的总投入 $s$，比例为 $2:1$ 的配置使范数项最小；若比例偏得更远，同样的总投入就需要更多容量。

容量约束给出 $s+\frac{\sqrt 5}{3}s\le 1$，故
$$
s\le \frac{3}{3+\sqrt 5}.
$$
取
$$
(x_1,x_2)=\left(\frac{2}{3+\sqrt 5},\,\frac{1}{3+\sqrt 5}\right).
$$
它满足 $x_1=2x_2$，使范数下界取等号，代入容量约束左端恰为 $1$，所以达到总投入上界。任何达到该总量的配置也必须使范数下界取等号，否则就会超限。因此最优配置唯一。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 对 $0\le x\le\frac12$，每个 $u\in[-1,1]$ 都满足 $(1+u)x\le 2x\le 1$，所以满足概率为 $1$。若 $x>\frac12$，则约束等价于 $U\le 1/x-1$，且 $-1<1/x-1<1$。用例题 1.8 中的均匀分布长度比，得到
$$
\mathbb P\bigl((1+U)x\le 1\bigr)
=\frac{(1/x-1)-(-1)}{2}
=\frac{1}{2x}.
$$
当 $x>\frac12$ 时，式（1.4）等价于 $x\le 1/[2(1-\varepsilon)]$。因此，对 $0\le\varepsilon<1$，最大投入为
$$
x_{\max}=\frac{1}{2(1-\varepsilon)}.
$$
若 $\varepsilon=0$，它等于 $\frac12$，在第一段达到；若 $0<\varepsilon<1$，它在第二段达到，满足概率恰为 $1-\varepsilon$。

稳健检验还要求在 $u=1$ 时有 $2x\le 1$，所以稳健可行的最大投入就是 $\frac12$。它与 $\varepsilon=0$ 时的概率可行最大值相同，小于任何 $0<\varepsilon<1$ 时的概率可行最大值。若 $\varepsilon=1$，式（1.4）的右端为零，每个 $x\ge 0$ 都满足概率要求，因此没有最大值。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 若 $x$ 稳健可行，由命题 1.7，对每一种使 $\mathbb P(U\in B_m)=1$ 的分布，约束满足的概率都是 $1$，自然不小于 $1-\varepsilon$。

反过来，若 $x$ 不稳健可行，由定义 1.2，存在某个 $u_0\in B_m$ 使
$$
(\bar a+Au_0)^\top x>b.
$$
令 $U$ 以概率 $1$ 取 $u_0$。该分布满足 $\mathbb P(U\in B_m)=1$，但约束的满足概率为 $0$。由于 $\varepsilon<1$，有 $0<1-\varepsilon$，这就违反了式（1.4）。因此，若对每一种这样的分布都概率可行，就不可能存在违规的 $u_0$，也就是稳健可行。

</div>
