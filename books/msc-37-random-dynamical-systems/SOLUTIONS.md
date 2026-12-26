# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 按 $0,1,1$，前三个输出依次为 $x/2$、$x/4+1/2$、$x/8+3/4$。按 $1,1,0$，前三个输出依次为 $x/2+1/2$、$x/4+3/4$、$x/8+3/8$。对第一个字，先走一步得到 $x/2$，移位后的输入是连续两次 $1$，因此

$$
\varphi(2,\theta\omega,\varphi(1,\omega,x))=F_1(F_1(x/2))=x/8+3/4
=\varphi(3,\omega,x).
$$

乘子每步都减半，但截距接受的后续减半次数依输入次序而变。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 迭代公式仍为 $X_n=2^{-n}x+2^{-n}\sum_{j=0}^{n-1}2^j\omega_j$。由于每个 $\omega_j$ 的均值为 $p$、方差为 $p(1-p)$，并且坐标独立，

$$
\begin{aligned}
\mathbb E X_n&=2^{-n}x+p(1-2^{-n}),\\
\operatorname{Var}(X_n)&=p(1-p)4^{-n}\sum_{j=0}^{n-1}4^j
=\frac{p(1-p)}3(1-4^{-n}).
\end{aligned}
$$

这里确定初值不贡献方差，两式在 $n=0$ 仍成立。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 共用一条噪声时，重置规则 $F$ 在第一步把两个状态都变成同一币面，所以 $n\ge1$ 时两状态不同的概率为零。翻转规则 $G$ 的每一步都是同一个置换作用在两者上，保持它们不相等，所以这个概率为一。

若改用两条独立的币面序列，则在两种规则下，第 $n\ge1$ 步的两个状态都独立，因为它们分别由各自的前 $n$ 个币面和确定初值决定。每个状态在第一步起均服从公平币分布。两者不同的概率于是为 $\frac12\cdot\frac12+\frac12\cdot\frac12=1/2$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 因 $X_0=\omega_0$，所以 $X_1=(X_0+\omega_0)/2=X_0$。给定 $X_0=0$，事件 $X_1=1/2$ 的概率为零。若使用 (1.3) 的核，则从 $x=0$ 出发，在币面 $1$ 时到达 $1/2$，会给出概率 $1/2$。这里初值已经透露第一次噪声。命题 1.1 所需的初值与非负坐标族独立的假设失效。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 若 $X_n$ 均匀，则因 $X_n$ 与新币面 $\omega_n$ 独立，对任一有界 Borel $g$，

$$
\mathbb E g(X_{n+1})=\frac12\int_0^1g(x/2)\,dx+\frac12\int_0^1g((x+1)/2)\,dx
=\int_0^1g(z)\,dz.
$$

两项换元后分别积分在 $[0,1/2]$ 和 $[1/2,1]$ 上。由均匀初值归纳，每一时刻的边缘分布均为均匀概率。若逐点有极限，$\omega_n=2X_{n+1}-X_n$ 就必须有极限，故币面最终恒定，仍是概率零的事件。因此几乎必然没有路径极限。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 因 $x-y\ne0$ 且每个 $a_i\ne0$，差 $A_n^+(x-y)$ 始终非零。由 (2.3)，

$$
\frac1n\log|\varphi(n,\omega,x)-\varphi(n,\omega,y)|
=\frac1n\log|A_n^+(\omega)|+\frac1n\log|x-y|\longrightarrow\lambda.
$$

引理 2.1 给出的同一个事件上，第一个极限只看噪声。第二项随 $n\to\infty$ 趋于零对每对固定的不同实数都成立，因此不需要对不可数个初值对逐一选事件。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 对数平均和算术平均分别为

$$
\lambda=(-2+3p)\log2,\qquad \mathbb E a_{\omega_0}=\frac{1+7p}{4}.
$$

所以 $0<p<2/3$ 时定理 2.2 适用。这个区间内，拉回级数的项非负，且由独立性 $\mathbb E A_k^-=((1+7p)/4)^k$。因此 $\mathbb E H$ 有限当且仅当 $(1+7p)/4<1$，即 $0<p<3/7$，此时为 $4/(3-7p)$。当 $3/7\le p<2/3$ 时，$H$ 仍几乎必然有限，但其期望为无穷。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 对每个 $k\ge1$，$A_{k-1}^-b_{\omega_{-k}}=c(A_{k-1}^--A_k^-)$。所以 (2.4) 右端等于

$$
A_n^-x+c(1-A_n^-)=c+A_n^-(x-c).
$$

由 $A_n^-\to0$，拉回随机点为常值 $c$，其分布为点质量 $\delta_c$。定理 2.3 保证唯一性。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 在每步都选到 $2x+1$ 的路径上，截距差消失，两个初值的距离变为 $2^n|x-y|$。这个路径所在的单点事件包含于任给 $m$ 的柱事件 $\{\omega_0=\cdots=\omega_{m-1}=1\}$，其概率至多为 $2^{-m}$，故为零。定理 2.2 的同步结论是在引理 2.1 的全概率事件上成立的。该路径的对数平均为 $\log2$，因而落在此事件之外。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 令 $M$ 为时刻零以前最近一次重置之后已经用过的扩张步数。事件 $\{M=k\}$ 要求 $\omega_{-k-1}=0$、$\omega_{-k}=\cdots=\omega_{-1}=1$，故概率为 $q(1-q)^k$，其中 $k=0$ 时只要求 $\omega_{-1}=0$。过去没有任何重置的概率为 $\lim_{N\to\infty}(1-q)^N=0$，因此 $M$ 几乎必然有限。一旦拉回起点包括最近一次重置的输入，时刻零的状态就是 $F_1^M(0)=2^M-1$，与起点状态无关。

所得到的拉回变量 $H=2^M-1$ 取 $2^k-1$ 的概率为 $q(1-q)^k$。在移位下，若新输入为 $0$，则最近重置年龄变为零，若为 $1$，则年龄加一。故 $H(\theta\omega)=F_{\omega_0}(H(\omega))$。由于 $M$ 只依赖过去而 $\omega_0$ 与过去独立，且移位保概率，此分布平稳。

若另有一个平稳律，从该律与这个拉回律各取一个初值，并令它们独立于未来噪声，再以同一未来序列演化。前 $n$ 步只要出现一次重置，两状态就相同。两者的分布由于平稳性始终分别为各自初始分布，故对任意 Borel 集，它们赋予的概率之差的绝对值至多为两状态仍不相同的概率，进一步至多为 $(1-q)^n$。令 $n\to\infty$，两分布必相同。

</div>
