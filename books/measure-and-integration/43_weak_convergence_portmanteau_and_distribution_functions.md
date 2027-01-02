# 第四十三章　概率测度的弱收敛与 Portmanteau 定理

本章讨论概率测度的弱收敛及其等价表述。弱收敛以有界连续函数的积分收敛为定义，不同于所有可测集上的测度收敛。例如趋近原点的 Dirac 测度可以弱收敛至集中于原点的测度，但单点集的测度未必收敛。Portmanteau 定理建立连续函数、开闭集、边界为零测集的 Borel 集以及分布函数连续点之间的等价判据。

## 43.1 弱收敛与 Portmanteau 定理

对实线上的 Borel 概率测度，记 $\mu_n\Rightarrow\mu$，若每个有界连续实函数 $f$ 都满足
$$
                   \int f\,d\mu_n\longrightarrow\int f\,d\mu .
 \tag{43.1}
$$
这称为**弱收敛**。测试函数的有界性不可省略：弱收敛并不能保证无界测试函数（如非常数多项式）的积分收敛。

**定理 43.1（实线上的 Portmanteau 定理）。** 对 Borel 概率测度 $\mu_n,\mu$，下列条件等价：

1. 式（43.1）成立。
2. 对任意闭集 $F$，$\limsup_n\mu_n(F)\le\mu(F)$；等价地，对任意开集 $G$，$\liminf_n\mu_n(G)\ge\mu(G)$。
3. 每当 Borel 集 $A$ 满足 $\mu(\partial A)=0$，都有 $\mu_n(A)\to\mu(A)$。
4. 令 $F_n(x)=\mu_n((-\infty,x])$、$F_\mu(x)=\mu((-\infty,x])$。在 $F_\mu$ 的每个连续点 $x$，都有 $F_n(x)\to F_\mu(x)$。

**证明（1 ⇒ 2）。** 对非空闭集 $F$ 构造连续函数 $f_k(x)=\max(1-k\,\operatorname{dist}(x,F),0)$。各函数均不小于 $\mathbf1_F$，并逐点降至 $\mathbf1_F$。对每个固定 $k$，
$$
 \limsup_n\mu_n(F)\le\lim_n\int f_k\,d\mu_n=\int f_k\,d\mu.
$$
令 $k\to\infty$，由支配收敛定理得闭集不等式；空集情形显然成立。由概率测度的总质量为 1，通过取补集得到开集不等式。证明中固定连续函数后先令 $n$ 趋于无穷，再令该函数逼近闭集的指标函数。

**（2 ⇒ 3 ⇒ 4）。** 利用 $\operatorname{int}(A)\subset A\subset\overline A$ 比较。若 $\mu(\partial A)=0$，则 $\mu(\operatorname{int}A)=\mu(A)=\mu(\overline A)$。对内点集应用开集下界、对闭包应用闭集上界，得 $\mu(A)\le\liminf_n\mu_n(A)\le\limsup_n\mu_n(A)\le\mu(A)$，故测度收敛。再取 $A=(-\infty,x]$，其边界为 $\{x\}$。分布函数在 $x$ 连续等价于 $\mu(\{x\})=0$，于是 3 推出 4。

## 43.2 分布函数连续点判据的充分性

**（4 ⇒ 1）。** 设 $f$ 有界连续，$M=\sup|f|$。$\mu$ 的原子至多可数，因为对每个 $k$，质量至少 $1/k$ 的点至多有 $k$ 个。给定 $\varepsilon>0$，选取充分大的 $R$，使 $\pm R$ 均不是原子，且
$$
 \mu((-\infty,-R])+\mu((R,\infty))<\varepsilon .
$$
由两端的分布函数收敛，区间外的 $\mu_n$ 测度对充分大的下标也小于 $2\varepsilon$。在 $[-R,R]$ 上 $f$ 一致连续；取一个网格距充分小的分割 $-R=x_0<\cdots<x_m=R$，使每个断点都不是 $\mu$ 的原子，而且每个分割区间内 $f$ 的振幅至多 $\varepsilon$。

在每段 $(x_{j-1},x_j]$ 用常数 $c_j=f(x_j)$ 逼近 $f$。相应区间的测度差
$$
 \mu_n((x_{j-1},x_j])-\mu((x_{j-1},x_j])
  = F_n(x_j)-F_n(x_{j-1})-F_\mu(x_j)+F_\mu(x_{j-1})
$$
趋于零，故相应的有限阶梯函数积分收敛。阶梯函数逼近使两积分的区间内误差分别不超过 $\varepsilon$，区间外误差由 $M$ 乘以相应的尾部测度控制。于是 $\limsup_n|\int f\,d\mu_n-\int f\,d\mu|\le(2+3M)\varepsilon$。令 $\varepsilon\to0$，即得结论。证毕。

## 43.3 连续集条件与反例

例如 $\mu_n=\delta_{1/n}$，$\mu=\delta_0$。任意有界连续 $f$ 的积分满足 $f(1/n)\to f(0)$，所以弱收敛成立。然而 $A=\{0\}$ 的测度不收敛至极限测度对它的取值；$A=(0,1]$ 则在序列各项下测度为 1，而在极限测度下为 0。两个集合的边界都含有携带原子质量的原点。不过闭集 $\{0\}$ 和开集 $(0,\infty)$ 仍满足各自对应的单侧不等式。故弱收敛下可对连续集断言测度收敛，对一般闭集和开集只能分别得到相应的单侧不等式。

## 习题

<div data-mb-exercise="ch43-ex01">

**43.1** 对 $\mu_n=\delta_{1/n}$、$\mu=\delta_0$，计算 $\mu_n(\{0\})$、$\mu(\{0\})$ 及 $\mu_n((0,\infty))$、$\mu((0,\infty))$。分别验证定理的闭集与开集不等式，说明反向不等式为何一般不成立。

</div>

<div data-mb-exercise="ch43-ex02">

**43.2** 令 $\mu_n$ 为均匀分布在 $[-1/n,1/n]$ 的概率测度。证明 $\mu_n\Rightarrow\delta_0$，但分布函数在 $x=0$ 的极限不等于极限测度的分布函数值。为什么第 4 条仍然成立？

</div>

<div data-mb-exercise="ch43-ex03">

**43.3** 令 $\mu_n=n^{-1}\sum_{j=1}^n\delta_{j/n}$。分别用有界连续函数积分的 Riemann 和逼近以及分布函数，证明 $\mu_n$ 弱收敛到 $[0,1]$ 的均匀分布。

</div>

<div data-mb-exercise="ch43-ex04">

**43.4** 取 $\mu_n=(1-n^{-2})\delta_0+n^{-2}\delta_n$。证明它弱收敛到 $\delta_0$，但二阶矩不收敛到极限测度的二阶矩。对于任意给定的有界连续 $f$，积分误差的上界是多少？

</div>

<div data-mb-exercise="ch43-ex05">

**43.5** 令 $\mu_n=\tfrac12\delta_{1/n}+\tfrac12\delta_{2+(-1)^n/n}$。求弱极限，并比较 $\mu_n([0,2])$ 与 $\mu_n([1,3])$ 的收敛情况。两个区间的边界在极限测度下各有什么不同？

</div>

[本章习题解答](SOLUTIONS.md#第四十三章)
