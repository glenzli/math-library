# 第三十八章　Cantor 集上有很多细节，为什么 Fourier 高频仍不能全部衰减

Cantor 集具有正 Hausdorff 维数，也支持在小球上按幂次衰减的概率测度。但这不等价于它的 Fourier 变换在所有高频上按幂次衰减。这里先用独立数字算出 Cantor 测度的精确无穷乘积，再构造一个对整集合上任意概率测度都有效的有限频率检验。

## 38.1 从独立三进制数字得到 Fourier 乘积

记中三分 Cantor 集为

$$
C=\left\{\sum_{n=1}^\infty 2a_n3^{-n}:a_n\in\{0,1\}\right\}.
$$

沿用[第 20 章](20_biased_cantor_measure_and_local_dimensions.md)的偏置概率模型，但在这里把数字一的概率记为 $p$，数字零的概率为 $1-p$，并令 $\mu_p$ 为独立数字级数 $X=\sum_{n\ge1}2a_n3^{-n}$ 的分布。取 Fourier 变换约定

$$
\widehat\mu_p(\xi)=\int e^{-2\pi i \xi x}\,d\mu_p(x).
$$

因数字独立，有限部分和的特征函数是各因子的乘积。又部分和一致收敛到 $X$（尾差至多 $3^{-N}$），所以由有界收敛

$$
\boxed{
\widehat\mu_p(\xi)=\prod_{n=1}^\infty
\left(1-p+p e^{-4\pi i \xi/3^n}\right).
}
\tag{38.1}
$$

这个乘积在任何固定有界频率区间一致收敛：第 $n$ 个因子距一最多为 $4\pi p|\xi|3^{-n}$，和有限。这也说明局部取极限得出的函数连续。

对均匀 Cantor 测度 $\mu=\mu_{1/2}$，将每个复指数拆成平均相位与余弦：

$$
\widehat\mu(\xi)=e^{-\pi i \xi}
\prod_{n=1}^\infty\cos(2\pi\xi/3^n).
\tag{38.2}
$$

这是很特殊的自相似乘积，不是所有分形概率测度都具有这种形式。相邻层尺度之间完全相同的几何比例将在下一节产生一列不会衰减的频率。

## 38.2 高频的整数尺度共振

若 $\xi=3^m$，$m$ 为非负整数，(38.1) 中前 $m$ 个因子均为一，后续因子恰为频率一的原乘积。因此

$$
\widehat\mu_p(3^m)=\widehat\mu_p(1).
\tag{38.3}
$$

对每个整数 $k$，同样有 $\widehat\mu_p(k3^m)=\widehat\mu_p(k)$。要说明这是非衰减，而不仅是有些乘积恰为零，还得检查右端不为零。

若 $p\ne1/2$，$1-p+pe^{-i\theta}$ 对任何 $\theta$ 都不可能为零（两项绝对值不同）。若 $p=1/2$，整数频率 $k$ 的余弦因子为零要求 $4k$ 等于某个奇整数乘 $3^n$，即一个偶数等于奇数，不可能。因此所有整数频率的各个因子均非零。无穷尾部距一的绝对差可和；取充分长尾后可在一的邻域选连续对数，这些对数绝对收敛，故尾部的乘积也不为零。

特别地 $\widehat\mu_p(1)\ne0$，由 (38.3) 得整个 Fourier 变换不趋于零。有 Lebesgue 可积密度的有限测度，其 Fourier 变换必由 Riemann–Lebesgue 引理趋于零。因此任意上述 $\mu_p$ 不可能拥有一个表示其全部质量的可积密度。这与 Cantor 集本身长度为零当然一致，但下一章遇到支持为整个区间的卷积时，这次频率检验仍然有效。

## 38.3 不只是某一份测度：整集合的 Fourier 维数为零

现在设 $\nu$ 是任意支撑在 $C$ 上的 Borel 概率测度，不要求独立数字或自相似权重。记 $\pi:\mathbb R\to\mathbb T=\mathbb R/\mathbb Z$ 为模一映射。对 $m\ge0$ 有 $3^mC\bmod1\subset\pi(C)$：三进制的前 $m$ 个数字变成整数，后缀仍在 Cantor 集中。在圆周上定义

$$
\nu_m=(x\mapsto3^m x\bmod1)_*\nu .
$$

它仍支撑在 $\pi(C)$，且 $\widehat\nu_m(k)=\widehat\nu(k3^m)$。如果原测度 Fourier 变换趋于零，那么所有非零整数 $k$ 的这些系数会趋于零，从而 $\nu_m$ 应弱收敛到均匀圆周测度（三角多项式在连续圆周函数中一致稠密）。然而 $\nu_m$ 始终不向缺口 $(1/3,2/3)$ 分配质量，矛盾。

更进一步，可以不用弱极限的定性论证，得到很明确的有限频率下界。取移到缺口中心 $1/2$ 的八阶 Fejér 核

$$
F_8(x)=\frac18
\left|\sum_{j=0}^{7}e^{2\pi ij(x-1/2)}\right|^2 .
$$

它的常数 Fourier 系数为一，其他系数由乘积展开为 $(1-|k|/8)(-1)^k$，$1\le |k|\le7$。当 $x\in C\bmod1$ 时，$x$ 与 $1/2$ 的圆周距离至少 $1/6$，因此由有限几何求和式

$$
0\le F_8(x)=
\frac{\sin^2(8\pi(x-1/2))}{8\sin^2(\pi(x-1/2))}
\le\frac12 .
$$

故对于每个 $m\ge0$，

$$
\begin{aligned}
\frac12
&\le\left|1-\int F_8\,d\nu_m\right|\\
&\le2\sum_{k=1}^7(1-k/8)|\widehat\nu(k3^m)|
\le7\max_{1\le k\le7}|\widehat\nu(k3^m)|.
\end{aligned}
$$

所以得到任意概率测度都必须接受的共振结论：

$$
\boxed{
\max_{1\le k\le7}|\widehat\nu(k3^m)|\ge\frac1{14}
\qquad(m=0,1,2,\ldots).
}
\tag{38.4}
$$

定义实线上紧集 $E$ 的 Fourier 维数为以下 $s\in[0,1]$ 的上确界：存在支撑在 $E$ 的概率测度 $\nu$ 和常数 $C_s$，使 $|\widehat\nu(\xi)|\le C_s(1+|\xi|)^{-s/2}$ 对所有实频率成立。由 (38.4)，对 $C$ 任意 $s>0$ 都不可能；而 $s=0$ 恒由概率测度的绝对值界满足。因此

$$
\dim_F C=0,\qquad \dim_H C=\frac{\log2}{\log3}>0.
$$

第二个等式早已由 Cantor 柱计数和质量下界求出。比较两个维数说明，均匀的小球质量控制和全方向的振荡抵消是不同问题。不能因为某个具体测度的 Fourier 变换不衰减就立刻断言其支撑集合的 Fourier 维数为零；(38.4) 的强处正在于它针对全部支撑测度。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 对 $p\in[0,1]$，计算 (38.1) 单个因子的绝对值平方；用它及尾部可和性再证 $\widehat\mu_p(1)\ne0$。对于 $p=0,1$ 分别是什么测度？

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 证明对每个 $p\in[0,1]$、$m\ge0$ 还有 $\widehat\mu_p(3^m/2)=\widehat\mu_p(1/2)\ne0$。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 在 (38.4) 的证明中，将核换为位于 $1/2$ 的 $F_N$，其中整数 $N>4$。给出精确的下界 $\max_{1\le k<N}|\widehat\nu(k3^m)|$，并化简 $N=7,8$ 时的结果。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 每一位三进制数字改为独立均匀的 $0,1,2$。证明其分布为 $[0,1]$ 的均匀测度，求该测度的 Fourier 变换，解释为何此时频率 $3^m$ 的无穷乘积具有零因子。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 设 $E\subset\mathbb T$ 非空紧集，整数 $b\ge2$，满足 $(x\mapsto bx\bmod1)(E)\subset E$，并且 $E$ 避开某个开弧。用移到此弧中心的 Fejér 核证明，对支撑在 $E$ 的任意概率测度，存在有限的 $K$ 和 $c>0$（仅依赖缺口长度），使 $\max_{1\le k\le K}|\widehat\nu(kb^m)|\ge c$ 对任何 $m\ge0$ 成立。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
