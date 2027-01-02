# 第六十七章　Hausdorff 矩定理与完全差分非负性

Hausdorff 矩问题研究给定实数列何时能够表示为单位区间上的有限正测度的矩序列。本章在第66章的必要条件基础上，证明完全差分非负性是矩表示的充要条件。证明通过 Bernstein 基函数定义离散测度，利用下降阶乘恒等式及矩误差估计建立测度表示、唯一性与离散测度的弱收敛。

## 67.1　完全差分非负性的矩表示判据

沿用 $\nabla a_n=a_n-a_{n+1}$。称实序列 $(a_n)_{n\ge0}$ 完全差分非负，如果

$$
\nabla^k a_n\ge0,\qquad n,k\ge0.
$$

其中零阶条件为 $a_n\ge0$。Hausdorff 矩定理断言：上述条件等价于存在定义在 $[0,1]$ 上的有限正 Borel 测度 $\mu$，使

$$
a_n=\int_0^1x^n\,d\mu(x)\quad(n\ge0).
$$

其中零次幂恒取一（包括 $x=0$ 的 $x^0$ 及 $x=1$ 的 $(1-x)^0$），且表示测度唯一。必要性已由 66.1 给出。以下依次证明充分性及唯一性。先定义多项式上的线性泛函 $L$：

$$
L\left(\sum_{j=0}^m c_j x^j\right)=\sum_{j=0}^m c_j a_j.
$$

此时尚不能断言 $L$ 对任意非负多项式非负；差分条件直接保证的是该泛函在相应 Bernstein 基函数上的非负性。

## 67.2　Bernstein 基函数与离散测度

对 $N\ge1$、$0\le k\le N$，设

$$
w_{N,k}=\binom{N}{k}\nabla^{N-k}a_k
=L\left(\binom{N}{k}x^k(1-x)^{N-k}\right).
$$

各权重非负，由二项式定理

$$
\sum_{k=0}^N w_{N,k}=L(1)=a_0.
$$

于是 $\mu_N=\sum_{k=0}^Nw_{N,k}\delta_{k/N}$ 是总质量为 $a_0$ 的正测度。若 $a_0=0$，零阶及一阶条件已经推出 $0\le a_n\le a_0=0$，所需测度就是零测度。以下不妨假设 $a_0>0$。

用下降阶乘 $(k)_r=k(k-1)\cdots(k-r+1)$，约定 $(k)_0=1$。对整数 $0\le r\le N$ 有多项式恒等式

$$
\sum_{k=0}^N\frac{(k)_r}{(N)_r}\binom Nk x^k(1-x)^{N-k}=x^r.
$$

理由是 $k<r$ 的项为零，其余项满足 $(k)_r\binom Nk=(N)_r\binom{N-r}{k-r}$，再用二项式定理。应用 $L$ 即得

$$
\sum_{k=0}^N\frac{(k)_r}{(N)_r}w_{N,k}=a_r.
$$

右端为指定矩值，左端所用的离散函数并非 $(k/N)^r$。

## 67.3　矩收敛的定量估计

对 $0\le k\le N$、$1\le r\le N$，独立均匀地从编号 $1$ 到 $N$ 的集合抽取 $r$ 次。设事件 $D$ 表示所抽编号全部不同，事件 $H$ 表示所有编号均不超过 $k$。条件于 $D$ 时，各个互异有序 $r$ 元组等概率，因为独立抽取时每个有序元组的概率均为 $N^{-r}$。于是

$$
\mathbb P(H)=(k/N)^r,\qquad
\mathbb P(H\mid D)=(k)_r/(N)_r.
$$

因 $r\le N$，事件 $D$ 概率严格为正。由 $\mathbb P(H)=\mathbb P(D)\mathbb P(H\mid D)+\mathbb P(H\cap D^c)$，两者之差为 $\mathbb P(H\cap D^c)-\mathbb P(D^c)\mathbb P(H\mid D)$，其中两项均在 $[0,\mathbb P(D^c)]$，故差的绝对值不超过 $\mathbb P(D^c)$（也适用于 $\mathbb P(D^c)=0$），而任意指定的两次抽取相同的概率为 $1/N$。对各对抽取编号相同的事件应用概率的并集上界，得到

$$
\left|\left(\frac{k}{N}\right)^r-\frac{(k)_r}{(N)_r}\right|
\le\frac{r(r-1)}{2N}.
$$

当 $r=0$ 时，两种离散函数均恒为一。将上式乘以非负权重后求和，利用 67.2 的精确恒等式及权重总和 $a_0$，得到（$0\le r\le N$）

$$
\left|\int_0^1x^r\,d\mu_N(x)-a_r\right|
\le \frac{a_0r(r-1)}{2N}.
$$

所以每个固定次数的矩均收敛；再由有限线性组合，对任一多项式 $p$ 有 $\int p\,d\mu_N\to L(p)$。

## 67.4　表示存在唯一性与弱收敛

每个 $\mu_N$ 的总质量都是 $a_0$，所以

$$
|L(p)|=\left|\lim_{N\to\infty}\int p\,d\mu_N\right|
\le a_0\|p\|_\infty.
$$

对非负多项式，积分均非负，因此 $L(p)\ge0$。由 Weierstrass 逼近定理，多项式在 $C[0,1]$ 的一致范数中稠密。于是由一致逼近、$\mathbb R$ 的完备性及上述有界性，$L$ 唯一连续地延拓为 $C[0,1]$ 上的实线性泛函。若 $f\ge0$，取 $\|p_j-f\|_\infty\le\varepsilon_j\to0$，则 $p_j+\varepsilon_j\ge0$；由线性及连续性，$L(f)\ge0$。这里采用紧区间上正线性泛函的 Riesz–Markov 表示定理：每个正连续线性泛函对应唯一有限正的正则 Borel 测度（紧度量空间上的有限 Borel 测度具有正则性）。应用该定理，存在唯一有限正 Borel 测度 $\mu$，满足 $L(f)=\int f\,d\mu$。特别地，其矩为 $a_n$。上述存在性使用 Weierstrass 逼近与 Riesz–Markov 表示定理作为已有结果。

若另一有限正测度具有同样矩，则其多项式积分相同，由多项式一致逼近及有限总质量，其在所有连续函数上的积分也相同，故由表示定理的唯一性等于 $\mu$。

实际上整个序列 $\mu_N$ 弱收敛至 $\mu$：给定 $f$ 连续及 $\|f-p\|_\infty<\varepsilon$，有

$$
\left|\int f\,d\mu_N-\int f\,d\mu\right|
\le2a_0\varepsilon+\left|\int p\,d\mu_N-L(p)\right|.
$$

先令 $N\to\infty$，再令 $\varepsilon\downarrow0$ 即可。这里的弱收敛指对连续测试函数的积分收敛，不保证任意 Borel 集的测度值均收敛。可由矩及差分的极限恢复两端点原子质量，由支配收敛和差分的积分式，

$$
\mu(\{1\})=\lim_{n\to\infty}a_n,\qquad
\mu(\{0\})=\lim_{n\to\infty}\nabla^n a_0.
$$

例如，有限个一致的矩并不必然唯一确定测度：$\delta_{1/2}$ 与 $\tfrac12(\delta_0+\delta_1)$ 的零阶、一阶矩一致，但二阶矩分别为 $1/4$ 和 $1/2$。

## 67.5 习题

<div data-mb-exercise="ch67-ex01">

**习题 67.1（均匀矩序列的 Bernstein 权重）。** 计算 $a_n=1/(n+1)$ 的 $w_{N,k}$。用初等分部积分求权重，并据此解释 $\mu_N$ 的弱极限。

</div>

<div data-mb-exercise="ch67-ex02">

**习题 67.2（一阶、二阶矩的精确误差）。** 独立核对 $r=1,2$ 时的下降阶乘恒等式，进一步求 $\int x\,d\mu_N$ 及 $\int x^2\,d\mu_N$ 的精确表达式（$N\ge2$）。

</div>

<div data-mb-exercise="ch67-ex03">

**习题 67.3（单原子矩序列的离散逼近）。** 对 $a_n=c s^n$、$c>0$、$0<s<1$，求表示测度、离散权重及归一化离散概率测度的均值和方差。说明离散测度集中于 $s$ 的原因。

</div>

<div data-mb-exercise="ch67-ex04">

**习题 67.4（单调非负序列的反例）。** 构造一个非负、单调不增且趋于零，却不满足完全差分非负的序列。指出具体失败的差分阶数，并说明为什么它不能是单位区间上的正测度矩。

</div>

<div data-mb-exercise="ch67-ex05">

**习题 67.5（有限原子矩序列的表示）。** 设 $a_n=2^{-n}+3(3/4)^n$ 对所有 $n\ge0$ 成立。利用唯一性确定表示测度，求总质量与两端原子质量，并计算 $\nabla^k a_n$ 的显式公式。

</div>

![单原子测度在 N 等于四和十六时的 Bernstein 离散概率质量及集中区间](figures/67_bernstein_atomic_concentration.svg)

**图 67.1**　习题 67.3 中取 $c=1$、$s=1/2$ 的 Bernstein 逼近示例。各点质量为 $2^{-N}\binom Nk$，图中阴影区间取 $[1/4,3/4]$，比较 $N=4,16$ 时的质量与方差。点的高度是概率质量而非密度，集中性由固定中心邻域的总质量及方差表征。

[本章习题解答](SOLUTIONS.md#第六十七章)
