# 第六十七章　Hausdorff 矩问题与完全差分正性

上一章由正测度矩得到无穷多个符号条件。反过来，给定一串实数，若这些符号条件全部成立，能否找到某个定义在单位区间上的正测度恰好实现它们？这就是紧区间的 Hausdorff 矩问题。它不仅给出必要充分条件，还提供一列具体可计算的离散测度逼近原测度。证明的关键是将差分变成 Bernstein 基函数的权重，再用下降阶乘精确地控制有限个矩。这一方法也说明了有限矩数据中的信息与全部矩数据所确定的唯一性之间的差异。

## 67.1 完全差分正性

沿用 $\nabla a_n=a_n-a_{n+1}$。称实序列 $(a_n)_{n\ge0}$ 完全差分非负，如果

$$
\nabla^k a_n\ge0,\qquad n,k\ge0.
$$

其中零阶条件就是 $a_n\ge0$。Hausdorff 矩定理断言：这个条件等价于存在有限正 Borel 测度 $\mu$，使

$$
a_n=\int_0^1x^n\,d\mu(x)\quad(n\ge0).
$$

且此测度唯一。必要性已由 66.1 给出。下面证明充分性，随后讨论唯一性。先定义多项式上的线性泛函 $L$：

$$
L\left(\sum_{j=0}^m c_j x^j\right)=\sum_{j=0}^m c_j a_j.
$$

此时不可以直接假设 $L$ 对任意非负多项式非负；差分条件首先只保证它在某些具体基函数上非负。

## 67.2 Bernstein 离散测度

对 $N\ge1$、$0\le k\le N$，设

$$
w_{N,k}=\binom{N}{k}\nabla^{N-k}a_k
=L\left(\binom{N}{k}x^k(1-x)^{N-k}\right).
$$

各权重非负，由二项式定理

$$
\sum_{k=0}^N w_{N,k}=L(1)=a_0.
$$

于是 $\mu_N=\sum_{k=0}^Nw_{N,k}\delta_{k/N}$ 是质量固定为 $a_0$ 的正测度。若 $a_0=0$，零阶及一阶条件已经推出 $0\le a_n\le a_0=0$，所需测度就是零测度。以下不妨假设 $a_0>0$。

用下降阶乘 $(k)_r=k(k-1)\cdots(k-r+1)$，约定 $(k)_0=1$。对 $N\ge r$ 有多项式恒等式

$$
\sum_{k=0}^N\frac{(k)_r}{(N)_r}\binom Nk x^k(1-x)^{N-k}=x^r.
$$

理由是 $k<r$ 的项为零，其他项满足 $(k)_r\binom Nk=(N)_r\binom{N-r}{k-r}$，再用二项式定理。应用 $L$ 即得

$$
\sum_{k=0}^N\frac{(k)_r}{(N)_r}w_{N,k}=a_r.
$$

注意右端是所需矩的精确值，而左端的试探函数目前还不是 $(k/N)^r$。

## 67.3 普通矩收敛的定量界

对 $0\le k\le N$、$1\le r\le N$，独立均匀地从编号 $1$ 到 $N$ 的集合抽取 $r$ 次。设事件 $D$ 表示所抽编号全部不同，事件 $H$ 表示所有编号均不超过 $k$。于是

$$
\mathbb P(H)=(k/N)^r,\qquad
\mathbb P(H\mid D)=(k)_r/(N)_r.
$$

因为 $\mathbb P(D)>0$，全概率公式给两者之差的绝对值不超过 $\mathbb P(D^c)$，而任意指定的两次抽取相同的概率为 $1/N$。对所有成对碰撞取并界，得到

$$
\left|\left(\frac{k}{N}\right)^r-\frac{(k)_r}{(N)_r}\right|
\le\frac{r(r-1)}{2N}.
$$

当 $r=0$ 时，两边试探函数同为一。对上式按非负权重相加，得到

$$
\left|\int_0^1x^r\,d\mu_N(x)-a_r\right|
\le \frac{a_0r(r-1)}{2N}.
$$

所以每个固定次数的矩均收敛；对一个固定多项式 $p$，由有限线性组合立即推出 $\int p\,d\mu_N\to L(p)$。

## 67.4 存在性、唯一性及端点质量

每个 $\mu_N$ 的总质量都是 $a_0$，所以

$$
|L(p)|=\left|\lim_{N\to\infty}\int p\,d\mu_N\right|
\le a_0\|p\|_\infty.
$$

对非负多项式，积分均非负，因此 $L(p)\ge0$。由 Weierstrass 逼近定理，多项式在 $C[0,1]$ 的一致范数中稠密。于是 $L$ 唯一连续地延拓为 $C[0,1]$ 上的实线性泛函。若 $f\ge0$，取 $\|p_j-f\|_\infty\le\varepsilon_j\to0$，则 $p_j+\varepsilon_j\ge0$；由线性及连续性，$L(f)\ge0$。对紧区间上的正连续线性泛函应用 Riesz 表示定理，存在唯一有限正 Borel 测度 $\mu$，满足 $L(f)=\int f\,d\mu$。特别地，其矩为 $a_n$。这也可由紧区间上的正测度弱紧性及 67.3 的逐矩收敛获得。

若另一有限正测度具有同样矩，则其多项式积分相同，由一致逼近和有限质量，其在所有连续函数上的积分也相同，故由表示定理的唯一性等于 $\mu$。

实际上整个序列 $\mu_N$ 弱收敛至 $\mu$：给定 $f$ 连续及 $\|f-p\|_\infty<\varepsilon$，有

$$
\left|\int f\,d\mu_N-\int f\,d\mu\right|
\le2a_0\varepsilon+\left|\int p\,d\mu_N-L(p)\right|.
$$

先令 $N\to\infty$，再令 $\varepsilon\downarrow0$ 即可。这里的弱收敛只要求连续测试函数，不保证每个可测集的质量均逐点收敛。两端原子有特别简单的公式，由支配收敛和差分的积分式，

$$
\mu(\{1\})=\lim_{n\to\infty}a_n,\qquad
\mu(\{0\})=\lim_{n\to\infty}\nabla^n a_0.
$$

例如，有限个一致的矩并不必然唯一确定测度：$\delta_{1/2}$ 与 $\tfrac12(\delta_0+\delta_1)$ 的零阶、一阶矩一致，但二阶矩分别为 $1/4$ 和 $1/2$。

## 67.5 习题

<div data-mb-exercise="ch67-ex01">

计算 $a_n=1/(n+1)$ 的 $w_{N,k}$。用初等分部积分求权重，并据此解释 $\mu_N$ 的弱极限。

</div>

<div data-mb-exercise="ch67-ex02">

独立核对 $r=1,2$ 时的下降阶乘恒等式，进一步求 $\int x\,d\mu_N$ 及 $\int x^2\,d\mu_N$ 的精确表达式（$N\ge2$）。

</div>

<div data-mb-exercise="ch67-ex03">

对 $a_n=c s^n$、$c>0$、$0<s<1$，求表示测度、离散权重及归一化后的均值和方差。解释其集中于 $s$ 的原因。

</div>

<div data-mb-exercise="ch67-ex04">

构造一个非负、单调不增且趋于零，却不满足完全差分非负的序列。指出具体失败的差分阶数，并说明为什么它不能是单位区间上的正测度矩。

</div>

<div data-mb-exercise="ch67-ex05">

设 $a_n=2^{-n}+3(3/4)^n$ 对所有 $n\ge0$ 成立。利用唯一性确定全部表示测度，求总质量与两端原子质量，并计算 $\nabla^k a_n$ 的显式公式。

</div>

[本章习题解答](SOLUTIONS.md#第六十七章)
