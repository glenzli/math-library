# 第一章　随机迭代、余循环与转移核

两个读数都在 $0$ 和 $1$ 之间取值。每轮掷一次共同的硬币，一种规则把两个读数同时改写成新币面，另一种规则按币面决定同时翻转或同时保留。在任一规则下，单独看一个读数，下一轮都是等概率的 $0$ 和 $1$。若两个读数起初不同，第一种规则会立刻让它们重合，第二种却会一直维持差别。要解释这个现象，必须把每一步用过的随机输入留在演化对象里。

## 1.1 把随机输入放在一条双侧序列上

设 $E$ 是有限非空集合，配备其幂集和概率 $(p_i)_{i\in E}$，其中 $p_i>0$ 且 $\sum_i p_i=1$。设 $\Omega=E^{\mathbb Z}$，以各坐标 $\omega\mapsto\omega_j$ 生成的 $\sigma$-代数为 $\mathcal F$。事件若只指定有限个坐标的值，称为柱事件。

**外部输入定理（可数积概率）。** 对每个 $j\in\mathbb Z$ 取同样的有限概率空间 $(E,p)$，则存在唯一的积概率 $\mathbb P$，使每个柱事件 $\{\omega_{j_1}=i_1,\ldots,\omega_{j_r}=i_r\}$ 在坐标互异时有概率 $\prod_{\ell=1}^r p_{i_\ell}$。因此全部坐标独立同分布，不相交坐标集所生成的两个 $\sigma$-代数也相互独立，后者可由积概率的唯一性将分组后的两个坐标族看作两个因子得到。本书用这一定理安放过去和未来的噪声，取 [Tao《275A, Notes 2》推论 11 和第 3 节](https://terrytao.wordpress.com/2015/10/12/275a-notes-2-product-measures-and-independence/)的有限字母特例。

定义移位 $\theta\colon\Omega\to\Omega$ 为 $(\theta\omega)_j=\omega_{j+1}$。移位和逆移位都是可测的，因为每个坐标函数与它们复合后还是坐标函数。移位的逆像重排柱事件中的坐标下标，概率按乘积公式保持不变。由积概率的唯一性，$\mathbb P(\theta^{-1}A)=\mathbb P(A)$ 对所有 $A\in\mathcal F$ 成立。沿时间向前一步，原来的 $\omega_1$ 变成新的 $\omega_0$。沿时间回到上一步则使用 $\theta^{-1}$，原来的 $\omega_{-1}$ 成为新的第一条输入。

## 1.2 同一串输入怎样作用在不同初值上

取状态空间 $S$ 为非空度量空间，配其 Borel $\sigma$-代数。对每个 $i\in E$ 给定 Borel 映射 $F_i\colon S\to S$。从状态 $x$ 出发，依时间顺序使用噪声 $\omega_0,\omega_1,\ldots$。记 $\mathbb N_0=\{0,1,2,\ldots\}$，对 $n\in\mathbb N_0$ 定义

$$
\varphi(0,\omega,x)=x,\qquad
\varphi(n,\omega,x)=F_{\omega_{n-1}}\circ\cdots\circ F_{\omega_0}(x)\quad(n\ge1). \tag{1.1}
$$

<a id="rds-cocycle-and-transition-kernel"></a>

**命题 1.1（余循环与转移核）。** 映射 $\varphi\colon\mathbb N_0\times\Omega\times S\to S$ 可测，且满足

$$
\varphi(n+m,\omega,x)=\varphi(n,\theta^m\omega,\varphi(m,\omega,x)). \tag{1.2}
$$

在任一同时承载噪声序列和初值的概率空间上，设噪声序列的分布为 $\mathbb P$，$S$ 值初值 $X_0$ 独立于噪声的非负坐标族。对 $X_n=\varphi(n,\omega,X_0)$，由 $\mathcal H_n=\sigma(X_0,\omega_0,\ldots,\omega_{n-1})$ 记录初值与已经使用的噪声，$n=0$ 时仅记录 $X_0$。对任何有界 Borel 函数 $g\colon S\to\mathbb R$，有

$$
\mathbb E[g(X_{n+1})\mid\mathcal H_n]=Pg(X_n),\qquad
Pg(x)=\sum_{i\in E} p_i g(F_i(x)). \tag{1.3}
$$

因此单条路径的 Markov 转移核为 $K(x,A)=\sum_i p_i\mathbf 1_A(F_i(x))$，其中 $A$ 为 $S$ 上 Borel 集。

**证明。** 固定 $n$ 时，前 $n$ 个坐标把 $\Omega$ 分成有限个柱事件。每个柱事件上，$\varphi$ 是确定的可测复合映射，这给出联合可测性。将 (1.1) 的前 $m$ 步与后 $n$ 步分组，后者读取 $\omega_m$ 到 $\omega_{m+n-1}$，恰是 $\theta^m\omega$ 的前 $n$ 个坐标，得到 (1.2)。当 $n$ 或 $m$ 为零时，等式中的对应演化为恒等映射。

由坐标独立及 $X_0$ 与整个非负坐标族独立，$\omega_n$ 独立于 $\mathcal H_n$。$X_n$ 由 $\mathcal H_n$ 决定。展开 $g(X_{n+1})=\sum_i\mathbf 1_{\{\omega_n=i\}}g(F_i(X_n))$，对 $\mathcal H_n$ 取条件期望即得 (1.3)。取 $g=\mathbf 1_A$ 读出转移核。初值和此前的状态都由 $\mathcal H_n$ 决定，再对这组状态生成的 $\sigma$-代数取条件期望，就得到只依赖当前状态的 Markov 性质。$\square$

性质 (1.2) 称为余循环律。它把不同起始时刻的噪声放到同一条时间线上。对应的斜积映射 $(\omega,x)\mapsto(\theta\omega,F_{\omega_0}(x))$ 在 $\Omega\times S$ 上是确定的，反复迭代给出 $(\theta^n\omega,\varphi(n,\omega,x))$。在转移核中求和会平均掉 $\omega_0$ 的具体取值。比较同一噪声下的两个初值时，两个坐标使用同一个 $\omega_0$。这时单点转移核只确定两个边缘分布。

**例 1.2（相同转移，路径共同变化不同）。** 在 $S=E=\{0,1\}$ 上取公平币。令 $F_i(x)=i$，以及 $G_0(x)=x$、$G_1(x)=1-x$。对于每种规则和每个 $x$，$K(x,\{0\})=K(x,\{1\})=1/2$。对不同初值 $0,1$ 共用同一币面序列时，$F_i$ 将两条轨道变成完全相同的当前值。$G_i$ 都是置换，所以两条轨道始终不同。两种模型给出不同的共同噪声耦合，即使每个坐标自己的转移核相同。

## 1.3 长期分布与长期轨迹各有结论

连续状态也能出现类似差别。取 $S=[0,1]$，仍以公平币选 $F_i(x)=(x+i)/2$。每一步带来一位新二进制信息，旧信息在数值上缩小一半。

<a id="rds-binary-noise-law-versus-path"></a>

**命题 1.3（二进制随机迭代）。** 从任意确定 $x\in[0,1]$ 出发，$X_n=\varphi(n,\omega,x)$ 的分布弱收敛到 $[0,1]$ 上的均匀概率，但 $X_n$ 几乎必然没有逐点极限。

**证明。** 迭代线性递推得

$$
X_n=2^{-n}\left(x+\sum_{j=0}^{n-1}2^j\omega_j\right).
$$

括号内的随机整数部分在 $0,\ldots,2^n-1$ 上均匀分布，因为每个二进制字有概率 $2^{-n}$，且每个整数恰由一个字给出。对任意连续函数 $g$，$\mathbb E[g(X_n)]=2^{-n}\sum_{k=0}^{2^n-1}g((k+x)/2^n)$ 是区间的 Riemann 和，趋于 $\int_0^1 g(t)\,dt$，即得到弱收敛。

如果 $X_n$ 有极限，则等式 $\omega_n=2X_{n+1}-X_n$ 迫使 $\omega_n$ 也有极限，因而在有限时间后恒取同一币面。固定 $N$ 与币面 $i$，从 $N$ 起直到 $M$ 每次都取 $i$ 的概率是 $2^{-(M-N+1)}$。令 $M\to\infty$ 得从 $N$ 起永远取 $i$ 的概率为零，再对 $N,i$ 取可数并，知币面最终恒定的事件概率为零。$\square$

同一方程若从遥远过去开始，并且统一观察时刻零，则看到另一种极限。在区间中连续加入的新信息仍会使向前走的轨迹波动，而不同久远起点留下的差别可以在共有的过去序列中消失。[第二章](02_affine_pullback_and_stationary_laws.md)用这个思路构造拉回随机点，并允许某些单步映射把差别放大。

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 用 $F_i(x)=(x+i)/2$。分别按 $0,1,1$ 和 $1,1,0$ 的时间顺序迭代三步，求两个最终值，并对第一个字核对把第一步与后两步分开所得的余循环公式。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 在命题 1.3 的方程中改用独立币面 $\mathbb P(\omega_j=1)=p$，其中 $0<p<1$。对确定初值 $x$，求 $\mathbb E X_n$ 和 $\operatorname{Var}(X_n)$ 的精确式。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 在例 1.2 的两套规则中，让两条轨道分别从 $0,1$ 开始。对每种规则分别计算，当两条轨道共用币面序列及使用两条独立的币面序列时，第 $n\ge1$ 步两状态不同的概率。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 对 $F_i(x)=(x+i)/2$ 和公平币，故意令 $X_0=\omega_0$。求 $X_1$ 及 $\mathbb P(X_1=1/2\mid X_0=0)$，与把 (1.3) 中的同一个转移核代入 $x=0$ 的结果比较。说明哪条假设在此缺失。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 在命题 1.3 中，让 $X_0$ 取均匀分布且独立于整个噪声序列。用换元证明 $X_n$ 在每一时刻都均匀分布，并判断 $X_n$ 几乎必然是否收敛。

</div>

[本章习题解答](SOLUTIONS.md#第一章)
