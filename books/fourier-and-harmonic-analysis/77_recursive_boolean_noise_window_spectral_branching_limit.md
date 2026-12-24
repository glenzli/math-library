# 第七十七章　递归布尔谱的分枝过程与临界噪声尺度

第76章对平衡非独裁布尔函数的递归复合证得固定噪声下协方差趋零。然而实际扰动量也可能随函数规模变小，此时单纯的固定参数复合极限不给出临界尺度。本章将 Fourier 频率的次数看作随机变量，证明其递归复合精确对应一个分枝过程的代数生成函数；再由二阶矩鞅分析得到临界尺度处的非退化极限曲线。

## 77.1 谱次数与分枝生成函数

固定 $m$ 元平衡非独裁符号函数 $g$，令

$$
P(z)=\sum_{k=1}^m p_k z^k,\qquad p_k=\sum_{|S|=k}|\widehat g(S)|^2.
$$

由 Parseval，$(p_k)$ 是概率权重，且因为非独裁，至少一个 $k\ge2$ 的 $p_k>0$。令 $N$ 为取值 $1,\ldots,m$ 的随机变量，$\mathbb P(N=k)=p_k$。记

$$
\mu=\mathbb E N=P'(1)>1,\qquad \sigma^2=\operatorname{Var}(N)<\infty.
$$

$\mu$ 正是第76章的总影响度。构造分枝过程 $Z_0=1$，每个个体以独立于其他个体和过去的方式产生一个分布为 $N$ 的子代数，故

$$
Z_{n+1}=\sum_{j=1}^{Z_n}N_{n,j}.
$$

由于 $N\ge1$，不会灭绝。条件于前 $n$ 代，$Z_{n+1}$ 的概率生成函数为 $P(z)^{Z_n}$，于是若 $G_n(z)=\mathbb E z^{Z_n}$，则 $G_{n+1}(z)=G_n(P(z))$。以 $G_0(z)=z$ 起步得 $G_n=P^{\circ n}$。

由第76章递归复合的生成函数法则，若 $f_n$ 为深度 $n$ 的递归布尔函数，

$$
\boxed{P_{f_n}(\rho)=\mathbb E\rho^{Z_n}.}
$$

这就是说按平方 Fourier 系数随机采样一个频率集合，其次数分布与 $Z_n$ 完全一致。分枝过程仅是这份谱概率的表示，不意味着原始布尔变量本身按照该生殖规则生成。

## 77.2 归一化鞅的二阶矩

令 $W_n=Z_n/\mu^n$，$\mathcal F_n$ 表示前 $n$ 代的自然过滤。因为 $\mathbb E(Z_{n+1}\mid\mathcal F_n)=\mu Z_n$，序列 $W_n$ 是非负鞅，$\mathbb E W_n=1$。

又由条件独立，

$$
\operatorname{Var}(Z_{n+1}\mid\mathcal F_n)=\sigma^2 Z_n,\qquad
\mathbb E[(W_{n+1}-W_n)^2]=\frac{\sigma^2\mathbb E Z_n}{\mu^{2n+2}}=\sigma^2\mu^{-n-2}.
$$

不同时间的鞅差在 $L^2$ 中正交：对 $i<j$，$W_{i+1}-W_i$ 是 $\mathcal F_j$ 可测，而后一个差在条件于 $\mathcal F_j$ 时均值为零。故

$$
\mathbb EW_n^2=1+\sigma^2\sum_{k=0}^{n-1}\mu^{-k-2}
=1+\frac{\sigma^2}{\mu(\mu-1)}(1-\mu^{-n}).
$$

由于 $\mu>1$，鞅差的平方范数可和。由正交性，$W_n$ 是 $L^2$ Cauchy 序列，存在 $W\in L^2$ 使 $W_n\to W$ 于 $L^2$，特别依概率收敛。$W_n\ge0$ 保证 $W\ge0$ 几乎处处（例如从依概率收敛取几乎处处收敛子列），且

$$
\mathbb EW=1,\qquad\operatorname{Var}(W)=\frac{\sigma^2}{\mu(\mu-1)}.
$$

还需要排除 $W=0$ 的正概率。第一代以下的每棵子树相互独立，且各自是同样的分枝过程，故极限满足分布恒等式

$$
W\ \stackrel{\mathrm{law}}=\ \frac1\mu\sum_{i=1}^N W^{(i)},
$$

其中各 $W^{(i)}$ 为独立同分布的 $W$ 副本并独立于 $N$。理由是在第一代以下取有限多棵（最多 $m$ 棵）独立子树，将它们的 $L^2$ 极限分别代入 $W_{n+1}$ 的归一化分解，因 $N$ 有界，有限随机和也在 $L^2$ 下收敛。

令 $p=\mathbb P(W=0)$。各加数非负，因此和为零当且仅当所有子树极限为零。由独立性 $p=\mathbb E p^N=P(p)$。由于存在 $k\ge2$ 的正权重，$0<p<1$ 时 $P(p)<p$，故不可能；而 $p=1$ 与 $\mathbb EW=1$ 矛盾。因此

$$
\boxed{\mathbb P(W>0)=1.}
$$

即便 $\sigma^2=0$（固定子代数）也成立，此时 $W=1$ 几乎处处。

## 77.3 三种临界尺度的过渡

给定一列相关参数 $0\le\rho_n\le1$，置 $s_n=1-\rho_n$。核心尺度为 $\mu^{-n}$，因为谱次数 $Z_n$ 的典型量级是 $\mu^n$。若 $s_n\mu^n\to t\in[0,\infty)$，则 $s_n\to0$，$\rho_n>0$ 最终成立。而

$$
Z_n\log\rho_n
=\mu^n W_n(-s_n+O(s_n^2))
\ \longrightarrow\ -tW
$$

于概率中成立：第一项由 $W_n\to W$ 依概率及 $s_n\mu^n\to t$，余项乘子 $s_n^2\mu^n=(s_n\mu^n)s_n\to0$，而 $W_n$ 在概率意义下有界。指数函数连续，因此 $\rho_n^{Z_n}$ 依概率趋于 $e^{-tW}$。二者均落在 $[0,1]$，所以期望收敛（用任意小容差分割期望误差即可），得到

$$
\boxed{\lim_{n\to\infty}P_{f_n}(\rho_n)=\mathbb E e^{-tW}.}
$$

若 $s_n\mu^n\to\infty$，使用不等式 $\rho_n^{Z_n}\le\exp(-s_n Z_n)$（$\rho_n=0$ 时左侧为零）。任意 $\eta>0$，

$$
\mathbb E\rho_n^{Z_n}\le\mathbb P(W_n\le\eta)+\exp(-\eta s_n\mu^n).
$$

因为 $W_n\to W$ 依概率且 $W>0$ 几乎处处，当 $\eta\downarrow0$ 时 $\limsup_n\mathbb P(W_n\le\eta)\le\lim_{\eta\downarrow0}\mathbb P(W\le2\eta)=0$；固定 $\eta>0$ 时后一指数项趋零。故噪声协方差趋零。

因此若 $\mu^n(1-\rho_n)\to0$，协方差趋一；若趋向有限正常数 $t$，则趋于严格介于零和一之间的 $L(t)=\mathbb Ee^{-tW}$；若趋无穷，协方差趋零。这三种情况构成精确噪声过渡。对于符号输出，两次输出不相等的概率等于 $(1-P_{f_n}(\rho_n))/2$，因此三个区间的判别也给实际输出改变概率。

## 77.4 过渡曲线及递归多数的常数

记 $L(t)=\mathbb Ee^{-tW}$。非负且几乎处处有限正的 $W$ 给 $L(0)=1$，$L(t)\downarrow0$ 随 $t\to\infty$，而对于 $0<t<\infty$，$0<L(t)<1$。由分布恒等式，

$$
L(t)=P(L(t/\mu)).
$$

又 $\mathbb EW=1$，由 $0\le(1-e^{-tW})/t\le W$ 及支配收敛得到 $L'(0+)=-1$。二阶矩有限，还可用二次 Taylor 余项的支配收敛写成

$$
L(t)=1-t+\frac{t^2}{2}\left(1+\frac{\sigma^2}{\mu(\mu-1)}\right)+o(t^2)\qquad(t\downarrow0).
$$

例如用积分余项 $e^{-u}-1+u=u^2\int_0^1(1-v)e^{-vu}dv$，除以 $t^2$ 取 $u=tW$，由 $W^2$ 可积得该展开。

三元多数的谱生殖分布为 $N=1$（概率 $3/4$）或 $N=3$（概率 $1/4$）。其均值 $3/2$、二阶矩 $3$，方差 $3/4$，因此 $W$ 的方差为一、二阶矩二。临界噪声尺度为 $(2/3)^n$，相应过渡函数满足

$$
L(t)=\tfrac34L(2t/3)+\tfrac14L(2t/3)^3,\qquad L(t)=1-t+t^2+o(t^2).
$$

作为对照，若 $g$ 为 $m\ge2$ 元奇偶函数，则 $P(z)=z^m$、$N=m$ 确定、$W=1$。所以临界尺度 $m^{-n}$ 上的过渡函数明确定义为 $e^{-t}$。这一例子说明非退化过渡不要求 $W$ 自身非确定；过渡函数来自谱次数在临界尺度上的指数变换。

## 77.5 习题

<div data-mb-exercise="ch77-ex01">

由谱权重构造正整数分枝过程，证明其代数生成函数恰为深度 $n$ 递归布尔函数的谱生成函数。

</div>

<div data-mb-exercise="ch77-ex02">

证明 $W_n=Z_n/\mu^n$ 为非负鞅，推导鞅差的方差、正交性、二阶矩及 $L^2$ 极限。

</div>

<div data-mb-exercise="ch77-ex03">

通过子树分解证明 $W$ 的分布恒等式及 $\mathbb P(W=0)=0$，说明 $\mathbb EW=1$ 的作用。

</div>

<div data-mb-exercise="ch77-ex04">

对任意相关参数列 $0\le\rho_n\le1$，证明缩放量 $\mu^n(1-\rho_n)$ 有限或趋无穷时的协方差极限。将其换成两输出不相等的概率。

</div>

<div data-mb-exercise="ch77-ex05">

推导过渡函数的复合恒等式及零点二阶展开。分别对递归三元多数与奇偶函数求临界尺度、极限 $W$ 的方差和过渡函数可得的信息。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
