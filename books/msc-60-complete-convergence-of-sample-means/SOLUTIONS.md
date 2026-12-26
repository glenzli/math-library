# 习题解答

## 第一章

<div data-mb-solution="solve-complete-ch01-ex01" data-mb-for="complete-ch01-ex01">

**习题 1.1 解。** 令 $N=\sum_{n\ge1}\mathbf1_{A_n}$。由单调收敛及积分比较，

$$
\mathbb E N=\sum_{n\ge1}\mathbb P(A_n)
\le 3\left(1+\int_1^\infty t^{-3/2}\,dt\right)=9.
$$

对 $m\ge 2$，并集上界和单调性给出

$$
\mathbb P\!\left(\bigcup_{n\ge m}A_n\right)
\le3\sum_{n\ge m}n^{-3/2}
\le3\int_{m-1}^\infty t^{-3/2}\,dt=\frac6{\sqrt{m-1}}.
$$

当 $m=3601$ 时，上界正好为 $1/10$。整个计算允许各越线事件任意相关。

</div>

<div data-mb-solution="solve-complete-ch01-ex02" data-mb-for="complete-ch01-ex02">

**习题 1.2 解。** $\sum_{k\ge0}\mathbb P(B_k=1)=\sum_{k\ge0}(k+1)^{-2}<\infty$，所以由第 1.1 节证明的第一 Borel–Cantelli 引理，几乎必然只有有限个块的 $B_k$ 等于 $1$。每块都有限长，于是 $Z_n$ 几乎必然最终恒为 $0$。

第 $k$ 块有 $2^k$ 项，每项越过 $1/2$ 的概率等于 $(k+1)^{-2}$。因此总和是 $\sum_{k\ge0}2^k/(k+1)^2$，其通项之比趋于 $2$，级数发散。对重新独立抽取的 $\widetilde Z_n$，置 $p_n=\mathbb P(\widetilde Z_n=1)$。固定 $m$，从 $m$ 到 $M$ 都未越线的概率为 $\prod_{n=m}^M(1-p_n)\le\exp(-\sum_{n=m}^M p_n)$，当 $M\to\infty$ 时趋于零。对 $m$ 取可数并集，得出仅有限次越线的概率为零。

</div>

<div data-mb-solution="solve-complete-ch01-ex03" data-mb-for="complete-ch01-ex03">

**习题 1.3 解。** 定义 $G(u)=\sum_{j\ge0}4^j\mathbf1_{\{u>2^j\}}$。$0\le u\le1$ 时 $G(u)=0$。若 $u>1$，唯一取 $k\ge0$ 使 $2^k<u\le2^{k+1}$，此时

$$
\frac{u^2}{4}\le4^k\le G(u)
=\sum_{j=0}^{k}4^j<\frac43\,4^k<\frac43\,u^2.
$$

若 $u$ 正好是 $2^{k+1}$，第 $k+1$ 项因严格不等号被排除，上界和下界仍成立。于是全体 $u\ge0$ 上有 $u^2\le1+4G(u)$ 与 $G(u)\le (4/3)u^2$。对 $u=Y$ 取期望，单调收敛给出

$$
\mathbb E Y^2\le 1+4\sum_{j\ge0}4^j\mathbb P(Y>2^j),\qquad
\sum_{j\ge0}4^j\mathbb P(Y>2^j)\le\frac43\mathbb E Y^2.
$$

这两式给出有限性的等价。

</div>

<div data-mb-solution="solve-complete-ch01-ex04" data-mb-for="complete-ch01-ex04">

**习题 1.4 解。** 直接计算得 $\mathbb E X_i=0$、$\mathbb E X_i^2=2$、$\mathbb E X_i^3=2$、$\mathbb E X_i^4=6$。四次幂中每个含三次幂的项还伴随一个下标只出现一次的因子，期望为零。因此

$$
\mathbb E\!\left(\sum_{i=1}^n X_i\right)^4
=6n+3n(n-1)\cdot 2^2=12n^2-6n.
$$

在门槛 $n/2$ 用 Markov 不等式，得到 $\mathbb P(|\bar X_n|>1/2)\le192/n^2-96/n^3$，也可以将此上界与 $1$ 取最小值。

当 $n=4$ 时，令 $B$ 为正取值的个数，则 $\sum_{i=1}^4X_i=3B-4$，$B$ 服从参数 $4,1/3$ 的二项分布。$|3B-4|>2$ 对应 $B=0,3,4$，而 $B=2$ 恰落在边界。所求概率为 $16/81+8/81+1/81=25/81$。

</div>

<div data-mb-solution="solve-complete-ch01-ex05" data-mb-for="complete-ch01-ex05">

**习题 1.5 解。** 令 $Y_{n,i}=\xi_i\mathbf1_{\{|\xi_i|\le an\}}$。其均值的绝对值至多 $v/(an)$。令 $m=\max\{1,\lceil 2v/(a\varepsilon)\rceil\}$，则对 $n\ge m$，中心偏移至多 $\varepsilon/2$。用第 1.3 节的四次幂展开，得

$$
\mathbb P(|\bar X_n-\mu|>\varepsilon)
\le n\,\mathbb P(|\xi_1|>an)
  +\frac{256\,\mathbb E[\xi_1^4\mathbf1_{\{|\xi_1|\le an\}}]}{\varepsilon^4 n^3}
  +\frac{48v^2}{\varepsilon^4 n^2}.
$$

小于 $m$ 的指标至多贡献 $\lceil 2v/(a\varepsilon)\rceil$，这是为控制截断偏移而预留的项。第一个概率项来自一行中至少一个读数越过截断线，对全部 $n$ 求和至多 $v/a^2$。对第 1.2 节的截断四阶矩估计使用 $Y=|\xi_1|/a$ 再乘 $a^4$，得到

$$
\sum_{n\ge1}n^{-3}\mathbb E[\xi_1^4\mathbf1_{\{|\xi_1|\le an\}}]
\le \tfrac32 a^2 v.
$$

最后以 $1+\int_1^\infty t^{-2}\,dt=2$ 约束 $\sum n^{-2}$。所以最后两项求和至多 $(384a^2v+96v^2)/\varepsilon^4$，合并即为题设上界。

</div>

## 第二章

<div data-mb-solution="solve-complete-ch02-ex01" data-mb-for="complete-ch02-ex01">

**习题 2.1 解。** 四种有序符号对等可能。当两个符号相同时，$|T_2|=2$、$M_2=2$。符号相反时，$|T_2|=0$、$M_2=1$，因为第一次的绝对值必为 $1$。故 $t=1/2$ 时两种概率分别为 $1$ 和 $1/2$，第一种恰为第二种的两倍。任何普遍常数都至少为 $2$。$t=1$ 时两种概率都为 $1/2$，因为只有同号两种结果严格越过门槛。

</div>

<div data-mb-solution="solve-complete-ch02-ex02" data-mb-for="complete-ch02-ex02">

**习题 2.2 解。** 从两个非对角结果得到 $\mathbb P(D=4)=\mathbb P(D=-4)=3/16$。同值结果的概率为 $(3/4)^2+(1/4)^2=5/8$，贡献 $D=0$。所以 $\mathbb E D^2=16\cdot(6/16)=6$。四个独立拷贝的最大绝对值至多 $3$ 当且仅当它们全为零，所求概率为 $1-(5/8)^4=3471/4096$。

在 $X'=X$ 的安排下，两项配对的联合分布全集中在对角线上，两个非对角结果的概率变成零。因此 $D$ 恒为零，二阶矩及所求最大值概率也都为零。

</div>

<div data-mb-solution="solve-complete-ch02-ex03" data-mb-for="complete-ch02-ex03">

**习题 2.3 解。** 对固定 $r\ge1$ 写 $r^2=\int_0^r 2t\,dt$，再用非负积分换序，得到

$$
\mathbb E X^2=\mathbb E R^2=1+2\int_1^\infty t^{1-p}\,dt.
$$

这在且仅在 $p>2$ 时有限。此时 $X$ 可积且对称，均值为零，故定理给出完全收敛到零。

对所有 $p>0$，对称读数的单项尾部是 $p_n=\mathbb P(|X|>2n)=(2n)^{-p}$。由第 2.1 节，

$$
\mathbb P(|\bar X_n|>1)
\ge \tfrac12[1-(1-p_n)^n]
\ge \tfrac12\,\frac{n p_n}{1+n p_n}
\ge \tfrac14\min\{1,2^{-p}n^{1-p}\}.
$$

当 $p\le1$ 时，下界至少为 $2^{-p}/4$，故在门槛 $1$ 处已经无法依概率趋于零。当 $1<p\le2$ 时，下界为 $2^{-p}n^{1-p}/4$，对应的概率级数发散。另一方面，对 $1<p\le2$，$\mathbb E|X|=1+\int_1^\infty t^{-p}\,dt<\infty$，且 $\mathbb EX=0$。第 2.3 节所引的可积独立同分布强律仍给出嵌套样本均值几乎必然趋于零。

</div>

<div data-mb-solution="solve-complete-ch02-ex04" data-mb-for="complete-ch02-ex04">

**习题 2.4 解。** 因 $\bar X_n\in[-1,1]$，事件 $|\bar X_n-1/2|>3/4$ 等价于 $\bar X_n<-1/4$，它包含在 $\{|\bar X_n|>1/4\}$ 中。第 1 章的充分性用于均值 $0$ 给出后者概率可和。

若 $|\bar X_n|<1/4$，则 $|\bar X_n-1/2|>1/4$。由 $\operatorname{Var}(\bar X_n)=1/n$，切比雪夫不等式给出 $\mathbb P(|\bar X_n|\ge1/4)\le16/n$，所以较小阈值的越线概率趋于 $1$。单条误差线可和与有限二阶矩相容。要由收敛定义锁定中心，定理使用每一个正阈值的可和性。

</div>

<div data-mb-solution="solve-complete-ch02-ex05" data-mb-for="complete-ch02-ex05">

**习题 2.5 解。** 记 $p_n=\mathbb P(A_n)$，$\mu_{m,N}=\mathbb E K_{m,N}=\sum_{n=m}^N p_n$。两两独立使不同指标的协方差为零，故

$$
\operatorname{Var}(K_{m,N})=\sum_{n=m}^N p_n(1-p_n)\le\mu_{m,N}.
$$

固定 $m$ 时 $\mu_{m,N}\to\infty$。在 $\mu_{m,N}>0$ 时，$K_{m,N}=0$ 意味与期望相差 $\mu_{m,N}$，用切比雪夫不等式可得 $\mathbb P(K_{m,N}=0)\le1/\mu_{m,N}\to0$。事件 $\{K_{m,N}=0\}$ 随 $N$ 单调减少，其交集表示从 $m$ 起一次也未发生。每个这样的交集概率为零，因此仅有限次发生的事件作为对 $m$ 的可数并集，也有概率零。

用第 2.3 节分布和 $A_n=\{|Z_n|>1\}$，每一行同样的联合分布保证 $\sum_n p_n=\infty$。如果各行的 $\sigma$-代数两两独立，则各 $A_n$ 两两独立，以上估计给出几乎必然无穷多行越过 $1$。

</div>
