# 第九十章 Schröder 小偏差条件下的种群规模与首次分枝时间

第80至89章研究谱分枝极限 $W$ 的近零分布、周期密度和复阶矩，但这些结论尚未直接描述造成很小 $W$ 的分枝历史。对于具有一次后代概率的 Schröder 情形，最直观的机制是早期长时间没有分枝。本章在事件 $W\le\mu^{-n}v$ 下研究第 $n$ 代附近的条件种群分布，并严格给出首次分枝时间相对于 $n$ 的整数偏移极限，以及其左右尾部精确首项。

## 90.1 条件种群与极限测度表示

保留第77至89章的设定：$Z_0=1$，后代生成函数 $P(z)=\sum_{j=1}^m p_jz^j$，$p=p_1\in(0,1)$，$\mu=P'(1)>1$，$\beta=-\log p/\log\mu>0$。分枝极限 $W=\lim_{n\to\infty}Z_n/\mu^n$ 几乎处处严格正，$\mathbb EW=1$。令 $\mathcal F_n$ 为前 $n$ 代信息，$\nu$ 为 $W$ 的分布，$F_j(x)=\nu^{*j}([0,x])$（$j\ge1$），$F_1=F_W$。根据分枝独立性，给定 $\mathcal F_n$ 时，$W$ 的条件分布为 $\mu^{-n}$ 乘 $Z_n$ 个独立 $W$ 的和。

记第80章的 Schröder 归一化系数和极限测度

$$
a_{n,j}=p^{-n}\mathbb P(Z_n=j)\uparrow a_j,\quad
K(z)=\sum_{j\ge1}a_jz^j,\quad
\sigma=\sum_{j\ge1}a_j\nu^{*j},\quad H(v)=\sigma([0,v]).
$$

其中 $a_1=1$，$K(z)<\infty$ 于 $0\le z<1$，且对 $v>0$，$H(v)>0$。尺度关系为 $H(\mu v)=p^{-1}H(v)$，并有 $p^{-n}F_1(\mu^{-n}v)\uparrow H(v)$。

对固定 $v>0$ 定义稀有事件 $E_n(v)=\{W\le\mu^{-n}v\}$。它对每个 $n$ 都有严格正概率。若整数 $\ell$ 固定且 $n+\ell\ge0$，利用分枝性质得准确等式

$$
\mathbb P(Z_{n+\ell}=j,E_n(v))
=p^{n+\ell}a_{n+\ell,j}F_j(\mu^\ell v).
$$

因为给定 $Z_{n+\ell}=j$，$\mu^{n+\ell}W$ 是 $j$ 个独立极限的和，阈值恰为 $\mu^\ell v$。

## 90.2 条件种群的全变差与矩极限

**定理（临界窗口的种群边际）。** 对任意固定整数 $\ell$，$Z_{n+\ell}$ 在事件 $E_n(v)$ 下的条件分布随 $n\to\infty$ 按全变差收敛到

$$
\boxed{\pi_{v,\ell}(j)=\frac{p^\ell a_j F_j(\mu^\ell v)}{H(v)},\qquad j\ge1.}
$$

并且任意固定非负实阶矩收敛；更强地，存在 $b>1$（可依赖固定 $\ell,v$），使带权差 $\sum_{j\ge1}b^j|\mathbb P(Z_{n+\ell}=j\mid E_n(v))-\pi_{v,\ell}(j)|\to0$。对 $v$ 属于任意固定正紧区间，这个收敛可一致化。

**证明。** 首先每个 $j$ 的条件质量由上一节准确等式及分母 $p^{-n}F_1(\mu^{-n}v)\to H(v)$ 直接收敛到所述值。其总和为

$$
\sum_j \pi_{v,\ell}(j)=p^\ell H(\mu^\ell v)/H(v)=1.
$$

选择任意 $t>0$。由于 $W>0$，$L(t)=\mathbb E e^{-tW}\in(0,1)$，Markov 不等式给

$$
F_j(\mu^\ell v)\le e^{t\mu^\ell v}L(t)^j.
$$

若 $v\in[v_0,v_1]$、$0<v_0\le v_1<\infty$，分母 $p^{-n}F_1(\mu^{-n}v)\ge p^{-n}F_1(\mu^{-n}v_0)$，足够大 $n$ 后统一大于 $H(v_0)/2>0$。于是所有条件质量及极限质量均由 $C a_jL(t)^j$ 控制，选择 $b>1$ 使 $bL(t)<1$，则 $\sum b^j a_j L(t)^j=K(bL(t))<\infty$。

对固定 $j$，系数 $a_{n+\ell,j}\to a_j$，分母因第80章 Dini 一致收敛结论在 $[v_0,v_1]$ 一致趋于 $H(v)$，而 $F_j$ 有界。故有限个 $j$ 的质量差可一致变小，再以所给绝对可和主控处理尾部，证明带权全变差结论。任意固定非负幂 $j^k$ 可被常数乘 $b^j$ 控制，故矩收敛。

因此在阈值正好为 $\mu^{-n}v$ 的小偏差机制中，$n$ 代附近的种群数通常是有限随机量，而非无条件的 $\mu^n$ 数量级。这里的条件分布为谱分枝表示自身的事件条件化，不声称原始布尔变量具有这种物理生殖过程。

## 90.3 首次分枝时间的整数偏移

定义首次真正分枝的代数

$$
\tau=\inf\{k\ge0:Z_{k+1}>1\}.
$$

由于每个个体至少一个后代，$\{\tau\ge h\}=\{Z_h=1\}$ 对所有整数 $h\ge0$ 成立。无条件时 $\mathbb P(\tau\ge h)=p^h$，是从零开始的几何等待时间。

在条件事件中，取固定整数 $\ell$，对足够大 $n$，

$$
\mathbb P(\tau-n\ge\ell\mid E_n(v))
=\frac{p^{n+\ell}F_1(\mu^\ell v)}{F_1(\mu^{-n}v)}
\longrightarrow
S_v(\ell):=\frac{p^\ell F_1(\mu^\ell v)}{H(v)} .
$$

这也是第90.2节边际 $\pi_{v,\ell}(1)$，因为 $a_1=1$。为确认 $S_v$ 真给出整数值概率的尾部，需要验证两端。先看 $\ell\to+\infty$，由 $F_1(\mu^\ell v)\to1$、$p^\ell\to0$，$S_v(\ell)\to0$。再看 $\ell\to-\infty$，第80章的尺度极限给

$$
p^\ell F_1(\mu^\ell v)\longrightarrow H(v),
$$

即 $S_v(\ell)\to1$。单调性来自各有限 $n$ 的尾概率极限，或者由分枝方程直接得到

$$
S_v(\ell)-S_v(\ell+1)=
\frac{p^\ell}{H(v)}\sum_{j\ge2}p_j F_j(\mu^{\ell+1}v)>0 .
$$

最后严格大于零是因为存在某个 $j\ge2$ 的 $p_j>0$，且各 $F_j(x)>0$ 对 $x>0$（所有 $j$ 个 $W$ 都小于 $x/j$ 具有正概率）。所以存在一个整数值随机变量 $D_v$，其概率质量由上述相邻尾之差给出，且每个整数质量严格正。固定整数 $\ell$ 的条件质量趋于相应差；因极限总质量一，得到 $\tau-n$ 的条件分布全变差收敛至 $D_v$。首次分枝时间集中在 $n$ 附近的有界整数窗口，而不是简单地总在恰好第 $n$ 代。

## 90.4 两端尾部的精确数量级

右尾由上一节公式直接得到

$$
\mathbb P(D_v\ge\ell)=S_v(\ell)\sim p^\ell/H(v),\qquad \ell\to+\infty .
$$

左尾则使用第87章精确的首个非零修正。令 $k\ge2$ 是最小满足 $p_k>0$ 的后代数，$a_k^{\rm Sch}>0$ 为 Schröder Taylor 系数（正是 $a_k$，加上标只是强调来源）。第87章给

$$
\frac{F_1(x)}{H(x)}
=1-a_k^{\rm Sch}x^{(k-1)\beta}\frac{B_k(x)}{B_1(x)}+O(x^{k\beta}) .
$$

其中 $H(x)=x^\beta B_1(x)$，各 $B_j$ 严格正且乘法周期 $\mu$。代入 $x=\mu^\ell v$、$H(\mu^\ell v)=p^{-\ell}H(v)$，得到

$$
\boxed{\mathbb P(D_v<\ell)
= a_k^{\rm Sch}v^{(k-1)\beta}\frac{B_k(v)}{B_1(v)}p^{-(k-1)\ell}
+O(p^{-k\ell}),\qquad\ell\to-\infty .}
$$

其中 $p^{-\ell}\to0$ 对 $\ell\to-\infty$ 成立，所以左尾主项严格正且衰减阶为 $(k-1)$ 倍的指数速率。若允许二个后代（$k=2$），两端的几何指数大小相同；若最小真正分枝后代数大于二，则左尾指数衰减更快。两端均为指数尾，因此 $D_v$ 的任意固定正整数绝对矩有限。

尺度参数也满足离散平移关系：

$$
S_{\mu v}(\ell)=\frac{p^\ell F_1(\mu^{\ell+1}v)}{p^{-1}H(v)}
=S_v(\ell+1).
$$

故 $D_{\mu v}\stackrel d=D_v-1$。连续阈值参数每扩大一个乘法周期，对应首次分枝偏移的整数平移；基本区间 $v\in[1,\mu)$ 已描述全部可能的周期条件形状。

## 习题

<div data-mb-exercise="ch90-ex01">

详细推导 $\mathbb P(Z_{n+\ell}=j,E_n(v))$ 的准确表达，说明 $\ell<0$ 时对 $n$ 的限制，并核对极限条件种群概率的总和为一。

</div>
<div data-mb-exercise="ch90-ex02">

利用 $F_j(a)\le e^{ta}L(t)^j$ 及 $K$ 的有限半径信息，给出固定正紧区间上带指数权重的条件全变差收敛证明；为什么普通逐点收敛本身不足以控制任意高阶矩？

</div>
<div data-mb-exercise="ch90-ex03">

证明 $\{\tau\ge h\}=\{Z_h=1\}$，再推导 $S_v(\ell)$ 及其相邻差，证明 $D_v$ 的每个整数质量都严格为正。

</div>
<div data-mb-exercise="ch90-ex04">

取后代生成函数 $P(z)=3z/4+z^3/4$，求左右尾指数的比值及左尾首个非零修正中的 Schröder 系数。

</div>
<div data-mb-exercise="ch90-ex05">

从尺度关系推出 $D_{\mu v}\stackrel d=D_v-1$，并给出其所有固定阶绝对矩有限的证明。

</div>

[本章习题解答](SOLUTIONS.md#第九十章)
