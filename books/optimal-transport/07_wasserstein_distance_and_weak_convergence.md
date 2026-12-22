# 第七章　Wasserstein 距离怎样读出弱收敛

每隔一段距离在纸上取一个点，把这一小段的质量都交给中点。原来的质量摊在整张纸上，新的质量只落在有限多个点；两份分布甚至没有任何共同的正质量部分。但网格加细后，把每份质量搬到自己的中点，路程可以变得很短。Wasserstein 距离把这种“几乎没搬多远”与“仍落在完全不同的集合上”区别开来。

在紧空间上，这个距离也恰好读出连续测试函数所看到的收敛。先要确认的是，有限空间上的度量定理怎样通过网格传到连续空间；然后才能用对偶把一次最优搬运改写成一类统一的测试。

## 7.1　共用一个网格就能传递三角不等式

设 $(K,d)$ 是非空紧度量空间，取实数 $1\le p<\infty$。沿用[第六章](06_compact_transport_quantization_and_duality.md)的耦合与最优计划，定义
$$
W_p(\mu,\nu)=
\left(\min_{\pi\in\Pi(\mu,\nu)}\int_{K\times K}d(x,y)^p\,d\pi(x,y)\right)^{1/p}
\qquad(\mu,\nu\in\mathcal P(K)).
\tag{7.1}
$$
费用 $d^p$ 连续，最小值可以取得。即使在证明三角不等式之前，也可以用有限网格把 $W_p$ 的误差控制在实际搬运距离的尺度上，而不是把费用差直接开 $p$ 次根。

**引理 7.1（距离的网格误差）。** 设 Borel 映射 $T:K\to A\subset K$ 的像为有限集，且 $d(x,T(x))\le\varepsilon$ 对每个 $x$ 成立。有限集 $A$ 取原度量的限制。则
$$
\big|W_p(\mu,\nu)-W_p(T_\#\mu,T_\#\nu)\big|\le 2\varepsilon .
\tag{7.2}
$$

**证明。** 在任何 $(x,y)$ 上，三角不等式给出
$$
|d(x,y)-d(T(x),T(y))|\le d(x,T(x))+d(y,T(y))\le2\varepsilon.
$$
先在一份原问题最优计划 $\pi$ 上使用这个估计。推前计划在网格上可行，且由概率测度上的 Minkowski 不等式，$\|d(T(x),T(y))\|_{L^p(\pi)}\le\|d(x,y)\|_{L^p(\pi)}+2\varepsilon$，得到一个方向。反过来，将有限最优表按第六章的 (6.2) 抬升到原边缘上。在抬升的概率下，$d(T(x),T(y))$ 的 $L^p$ 范数正是有限最优距离，且 $d(x,y)$ 的 $L^p$ 范数至多比它多 $2\varepsilon$，得到另一个方向。注意这两步只用了 $K$ 上的逐点三角不等式，并未假定 $W_p$ 已满足三角不等式。

**定理 7.2（紧空间上的 $W_p$ 是度量）。** 式 (7.1) 是 $\mathcal P(K)$ 上的一个度量。若 $D=\operatorname{diam}(K)>0$，还有
$$
W_1(\mu,\nu)\le W_p(\mu,\nu),\qquad
W_p(\mu,\nu)^p\le D^{p-1}W_1(\mu,\nu).
\tag{7.3}
$$
单点空间只含一个概率测度，所有距离为零。

**证明。** 对称性来自交换两个坐标，非负性来自费用非负。相同测度可用 $x\mapsto(x,x)$ 推前的对角计划，距离为零；若距离为零，则最优计划的 $d^p$ 积分为零，只能集中在对角线上，两边缘因而相等。

对三份测度 $\mu,\nu,\lambda$ 取同一张半径为 $\varepsilon$ 的有限网格和映射 $T$。第三章证明了有限空间上的三角不等式，故由 (7.2) 逐项得到
$$
\begin{aligned}
W_p(\mu,\lambda)
&\le W_p(T_\#\mu,T_\#\lambda)+2\varepsilon\\
&\le W_p(T_\#\mu,T_\#\nu)+W_p(T_\#\nu,T_\#\lambda)+2\varepsilon\\
&\le W_p(\mu,\nu)+W_p(\nu,\lambda)+6\varepsilon .
\end{aligned}
$$
紧性允许 $\varepsilon$ 任意小，得所求。最后，在单位总质量下 $\int d\,d\pi\le(\int d^p\,d\pi)^{1/p}$，用 $W_p$ 的最优计划给出第一条 (7.3)。在 $W_1$ 的最优计划上用 $d^p\le D^{p-1}d$，给出第二条。

这里没有在连续中转点上逐点除以边缘质量。大部分中转点的单点质量可能为零；共用网格把有限拼接用在它真正有定义的地方，再用误差界取极限。

## 7.2　当费用是距离时，只需一个势

称实函数 $f$ 是 $1$-Lipschitz 的，若任意 $x,y$ 都满足 $|f(x)-f(y)|\le d(x,y)$。此时 $(f,-f)$ 就是距离费用的可行双势，因此这样的测试函数能给出 $W_1$ 的下界。重要的是反过来：所有可行双势所能给出的最佳下界，不比这类单势更多。

**定理 7.3（Kantorovich–Rubinstein 公式，紧空间）。**
$$
W_1(\mu,\nu)=\max_{\operatorname{Lip}(f)\le1}
\left(\int f\,d\mu-\int f\,d\nu\right).
\tag{7.4}
$$
测试函数限定在 $f(x_0)=0$（$x_0$ 为任一固定点），或者把括号内取绝对值，都不改变最大值。

**证明。** 每个 $1$-Lipschitz 的 $f$ 都满足 $f(x)-f(y)\le d(x,y)$，故所给差值不超过 $W_1$。由定理 6.5，距离费用有一对最优连续势 $(u,v)$。令
$$
f(x)=\min_{y\in K}(d(x,y)-v(y)).
$$
每个取最小值的候选函数关于 $x$ 都是 $1$-Lipschitz；用同一个 Lipschitz 界对取最小值的两侧比较，知 $f$ 也是。原可行性给出 $f(x)\ge u(x)$，而在求 $f(y)$ 时可以选择 $y$ 本身，故 $f(y)\le-v(y)$。因此
$$
\int f\,d\mu-\int f\,d\nu
\ge\int u\,d\mu+\int v\,d\nu=W_1(\mu,\nu).
$$
这就证明该单势达到最大值。给 $f$ 减去常数不改变积分差，因为双方都是概率；而测试集在取相反数下不变，故绝对值版相同。

**例 7.4（中点网格的精确距离）。** 在 $[0,1]$ 上令 $\mu$ 为均匀概率，令 $\nu_N$ 在 $N$ 个等长小段的中点各放质量 $1/N$，中点集记为 $A_N$。任意可行计划的终点几乎必然在 $A_N$，故每份质量至少付 $\operatorname{dist}(x,A_N)^p$。把每段送到自己的中点，恰好满足目标边缘，而且实现了该下界。于是
$$
W_p(\mu,\nu_N)^p
= N\cdot 2\int_0^{1/(2N)} r^p\,dr
=\frac{1}{(p+1)(2N)^p}.
\tag{7.5}
$$
当 $p=1$ 时，$f(x)=\operatorname{dist}(x,A_N)$ 也是达到最大值的单势：它在 $\nu_N$ 的支集为零，对 $\mu$ 的积分正是 $1/(4N)$。与此同时，整个 $A_N$ 的质量在 $\nu_N$ 下为一、在 $\mu$ 下为零，所以全变差距离为一。Wasserstein 收敛并不要求点的质量逐项靠拢。

## 7.3　为何连续测试就足以控制搬运距离

**定理 7.5（紧空间上弱收敛等同于 Wasserstein 收敛）。** 设 $\mu_j,\mu\in\mathcal P(K)$，$1\le p<\infty$。则
$$
\mu_j\rightharpoonup\mu\quad\Longleftrightarrow\quad W_p(\mu_j,\mu)\longrightarrow0 .
\tag{7.6}
$$
此外 $\mathcal P(K)$ 在 $W_p$ 度量下紧，因而完备。

**证明。** 由 (7.3)（单点情形显然），只需证明 $p=1$ 时的等价。先设 $W_1(\mu_j,\mu)\to0$。对 $g\in C(K)$，记 $\omega_g(r)=\sup_{d(x,y)\le r}|g(x)-g(y)|$。在任意 $W_1$ 的最优计划下，距离大于 $r>0$ 的那部分质量至多为 $W_1/r$，因为它每单位质量的费用至少为 $r$。把测试积分分开估计，得到
$$
\left|\int g\,d\mu_j-\int g\,d\mu\right|
\le \omega_g(r)+2\|g\|_\infty\,W_1(\mu_j,\mu)/r.
\tag{7.7}
$$
先固定 $r$ 令 $j\to\infty$，再令 $r\downarrow0$，由一致连续性得弱收敛。

反过来设弱收敛成立。对所有 $1$-Lipschitz 的函数都取归一化 $f(x_0)=0$，则 $|f(x)|\le D$，且它们共享连续模 $r\mapsto r$。因此这一测试集在一致范数下有有限 $\varepsilon$-网，中心可以选自测试集本身。具体说，任给一列这类函数，在可数稠密点逐点取对角子序列，由公共连续模及有限覆盖传成一致 Cauchy，极限仍在测试集；若没有有限 $\varepsilon$-网，就能递次选出任意两项距离大于 $\varepsilon$ 的序列，与此矛盾。

取这样的有限网 $f_1,\ldots,f_m$。对任意归一化测试 $f$，可找到一致距离至多 $\varepsilon$ 的 $f_i$，而两个积分的误差之和至多 $2\varepsilon$。由 (7.4) 得
$$
W_1(\mu_j,\mu)\le
\max_{1\le i\le m}\left|\int f_i\,d\mu_j-\int f_i\,d\mu\right|+2\varepsilon.
$$
固定网格后，最大值由弱收敛趋于零；再缩小 $\varepsilon$，即有 $W_1\to0$。

最后，引理 6.2 给出任一概率测度序列都有一个弱收敛子序列，(7.6) 将它传为 $W_p$ 收敛。因此这个度量空间序列紧，也即紧。特别地，任何 $W_p$-Cauchy 序列都有一个收敛子序列，三角不等式将收敛传给全序列，故完备。

紧空间假设使所有路程有统一上界。若空间不紧，弱收敛仍只检验有界连续函数；把很少的质量送到很远的地方，连续测试可能几乎看不见，按距离的 $p$ 次方计价却不一定可以忽略。最后一题给出这个差别的一个精确算例。

## 习题

<div data-mb-exercise="ch07-ex01">

**练习 7.1（两点上的两个比较式）。** 设 $K=\{a,b\}$，$d(a,b)=D>0$，取 $\mu=s\delta_a+(1-s)\delta_b$ 与 $\nu=t\delta_a+(1-t)\delta_b$，$s,t\in[0,1]$。求 $W_p$，给出一个达到 $W_1$ 公式的 $1$-Lipschitz 测试函数，并说明 (7.3) 的第二条什么时候能取等号。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2（观察映射改变了空间）。** 设 $F:K\to Z$ 是两紧度量空间之间的 $L$-Lipschitz 映射，$L\ge0$。证明 $W_p(F_\#\mu,F_\#\nu)\le L W_p(\mu,\nu)$。再给出一个从 $[0,1]$ 到两点度量空间的 Borel 映射，说明若没有连续性，推前不一定保持弱收敛。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3（什么时候不连续的事件也能比较）。** 对非空闭集 $F\subseteq K$ 与 $r>0$，令 $F^{[r]}=\{x:\operatorname{dist}(x,F)\le r\}$。证明 $\mu_j(F)\le\mu(F^{[r]})+W_1(\mu_j,\mu)/r$。进一步证明若 $\mu_j\rightharpoonup\mu$ 且 Borel 集 $B$ 的边界满足 $\mu(\partial B)=0$，则 $\mu_j(B)\to\mu(B)$。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4（有理分布为何已经稠密）。** 在 $K$ 选一个可数稠密集 $A$。证明支集为 $A$ 的有限子集、各原子权重为非负有理数的概率测度，组成一个 $W_p$-稠密的可数集。需要给出质量权重的近似与其搬运费用上界，而不只逼近原子位置。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5（有一点质量走得很远）。** 在实直线上固定 $1\le p<\infty$，取 $\mu_n=(1-1/n)\delta_0+(1/n)\delta_{n^{1/p}}$。直接检验 $\mu_n\rightharpoonup\delta_0$，再计算 $W_p(\mu_n,\delta_0)$。若 $1\le q<p$，求 $W_q(\mu_n,\delta_0)$ 的极限。为本题可直接按 (7.1) 计算这些特定测度之间的费用，不需要一般非紧空间的度量定理。

</div>

[查看本章题解](SOLUTIONS.md)
