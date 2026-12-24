# 第八十一章 谱分枝的极端后代事件与伸缩指数双边尾

在没有一次谱权重的情形中，第79章得到近零概率的伸缩指数上界。现在我们用整棵树持续选择最小后代数的事件构造反向估计，证明这一幂指数具有正确量级。类似地，选择最大后代数的事件能够制造极大的分枝极限；再结合矩母函数的生成多项式迭代，得到无穷端的双边伸缩指数尾。两类尾的指数分别由最小与最大非零谱次数决定，呈现出不同的极端事件机制。

## 81.1 最小后代与近零尾下界

假设 $N$ 非确定且最小后代数 $k\ge2$，最大后代数为 $m>k$。此时 $k<\mu<m$，且 $p_k>0$。第79章给出 $\theta=\log k/\log\mu\in(0,1)$，并证明存在 $c_0>0$ 使对充分小 $x>0$，

$$
\mathbb P(W\le x)\le\exp[-c_0x^{-\theta/(1-\theta)}].
$$

反向，考虑直到第 $n$ 代之前每个个体恰产生 $k$ 个后代的事件 $E_n$。由于各个体独立生育，事件概率为

$$
\mathbb P(E_n)=p_k^{1+k+\cdots+k^{n-1}}=
p_k^{(k^n-1)/(k-1)}.
$$

条件于该事件，$W$ 的分布为 $\mu^{-n}\sum_{\ell=1}^{k^n}W_\ell$，其均值 $(k/\mu)^n$。由 Markov 不等式，条件概率至少 $1/2$ 使 $W\le2(k/\mu)^n$。取满足 $2(k/\mu)^n\le x$ 的最小整数 $n$。令 $a=\mu/k>1$，则

$$
\log_a(2/x)\le n<1+\log_a(2/x),\qquad
k^n\le k(2/x)^{\log k/\log a}.
$$

由于 $\log k/\log(\mu/k)=\theta/(1-\theta)$，就得到充分小 $x$ 时的反向概率界

$$
\mathbb P(W\le x)\ge\tfrac12\,p_k^{(k^n-1)/(k-1)}
\ge\exp[-C_0x^{-\theta/(1-\theta)}]
$$

对适当 $C_0>0$ 成立。联合前面的上界，$\log\mathbb P(W\le x)$ 的负值具有确切量级 $x^{-\log k/\log(\mu/k)}$。这里得到的是对数尺度的双边量级，并未证明可取同一个渐近常数或取得精确周期调制。

## 81.2 所有正指数矩的有限性

现在考虑任意非确定有限支持后代分布 $N\ge1$、均值 $\mu>1$。记 $W_n=Z_n/\mu^n$，$M_n(t)=\mathbb E e^{tW_n}$，并定义 $f(s)=\log P(e^s)$ 对 $s\ge0$。有 $f(0)=0,f'(0)=\mu$，且 $f$ 光滑。由 Taylor 估计，存在 $C>0,s_0>0$ 使 $f(s)\le\mu s+Cs^2$ 对 $0\le s\le s_0$ 成立。分枝方程给

$$
\log M_{n+1}(t)=f(\log M_n(t/\mu)),\qquad M_0(t)=e^t.
$$

取 $A>0$ 满足 $A(1-1/\mu)\ge 4C/\mu^2$，再取足够小的 $\delta>0$ 使 $A\delta/\mu\le1$、$2\delta/\mu\le s_0$。对 $0\le t\le\delta$，归纳证明 $\log M_n(t)\le t+At^2$：若第 $n$ 轮已满足，则

$$
s=\log M_n(t/\mu)\le t/\mu+A(t/\mu)^2\le 2t/\mu.
$$

因此 $\log M_{n+1}(t)\le t+At^2/\mu+4Ct^2/\mu^2\le t+At^2$。由几乎处处的 $W_n\to W$ 和 Fatou 得 $M(t)=\mathbb Ee^{tW}\le e^{t+At^2}$ 在 $[0,\delta]$ 有限。极限分枝方程（正项，允许无穷）给

$$
M(\mu t)=P(M(t)).
$$

因此从小区间反复缩放，得到 $M(t)<\infty$ 对每个有限 $t\ge0$ 成立。特别，$W$ 的任意正阶矩均有限。这给出了第77章有限二阶矩之外的实质加强。

## 81.3 矩母函数在无穷端的尺度调制

记 $\gamma=\log m/\log\mu>1$，其中 $m=\max\{j:p_j>0\}$。对于 $s\ge0$，

$$
ms+\log p_m\le f(s)\le ms.
$$

对任一 $z>1$，$P(z)>z$，故 $P^{\circ n}(z)$ 严格递增并趋于无穷（因为 $P(z)-z>0$ 对 $z>1$ 成立，不存在有限不动点）。令 $s_n=\log P^{\circ n}(z)$，则 $s_{n+1}=f(s_n)$，归一化序列 $m^{-n}s_n$ 非增，且相邻差的模不超过 $m^{-n-1}|\log p_m|$。故得到有限连续极限

$$
D_+(z)=\lim_{n\to\infty}m^{-n}\log P^{\circ n}(z),\qquad z>1.
$$

误差尾和给紧区间上的一致收敛。极限严格正：从足够大 $s_N>|\log p_m|/(m-1)$ 开始，下界递推给 $m^{-\ell}s_{N+\ell}\ge s_N+\log p_m/(m-1)>0$，故全局归一化极限也正。进一步 $D_+(P(z))=mD_+(z)$。

对 $t=\mu^n v$、$1\le v<\mu$，函数 $M(v)$ 连续且值域在 $(1,\infty)$ 的固定紧集上（连续性由指数矩有限及支配收敛），从而

$$
\frac{\log M(t)}{t^\gamma}
=v^{-\gamma}m^{-n}\log P^{\circ n}(M(v))
=v^{-\gamma}D_+(M(v))+o(1).
$$

基本区间函数连续严格正，且由 $D_+$ 的函数方程两端相容。因此存在连续的正周期函数 $B_+(t)$，$B_+(\mu t)=B_+(t)$，使 $\log M(t)=t^\gamma(B_+(t)+o(1))$。特别 $\log M(t)\asymp t^\gamma$。

## 81.4 无穷端的双边尾

由 $\log M(t)\le C t^\gamma$ 对充分大 $t$ 成立，对 $x$ 足够大，

$$
\mathbb P(W\ge x)\le e^{-tx}M(t)
\le\exp(-tx+Ct^\gamma).
$$

取 $t=(x/(C\gamma))^{1/(\gamma-1)}$，得到上界 $\exp[-c x^{\gamma/(\gamma-1)}]$。

反向，让最初 $n$ 代所有个体都产生恰好 $m$ 个后代，记为 $E_n^+$，其概率 $p_m^{(m^n-1)/(m-1)}$。条件下 $W=\mu^{-n}\sum_{\ell=1}^{m^n}W_\ell$ 依分布成立。因 $\mathbb EW=1$、$\operatorname{Var}(W)<\infty$，Chebyshev 给

$$
\mathbb P\left(\sum_{\ell=1}^{m^n}W_\ell\ge\frac12m^n\right)\ge1-\frac{4\operatorname{Var}(W)}{m^n}\ge\frac12
$$

对充分大 $n$ 成立。选择满足 $\frac12(m/\mu)^n\ge x$ 的最小 $n$，于是 $m^n\le m(2x)^{\log m/\log(m/\mu)}$，且 $\log m/\log(m/\mu)=\gamma/(\gamma-1)$。得到充分大 $x$ 时

$$
\boxed{\exp[-C' x^{\gamma/(\gamma-1)}]
\le \mathbb P(W\ge x)\le
\exp[-c x^{\gamma/(\gamma-1)}].}
$$

这与近零端的最小后代指数形成对应。若后代分布确定，则 $m=\mu$、$W=1$，不存在这里的 $\gamma>1$ 及伸缩指数尾。

## 81.5 习题

<div data-mb-exercise="ch81-ex01">

对最小后代数 $k\ge2$ 的非确定分布，从极小分枝事件给出近零尾下界，特别核对最小整数选择如何产生指数 $\log k/\log(\mu/k)$。

</div>

<div data-mb-exercise="ch81-ex02">

严格核对 81.2 中矩母函数的归纳常数选择，并证明 Fatou 及分枝方程给出所有有限非负参数的矩母函数有限。

</div>

<div data-mb-exercise="ch81-ex03">

证明 $D_+(z)$ 的正性与紧区间一致收敛，核对周期函数 $B_+$ 的基本区间端点相容。

</div>

<div data-mb-exercise="ch81-ex04">

对最大后代数 $m$ 的事件利用 Chebyshev 得到大尾下界，与 Chernoff 上界比较并核对指数 $\log m/\log(m/\mu)$。

</div>

<div data-mb-exercise="ch81-ex05">

对于抽象后代变量在 $2,4$ 各取概率 $1/2$ 的情形，计算近零端与无穷端的伸缩指数。这里仅作为分枝模型的计算例子，不要求它一定来自某个具体 Boolean 函数的 Fourier 谱。

</div>

[本章习题解答](SOLUTIONS.md#第八十一章)
