# 第四十一章　从极限序数往下走，究竟该往哪一级走

一个后继序数有唯一的直接前一级，但 $\omega$ 无法减一来得到“最后一个有限序数”。若要用序数计算下降过程的步数，必须为每个极限点写出一列逼近它的可选级，并规定本次取哪一级。不同选择会改变自然数输出；下面把一套可算的选择和 Goodstein 的借位规则区分开来。

## 41.1 在末项里只拆掉一个副本

沿用[第四十章](40_hereditary_bases_and_goodstein_descent.md)的 $\varepsilon_0$ 与 Cantor 正规形。给定非零极限序数 $\lambda<\varepsilon_0$，其末项指数必大于零。只从最末项的系数中拿掉一个 $\omega^\beta$ 的副本，把剩余正规形记作 $\gamma$，即 $\lambda=\gamma+\omega^\beta$ 且 $\beta>0$。若末项系数本来为三，就应在 $\gamma$ 中留下两个副本，不是把整个最末项删除。

对每个整数 $n\ge1$，定义
$$
 \lambda[n]=
 \begin{cases}
   \gamma+\omega^\eta n,& \beta=\eta+1,\\
   \gamma+\omega^{\beta[n]},&\beta\text{ 是非零极限}.
 \end{cases}
 \tag{41.1}
$$
第二种情况先固定这个指数 $\beta$，递归调用的是它的第 $n$ 项，而不是把所有较小序数各取一项。递归只进入原正规形的指数子树，深度因此减小，定义良好。

**命题 41.1。** 对每个固定的非零极限 $\lambda<\varepsilon_0$，序列 $\lambda[1],\lambda[2],\ldots$ 严格递增，且 $\sup_{n\ge1}\lambda[n]=\lambda$。

**证明。** 若 $\beta=\eta+1$，有限倍数 $\omega^\eta n$ 严格递增，上确界为 $\omega^\eta\cdot\omega=\omega^{\eta+1}$；在右边取上确界与左加固定 $\gamma$ 相容。若 $\beta$ 本身为极限，按指数子树归纳，$\beta[n]$ 严格递增并上趋 $\beta$。施以右指数连续的 $\omega^{(-)}$ 再左加 $\gamma$，仍严格递增，上确界为 $\gamma+\omega^\beta$。两个情形都给每一项严格小于 $\lambda$。$\square$

例如
$$
 \omega[n]=n,\qquad
 (\omega\cdot2)[n]=\omega+n,\qquad
 (\omega^2)[n]=\omega n,\qquad
 (\omega^\omega)[n]=\omega^n .
 \tag{41.2}
$$
最后一个例子先在指数 $\omega$ 里读第 $n$ 项，所得是 $n$，再作外层的 $\omega$ 次幂；它不是把整个 $\omega^\omega$ 乘一个系数。

## 41.2 一个受基本序列控制的自然数函数

对固定序数 $0\le\alpha<\varepsilon_0$ 和整数 $n\ge1$ 定义 Hardy 函数
$$
 H_0(n)=n,\qquad
 H_{\alpha+1}(n)=H_\alpha(n+1),\qquad
 H_\lambda(n)=H_{\lambda[n]}(n)\quad(\lambda\text{ 是非零极限}).
 \tag{41.3}
$$
直接看成状态 $(\alpha,n)$ 的递降：后继阶段把序数减一步，同时把自然数读数加一；极限阶段换到第 $n$ 项，不改读数。两种更新的第一坐标都严格减小，因此流程必经有限步到序数零，输出自然数读数。这里同时持有两个状态量，但终止证明只用第一坐标；有限步数与输出值并不是同一个量。

**命题 41.2。** 对 $k\in\mathbb N_0$、$n\ge1$，
$$
 H_k(n)=n+k,\qquad H_{\omega\cdot k}(n)=2^k n,\qquad
 H_{\omega^2}(n)=n\,2^n .
 \tag{41.4}
$$

**证明。** 反复执行后继规则，给任一 $\alpha$ 与有限 $k$ 的恒等式 $H_{\alpha+k}(n)=H_\alpha(n+k)$，特别是第一式。固定 $k$ 后，极限基本序列给 $(\omega\cdot(k+1))[n]=\omega\cdot k+n$，故
$$
 H_{\omega\cdot(k+1)}(n)=H_{\omega\cdot k+n}(n)
                       =H_{\omega\cdot k}(2n).
$$
在 $k$ 上归纳便得第二式。$\omega^2$ 的第 $n$ 项为 $\omega\cdot n$，把递归转到该项后用第二式即可。$\square$

不能因此说“固定 $n$，$\alpha$ 越大 $H_\alpha(n)$ 就越大”：例如固定 $n$ 后取整数 $k>n$，虽 $k<\omega$，却有 $H_k(n)=n+k>2n=H_\omega(n)$。极限阶段实际使用哪一个 $n$ 级逼近，不能从序数比大小中省略。

## 41.3 与 Goodstein 借位的关系及区别

若 Goodstein 表达末尾有限系数为正，换底后减一只把那个系数减一，对应一次序数后继下降。原序数是极限时，自然数的减一则要沿新底的数字借位，通常不恰等于某个按 (41.1) 选出的下一项。例如从底 $b\ge3$ 的整数 $b^2$ 开始，换到 $c\ge b$ 后减一，得到 $c^2-1=(c-1)c+(c-1)$；其新序数值为 $\omega(c-1)+(c-1)$。于是
$$
 (\omega^2)[c-1]\ <\ \omega(c-1)+(c-1)\ <\ (\omega^2)[c].
 \tag{41.5}
$$
两种下降的共同点是都严格往下走；不同点是选择的那一级由不同规则控制。式 (41.4) 只计算 (41.3) 的输出，不是把 Goodstein 的步数偷换成 Hardy 值。

## 习题

<div data-mb-exercise="ch41-ex01">

**41.1** 对 $\lambda=\omega^3\cdot2+\omega^2\cdot3$，写出 (41.1) 要固定的 $\gamma,\beta$，然后求 $\lambda[n]$。若有人把整个末项删掉，所得序列会趋向哪里？

</div>

<div data-mb-exercise="ch41-ex02">

**41.2** 分别计算 $(\omega^{\omega+1})[n]$ 和 $(\omega^{\omega^2})[n]$。说明两式的外层幂相似，为什么却应当用 (41.1) 的不同分支计算。

</div>

<div data-mb-exercise="ch41-ex03">

**41.3** 计算 $H_{\omega+3}(4)$、$H_{\omega\cdot2+1}(4)$ 和 $H_{\omega^2}(4)$。比较第一个与最后一个，指出各自在何时、用什么自然数读数触发换层。

</div>

<div data-mb-exercise="ch41-ex04">

**41.4** 对固定起始状态 $(\alpha,n)$，证明 $H_\alpha(n)-n$ 恰是流程中后继下降的次数，却未必是下降总次数。从 $(\omega,2)$ 开始逐步列证。

</div>

<div data-mb-exercise="ch41-ex05">

**41.5** 对任一固定 $n\ge1$ 都找 $\alpha<\beta$ 使 $H_\alpha(n)>H_\beta(n)$，可以选 $\alpha$ 有限、$\beta$ 极限。用这个反例说明为什么即使两种下降的第一步落在不同序数，也不能只按那个序数比较两流程的输出。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)
