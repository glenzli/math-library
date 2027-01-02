# 第十八章　正则变化服务尾与平稳等待的重尾渐近式

一台服务器平均每天空出不少时间，排队过程仍可能偶尔让人等得特别久。如果服务时间有指数矩，第十七章的方法可以沿首次越界追踪这种小概率；若一小部分任务长得惊人，指数矩从一开始就不存在。此时要换一个问题：等待是否往往由许多中等服务叠出来，还是主要由异常大的一段剩余服务支撑？本章利用第七章的几何和，把两种机制分开，算出服务尾部如何经过时间抽样加厚，进而得到固定负荷下的等待尾部。

## 18.1 正则变化尾部与平稳剩余服务

对非负随机变量 $S$ 写 $\bar F(x)=\Pr(S>x)$。若它对充分大的 $x$ 为正，且对每个 $t>0$ 都有
$$
\frac{\bar F(tx)}{\bar F(x)}\longrightarrow t^{-\gamma}\quad(x\to\infty),
$$
称其尾部正则变化、指数为 $-\gamma$。这不要求 $\bar F(x)$ 恰好等于常数乘 $x^{-\gamma}$；例如再乘上对数幂也可满足同样的缩放比。

在先到先服务的 $M/G/1$ 中，设到达率为 $\lambda>0$，服务均值 $\mu=\mathbb ES\in(0,\infty)$、负荷 $\rho=\lambda\mu<1$。由[第七章](07_mg1_waiting_laplace_transform.md)命题 7.5，平稳等待时间 $W$ 的分布等于 $\sum_{i=1}^K Z_i$，其中 $\Pr(K=k)=(1-\rho)\rho^k$（$k\ge0$），$Z_i$ 独立同分布、与 $K$ 独立，且
$$
q(x)=\Pr(Z_1>x)=\frac1\mu\int_x^\infty\bar F(u)\,du .
$$
空和取零。这里的 $Z_i$ 是用平衡剩余分布构造的随机变量，不是把一段典型服务机械地除以二。

**命题 18.1（剩余服务使尾部指数少一）。** 若 $\bar F$ 正则变化指数为 $-\gamma$ 且 $\gamma>1$，则
$$
q(x)\sim \frac{x\bar F(x)}{\mu(\gamma-1)}.
$$
于是 $q$ 正则变化指数是 $-(\gamma-1)$。

**证明。** 令 $u=xt$，积分除以 $x\bar F(x)$ 后，被积函数为 $\bar F(xt)/\bar F(x)$，在每个 $t\ge1$ 上趋向 $t^{-\gamma}$。选 $0<\varepsilon<\gamma-1$。由倍增处的比值收敛，对所有充分大的 $v$，有 $\bar F(2v)/\bar F(v)\le2^{-(\gamma-\varepsilon)}$。对 $t\in[2^j,2^{j+1})$，先用单调性、再迭代倍增，得到比值至多 $2^{-j(\gamma-\varepsilon)}\le 2^{\gamma-\varepsilon}t^{-(\gamma-\varepsilon)}$。这个函数在 $[1,\infty)$ 可积，可用控制收敛，极限积分为 $1/(\gamma-1)$。最后把 $x\bar F(x)$ 分别在 $x$、$tx$ 处取比即可核对剩余尾部的指数。 $\square$

## 18.2 正则变化尾部的定长和随机和

**引理 18.2（非负正则尾随机和）。** 若非负随机变量 $Z$ 的尾 $q(x)=\Pr(Z>x)$ 正则变化指数为 $-\delta$，$\delta>0$，且 $Z_i$ 独立同分布于 $Z$，记 $A_k=\sum_{i=1}^kZ_i$。则对固定整数 $k\ge1$，$\Pr(A_k>x)\sim kq(x)$。若 $K$ 是上述独立几何计数，则
$$
\Pr(A_K>x)\sim (\mathbb E K)q(x)=\frac{\rho}{1-\rho}q(x).
$$

**证明。** 对固定 $k$，事件 $\max_i Z_i>x$ 给下界 $1-(1-q(x))^k\sim kq(x)$。$k=1$ 时结论直接成立；设 $k\ge2$，取 $h=\sqrt x$。若 $A_k>x$，则或者最大项超过 $x-h$，或者最大项超过 $x/k$、并且另有一项超过 $h/(k-1)$。因为第二种情形下，最大项以外的 $k-1$ 项之和必须大于 $h$。于是
$$
\Pr(A_k>x)\le kq(x-h)+k(k-1)q(x/k)q(h/(k-1)).
$$
单调性配上固定倍数 $(1-\varepsilon)x$ 与 $x$ 的夹逼给 $q(x-h)/q(x)\to1$。而 $q(x/k)/q(x)\to k^\delta$，另一个尾因子趋零。固定 $k$ 的极限得证。

要对所有 $k$ 求平均，还需统一的上界。选 $\beta>\delta$，取足够大的 $x_0$，使 $q(v/2)\le 2^\beta q(v)$ 对 $v\ge2x_0$ 成立。若 $x/k\ge2x_0$，令 $j=\lceil\log_2k\rceil$；单调性与逐次减半给 $q(x/k)/q(x)\le2^{j\beta}\le2^\beta k^\beta$。若 $x/k<2x_0$，则同一倍增界还给 $q(x)\ge c_0x^{-\beta}$：沿 $x_0,2x_0,4x_0,\ldots$ 迭代下界，再由单调性补上中间的 $x$。因 $x<2x_0k$，此时 $q(x/k)/q(x)\le c_0^{-1}x^\beta\le c_1k^\beta$。所以对充分大的 $x$，由至少一项超过 $x/k$ 的必要条件，
$$
\frac{\Pr(A_k>x)}{q(x)}\le \frac{kq(x/k)}{q(x)}\le Ck^{1+\beta}.
$$
几何计数的任意多项式矩都有限，故可将固定 $k$ 的极限传过对 $K$ 的平均，得到结论。 $\square$

## 18.3 平稳不等于平均等待有限

**定理 18.3（重尾服务的平稳等待）。** 在本章的 $M/G/1$ 条件下，若服务尾部正则变化、指数为 $-\gamma$ 且 $\gamma>1$，则
$$
\Pr(W>x)\sim \frac{\lambda}{1-\rho}\int_x^\infty\Pr(S>u)\,du
\sim \frac{\lambda}{(1-\rho)(\gamma-1)}\,x\Pr(S>x).
$$

**证明。** 将命题 18.1 的剩余尾代入引理 18.2，再用 $\rho/\mu=\lambda$。在整个论证中负荷 $\rho\in(0,1)$ 固定，几何求和的控制项并不声称对 $\rho\uparrow1$ 一致。更一般的到达间隔和尾部假设可对照 [Pakes 的研究](https://doi.org/10.2307/3212870)。 $\square$

例如 $\Pr(S>x)=(1+x/b)^{-\gamma}$ 时，$\mu=b/(\gamma-1)$，剩余尾恰是 $(1+x/b)^{1-\gamma}$。若 $\gamma=3/2$ 且 $\rho<1$，队列有平稳等待分布，但尾积分发散，平均等待无穷。这里是固定负荷下让等待门槛 $x$ 变大；[第十一章](11_mg1_stationary_heavy_traffic_limit.md)则在有限服务二阶矩等条件下让负荷逼近一。两个极限不是同一个问题。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 对 $\Pr(K=k)=(1-\rho)\rho^k$，从概率母函数求 $\mathbb E K$ 以及 $\mathbb E[K(K-1)]$。利用剩余时长有密度，给几何和为零的概率。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 取 $\Pr(S>x)=(1+x/2)^{-3/2}$、$\lambda=1/8$。求 $\rho$、剩余尾与渐近等待尾，说明平稳存在与等待均值无穷如何同时成立。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 若充分大的 $x$ 上 $\Pr(S>x)=c x^{-2}(\log x)^{-\tau}$（$c>0$），在 $\rho\in(0,1)$ 固定时，求平均等待有限的充要条件。为什么只看服务尾部指数 $-2$ 还不够？

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 只看两个独立剩余时长 $Z_1,Z_2$。证明“总和超过 $x$ 但二者各自不超过 $x$”的概率是 $o(q(x))$，明确比的是两个尾事件的概率差。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 记随机几何和中最大剩余时长为 $M_K$，空组最大值取零。对 $x>0$ 求 $\Pr(M_K>x)$ 的精确式，再与定理 18.3 和引理 18.2 的渐近关系核对。

</div>
