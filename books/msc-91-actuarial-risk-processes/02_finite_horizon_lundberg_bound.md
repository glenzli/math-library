# 第二章　有限期限内，怎样界定余额跌破零的概率

若余额在第一笔大额赔付后变为负数，之后即使靠保费重新转正，这一条路径仍然发生过破产。因此只对期限终点的余额取概率，会漏掉已经越界又回来的路径。把聚合赔付扣除保费后做指数变换，并在第一次跨越时读出，能给出涵盖这些路径的有限时间上界。期限越短，这个变换就越少需要补偿随时间累积的增长。

## 2.1　抵消指数变换的时间增长

沿用第一章模型，写 $V_t=S_t-ct$，故 $U_t=u-V_t$。定义 $\mathcal F_t$ 为到时刻 $t$ 已知的全部信息，由 $[0,t]$ 内的泊松计数路径和已到达的赔付额生成。对任意 $r>0$ 且 $M_X(r)<\infty$，定义

$$
\kappa(r)=\lambda(M_X(r)-1)-cr,\qquad
M_t(r)=\exp\{rV_t-t\kappa(r)\}.
$$

$\kappa(r)$ 的量纲是时间的倒数。减去 $t\kappa(r)$ 可以抵消 $\exp(rV_t)$ 的均值随时间的增长或衰减。

**命题 2.1（Lundberg 指数鞅）** 对上述 $r$，$M_t(r)$ 是关于 $(\mathcal F_t)$ 的非负鞅，且 $\mathbb E M_t(r)=1$。

**证明。** 固定 $0\le s<t$。未来到达数 $N_t-N_s$ 与到时刻 $s$ 的历史独立。在 $N_s=n$、未来到达 $k$ 次的条件下，新增赔付为 $X_{n+1}+\cdots+X_{n+k}$，这些项独立于已观察的前 $n$ 个赔付额。因赔付序列也独立于计数过程，求和时可以先对未来的赔付额、再对未来到达数取期望。用命题 1.1 得到

$$
\mathbb E[e^{r(V_t-V_s)}\mid\mathcal F_s]=e^{(t-s)\kappa(r)}.
$$

所以 $\mathbb E[M_t(r)\mid\mathcal F_s]=M_s(r)$。命题 1.1 同时给出有限的期望，且 $M_0(r)=1$，所以均值恒为 $1$。

## 2.2　在日历时间的上限内停止

破产只可能发生在一次赔付到达时，因此 $\{\tau\le t\}$ 可以从 $\mathcal F_t$ 判断。这使 $\tau$ 成为停时。先选择一个确定的期限 $T\ge0$，在 $\tau\wedge T$ 停止。此时停止时刻有确定上界，可以用有限时间网格证明所需的期望恒等式。

**引理 2.2（有界停止的期望）** 对命题 2.1 中的 $M_t(r)$，若停时 $\sigma$ 满足 $0\le\sigma\le T<\infty$，则 $\mathbb E M_{\sigma}(r)=1$。

**证明。** 将 $\sigma$ 向上舍入到步长为 $2^{-m}$ 的网格，得到 $\sigma_m=2^{-m}\lceil 2^m\sigma\rceil$。在网格点 $s_k=k2^{-m}$ 上，$\{\sigma_m\le s_k\}=\{\sigma\le s_k\}\in\mathcal F_{s_k}$，所以 $\sigma_m$ 是网格停时，且 $\sigma_m\le T+1$。把停在该网格点的鞅写成

$$
M_{\sigma_m}(r)=M_0(r)+\sum_k
{\bf1}_{\{\sigma_m>s_k\}}\bigl(M_{s_{k+1}}(r)-M_{s_k}(r)\bigr),
$$

其中求和只需覆盖到 $T$ 向上舍入的网格点。每一项的指标属于 $\mathcal F_{s_k}$，而括号中的条件均值为零，故 $\mathbb E M_{\sigma_m}(r)=1$。网格变细时 $\sigma_m$ 从上方趋于 $\sigma$，由路径右连续，$M_{\sigma_m}(r)$ 趋于 $M_\sigma(r)$。所有这些随机量均被 $\exp\{rS_{T+1}+|\kappa(r)|(T+1)\}$ 控制，因为 $S$ 单调、$c>0$。该控制量由命题 1.1 可积，因此控制收敛给出所需等式。

**定理 2.3（带期限的 Lundberg 上界）** 对初始余额 $u\ge0$、有限期限 $T\ge0$，以及任何 $r>0$ 使 $M_X(r)<\infty$，均有

$$
\mathbb P(\tau\le T)\le
\min\{1,\exp(-ru+T\max(\kappa(r),0))\}.
$$

特别地，若 $\kappa(r)\le0$，则对所有 $T$ 都有 $\mathbb P(\tau\le T)\le e^{-ru}$，且由此推出 $\mathbb P(\tau<\infty)\le e^{-ru}$。

**证明。** 对 $\sigma=\tau\wedge T$ 使用引理 2.2。在 $\{\tau\le T\}$ 上，$V_\tau>u$。若 $\kappa(r)\ge0$，则 $-\tau\kappa(r)\ge -T\kappa(r)$。若 $\kappa(r)<0$，则 $-\tau\kappa(r)\ge0$。因此在该事件上，$M_\sigma(r)\ge \exp(ru-T\max(\kappa(r),0))$。由该鞅非负且停止时的期望为 $1$，得到上界。若 $\kappa(r)\le0$，界与 $T$ 无关，再用 $\{\tau\le T\}\uparrow\{\tau<\infty\}$ 得到无限时界。此处最后一步取的是事件概率的极限，有界停止等式只在有限 $T$ 上使用。

## 2.3　净漂移、正根与期限选择

若 $\lambda m_1<c$，称模型满足**净保费条件**。当有某个 $r_0>0$ 使 $M_X(r_0)<\infty$，$\kappa$ 在零处的右导数为 $\lambda m_1-c<0$。为看出导数，使用

$$
0\le\frac{e^{r x}-1}{r}\le x e^{r_0x/2}\qquad
(x\ge0,\ 0<r\le r_0/2).
$$

右端可由常数倍的 $e^{r_0x}$ 控制，因为 $x e^{-r_0x/2}$ 有界。由控制收敛就能按赔付分布取期望求导。结果表明充分小的正 $r$ 已经满足 $\kappa(r)<0$。

若存在正数 $R$ 使 $\kappa(R)=0$，称 $R$ 为**调节系数**。$\kappa$ 在其有限区间上严格凸，因为 $x>0$ 时 $r\mapsto e^{rx}$ 严格凸而这类赔付有正概率。若 $\kappa(r_1)\ge0$ 对某个 $r_1>0$ 且 $M_X(r_1)<\infty$ 成立，则由 $\kappa(0)=0$、零点附近的负值和 $[0,r_1]$ 上的连续性，存在正根。连续性可用 $e^{r_1X_1}$ 控制来验证。若有两个正根 $0<R_1<R_2$，严格凸性要求 $\kappa(R_1)$ 严格低于两端 $0,R_2$ 对应值的连线，矛盾。因此正根至多一个。仅有正净漂移和某个有限正指数矩时，仍需要检查能否达到非负的 $\kappa(r_1)$。

有限期限还允许取 $\kappa(r)>0$ 的参数。取合成模型 $\lambda=1,c=1$，每次赔付有密度 $2e^{-2x}$（$x\ge0$）。积分得 $M_X(r)=2/(2-r)$（$r<2$），所以

$$
\kappa(r)=r\left(\frac1{2-r}-1\right).
$$

调节系数为 $R=1$。若 $u=2$，不分期限的指数界是 $e^{-2}$。若只关注 $T=1/4$，可以取 $r=3/2$，此时 $\kappa(r)=3/2$，期限界改为 $e^{-3+3/8}=e^{-21/8}$，比 $e^{-2}$ 小。有限期限所允许的补偿项，来自第一次越界不可能晚于 $T$。

要进一步得到破产时刻的折现信息，需要把停止时的指数值拆成初始余额、越界超调和首过时刻三部分。下一章用指数赔付的条件分布完成这一步。

## 习题

<div data-mb-exercise="lundberg-deterministic-positive-root">

**练习 2.1** 令 $\lambda=1,X_j\equiv1,c=2$。写出 $\kappa(r)$，证明调节系数位于 $(1,2)$。若只用 $r=1$ 而不求正根，可得到怎样的最终破产上界？

</div>

<div data-mb-exercise="lundberg-positive-cumulant-at-short-horizon">

**练习 2.2** 取正文中的指数赔付模型 $\lambda=1,c=1$、赔付率参数为 $2$。求 $\kappa(1/2)$、$\kappa(1)$ 和 $\kappa(3/2)$。当 $u=2,T=1/4$ 时，分别用这三个参数算出有限期限界。

</div>

<div data-mb-exercise="lundberg-finite-horizon-local-improvement">

**练习 2.3** 假设调节系数 $R$ 存在，矩生成函数在 $R$ 的右邻域有限，且 $\kappa$ 在 $R$ 可微、$\kappa'(R)>0$。证明如果 $T\kappa'(R)<u$，便可取某个 $r>R$ 使定理 2.3 的指数部分严格小于 $e^{-Ru}$。说明这里的期限条件来自哪个导数。

</div>

<div data-mb-exercise="lundberg-strict-bound-from-overshoot">

**练习 2.4** 在定理 2.3 的条件下，取一个 $\kappa(r)\le0$ 的正参数。证明

$$
\mathbb E[e^{rV_\tau};\tau<\infty]\le1.
$$

若 $\mathbb P(\tau<\infty)>0$，再证明 $\mathbb P(\tau<\infty)<e^{-ru}$。请从有界停止的结果出发。

</div>

<div data-mb-exercise="lundberg-finite-domain-without-root">

**练习 2.5** 设 $\mathbb P(X_1=n)=e^{-n}/(Z n^3)$（$n=1,2,\ldots$），其中 $Z=\sum_{n\ge1}e^{-n}/n^3$。取 $\lambda=1$，在归一金额与时间单位下令 $c=M_X(1)$。验证 $M_X(1)<\infty$、$c>\mathbb E X_1$，并用凸性证明没有正的调节系数。

</div>
