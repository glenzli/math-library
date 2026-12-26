# 习题解答

## 第一章　聚合赔付与余额

<div data-mb-solution="solution-risk-compound-deterministic-claims" data-mb-for="risk-compound-deterministic-claims">

**练习 1.1 解答。** $N_2\sim\operatorname{Pois}(6)$，且 $S_2=2N_2$。故 $\mathbb E S_2=12$、$\operatorname{Var}(S_2)=4\cdot6=24$。单次赔付的矩生成函数为 $M_X(r)=e^{2r}$，由命题 1.1，$\mathbb E e^{r S_2}=\exp\{6(e^{2r}-1)\}$。事件 $S_2=4$ 恰是 $N_2=2$，所以概率为 $e^{-6}6^2/2!=18e^{-6}$。

</div>

<div data-mb-solution="solution-risk-compound-zero-sized-claims" data-mb-for="risk-compound-zero-sized-claims">

**练习 1.2 解答。** 单次赔付的生成函数为 $G_X(z)=1/3+(2/3)z^2$。于是

$$
\mathbb E z^{S_t}
=\exp\{2t((1/3+(2/3)z^2)-1)\}
=\exp\{(4t/3)(z^2-1)\}.
$$

令 $z=0$ 得 $\mathbb P(S_t=0)=e^{-4t/3}$。而 $\mathbb P(N_t=0)=e^{-2t}$，当 $t>0$ 时严格较小。即使有到达，只要每笔金额都为零，就仍然可能观察到零聚合赔付。$t=0$ 时两个概率都为一。

</div>

<div data-mb-solution="solution-risk-compound-equal-drift-different-variance" data-mb-for="risk-compound-equal-drift-different-variance">

**练习 1.3 解答。** 两种模型的单笔均值都为 $2$，所以平均余额都为 $u+(3-1\cdot 2)t=u+t$。模型甲的二阶矩是 $4$，模型乙的二阶矩是 $(1+9)/2=5$。由 $\operatorname{Var}(U_t)=\lambda t\mathbb E X_1^2$，两个方差分别为 $4t$ 和 $5t$。同一保费漂移可以与不同的余额波动相容。

</div>

<div data-mb-solution="solution-risk-compound-first-claim-horizon" data-mb-for="risk-compound-first-claim-horizon">

**练习 1.4 解答。** 第一次赔付后，余额为 $1+2T_1-2=2T_1-1$，故首笔破产恰要求 $T_1<1/2$。再限制第一次到达在 $T$ 之前，所求事件为 $T_1<\min(T,1/2)$。由于 $T_1$ 服从率为 $1$ 的指数分布，概率为 $1-\exp(-\min(T,1/2))$。这是期限内破产事件的一部分，故

$$
\mathbb P(\tau\le T)\ge1-\exp(-\min(T,1/2)).
$$

</div>

<div data-mb-solution="solution-risk-compound-negative-drift-survival" data-mb-for="risk-compound-negative-drift-survival">

**练习 1.5 解答。** 模型中 $\lambda m_1=6$，所以 $\mathbb E U_T=3-2T$。单次赔付二阶矩为 $9$，故 $\operatorname{Var}(U_T)=18T$。若 $\tau>T$，则 $U_T\ge0$，从而 $U_T-(3-2T)\ge 2T-3>0$。由 Chebyshev 不等式，

$$
\mathbb P(\tau>T)\le \mathbb P(U_T\ge0)
\le \min\left\{1,\frac{18T}{(2T-3)^2}\right\}.
$$

右端在 $T\to\infty$ 时趋于零，符合命题 1.2 的负漂移结论。

</div>

## 第二章　指数鞅与有限期限界

<div data-mb-solution="solution-lundberg-deterministic-positive-root" data-mb-for="lundberg-deterministic-positive-root">

**练习 2.1 解答。** 由 $M_X(r)=e^r$ 得 $\kappa(r)=e^r-1-2r$。在 $r=1$，$\kappa(1)=e-3<0$，因为 $\sum_{n\ge2}1/n!<\sum_{n\ge2}2^{-(n-1)}=1$。在 $r=2$，$\kappa(2)=e^2-5>0$，因为指数级数中前三项已经为 $1+2+2=5$，其余项为正。由连续性和严格凸性，唯一正根位于 $(1,2)$。若只用 $r=1$，因 $\kappa(1)<0$，定理 2.3 给出 $\mathbb P(\tau<\infty)\le e^{-u}$。

</div>

<div data-mb-solution="solution-lundberg-positive-cumulant-at-short-horizon" data-mb-for="lundberg-positive-cumulant-at-short-horizon">

**练习 2.2 解答。** 公式为 $\kappa(r)=r((2-r)^{-1}-1)$，三个取值依次为 $-1/6,0,3/2$。代入 $u=2,T=1/4$，利用定理 2.3 的指数部分，得到

| $r$ | $\kappa(r)$ | $\mathbb P(\tau\le 1/4)$ 的上界 |
| --- | --- | --- |
| $1/2$ | $-1/6$ | $e^{-1}$ |
| $1$ | $0$ | $e^{-2}$ |
| $3/2$ | $3/2$ | $e^{-3+3/8}=e^{-21/8}$ |

在这个期限内，第三个参数提供了最小的上界。它的正时间补偿项小于较大参数带来的额外初始余额指数。

</div>

<div data-mb-solution="solution-lundberg-finite-horizon-local-improvement" data-mb-for="lundberg-finite-horizon-local-improvement">

**练习 2.3 解答。** 因 $\kappa(R)=0$ 且 $\kappa'(R)>0$，对足够靠近 $R$ 的 $r>R$，有 $\kappa(r)>0$。该邻域的指数为 $f(r)=-ru+T\kappa(r)$。在 $R$ 处，$f(R)=-Ru$，右导数是

$$
f'(R+)=-u+T\kappa'(R)<0.
$$

由导数定义，足够靠近 $R$ 的某个右侧参数给出 $f(r)<-Ru$，因此 $e^{f(r)}<e^{-Ru}$。期限条件正是让补偿项的边际增量小于初始余额指数的边际下降。

</div>

<div data-mb-solution="solution-lundberg-strict-bound-from-overshoot" data-mb-for="lundberg-strict-bound-from-overshoot">

**练习 2.4 解答。** 在 $\{\tau\le T\}$ 上，因为 $\kappa(r)\le0$ 且 $\tau\ge0$，有 $M_\tau(r)=e^{rV_\tau-\tau\kappa(r)}\ge e^{rV_\tau}$。引理 2.2 给 $\mathbb E M_{\tau\wedge T}(r)=1$。舍去另外的非负部分，得 $\mathbb E[e^{rV_\tau};\tau\le T]\le1$。随 $T\to\infty$ 让事件递增并用单调收敛，得到期望上界。

在最终破产事件上，$V_\tau>u$，所以 $e^{rV_\tau}>e^{ru}$。若这一事件有正概率，两者之差在该事件上严格为正，且期望有限。于是 $e^{ru}\mathbb P(\tau<\infty)<\mathbb E[e^{rV_\tau};\tau<\infty]\le1$，整理得严格概率界。

</div>

<div data-mb-solution="solution-lundberg-finite-domain-without-root" data-mb-for="lundberg-finite-domain-without-root">

**练习 2.5 解答。** 常数 $Z$ 正且有限，由定义

$$
M_X(1)=Z^{-1}\sum_{n\ge1}n^{-3}<\infty.
$$

由 $e^{X_1}>1+X_1$ 几乎必然成立，可知 $\mathbb E X_1$ 有限且 $c=M_X(1)>1+\mathbb E X_1$。对 $0<r\le1$，凸性给 $M_X(r)\le (1-r)M_X(0)+rM_X(1)=1+r(M_X(1)-1)$。因为 $\lambda=1$，故

$$
\kappa(r)=M_X(r)-1-cr\le r(M_X(1)-1-c)=-r<0.
$$

若 $r>1$，矩生成函数级数中的项为 $Z^{-1}e^{(r-1)n}/n^3$，它们不趋于零，所以级数发散。在所有有限的正参数处 $\kappa$ 都严格为负，故没有正根。

</div>

## 第三章　指数超调与折现首过

<div data-mb-solution="solution-actuarial-discount-explicit-transform" data-mb-for="actuarial-discount-explicit-transform">

**练习 3.1 解答。** $R=\beta-\lambda/c=3-2=1$。取 $r=2$ 时，$\kappa(2)=2(2/(3-2)-1)=2$，所以 $r_2=2$，唯一性来自 $[R,\beta)$ 上严格递增。定理 3.2 给 $\Psi_2(u)=(1-2/3)e^{-2u}=e^{-2u}/3$。零折现时 $r_\delta\to R=1$，于是 $\Psi_0(u)=(1-1/3)e^{-u}=2e^{-u}/3$。

</div>

<div data-mb-solution="solution-actuarial-exponential-first-arrival-ruin" data-mb-for="actuarial-exponential-first-arrival-ruin">

**练习 3.2 解答。** 若第一次到达在时刻 $t$，此前余额为 $u+ct$，所以首笔导致破产的条件概率为 $\mathbb P(X_1>u+ct)=e^{-\beta(u+ct)}$。第一次到达有密度 $\lambda e^{-\lambda t}$。故所求概率为

$$
\int_0^T \lambda e^{-\lambda t}e^{-\beta(u+ct)}\,dt
=\frac{\lambda e^{-\beta u}}{\lambda+\beta c}
\bigl(1-e^{-(\lambda+\beta c)T}\bigr).
$$

代入 $\lambda=\beta=1,c=2,u=0$，随 $T\to\infty$ 的极限为 $1/3$。零折现的最终破产概率 $\Psi_0(0)=1/2$，其中还包含第一次赔付后存活、再于后续赔付时破产的路径。

</div>

<div data-mb-solution="solution-actuarial-overshoot-conditioned-horizon" data-mb-for="actuarial-overshoot-conditioned-horizon">

**练习 3.3 解答。** 事件 $\{T_1\le T,\ X_1>u+cT\}$ 的概率为 $(1-e^{-\lambda T})e^{-\beta(u+cT)}>0$。在该事件上，首笔赔付就超过了实际的赔付前余额 $u+cT_1$，故 $\tau\le T$，所以该条件事件具有正概率。

对命题 3.1 取 $h(t)={\bf1}_{\{t\le T\}}$，再除以 $\mathbb P(\tau\le T)$，得到 $\mathbb P(O>y\mid\tau\le T)=e^{-\beta y}$。对此尾概率积分，均值为 $1/\beta$。或者直接在命题的指数矩公式中取 $r=\beta/2$，得到 $\mathbb E[e^{\beta O/2}\mid\tau\le T]=\beta/(\beta-\beta/2)=2$。

</div>

<div data-mb-solution="solution-actuarial-conditional-ruin-time" data-mb-for="actuarial-conditional-ruin-time">

**练习 3.4 解答。** $R=\beta-\lambda/c=2-1=1$，$\beta-R=1$，且 $\kappa'(R)=\lambda\beta/(\beta-R)^2-c=2-1=1$。推论 3.3 给出条件平均时间 $(2+1)/1=3$。而由零折现边界，最终破产概率为 $(1/2)e^{-2}<1$。因此 $\tau=\infty$ 具有正概率，无条件的非负扩展期望为 $\infty$。

</div>

<div data-mb-solution="solution-actuarial-discount-refines-horizon-bound" data-mb-for="actuarial-discount-refines-horizon-bound">

**练习 3.5 解答。** 按正文算得 $r_\delta=3/4$，所以 $\Psi_{3/2}(2)=(1/4)e^{-3/2}$。乘以 $e^{\delta T}=e^{3/4}$ 得折现上界 $(1/4)e^{-3/4}$。对同一个 $r_\delta$，定理 2.3 的上界为

$$
e^{-(3/4)\cdot2+(3/2)\cdot(1/2)}=e^{-3/4}.
$$

因而折现界保留了额外因子 $1/4$。最终破产概率为 $\Psi_0(2)=(1/2)e^{-1}$。折现上界除以这个值等于 $\frac12e^{1/4}<1$，因为 $\ln2=\int_1^2 x^{-1}\,dx>1/2>1/4$。所以这个有限期限的折现界甚至小于最终破产概率。

</div>
