# 第十七章　极长等待的罕见程度由哪一段越界决定

知道平均等待不代表知道一次很久的排队有多罕见。负漂移的净输入通常很快把积压消掉，但少数路径会连续往上走，第一次越过一道很高的工作量门槛。直接在原来的概率下看这种路径，它太少了；若改用一份让上行更常见的概率，又必须给越界路径重新称重。本章从第一次越界的账本开始，把尾概率分成一个指数衰减和一个越界余量的因子，并说明什么时候只能得到上界，什么时候还能得到真实衰减率。

## 17.1 从等待的最大值到前向越界

沿用[第六章](06_lindley_recursion_and_stationary_wait.md)的净输入 $Z_1,Z_2,\ldots$，独立同分布，$\mathbb E|Z_1|<\infty,\mathbb E Z_1<0$。记 $L_n=\sum_{j=1}^n Z_j$、$L_0=0$。平稳等待 $W$ 与 $\sup_{n\ge0}L_n$ 同分布。原漂移下 $L_n\to-\infty$ 几乎必然，所以上确界若为正，必在某个有限步达到。令 $\tau_x=\inf\{n\ge1:L_n\ge x\}$，$x>0$，则 $\Pr(W\ge x)=\Pr(\tau_x<\infty)$。

**命题 17.1（指数上界及小正参数）。** 若 $\mathbb E e^{\theta Z_1}\le1$ 对某 $\theta>0$ 成立，则 $\Pr(W\ge x)\le e^{-\theta x}$。若 $Z_1$ 在某个正参数处有有限指数矩，且负漂移，则所有足够小的正参数都满足这一要求。

**证明。** $e^{\theta L_n}$ 是从 $1$ 开始的非负超鞅。对有界停时 $\tau_x\wedge n$ 取期望，越界时超鞅值至少 $e^{\theta x}$，所以 $\Pr(\tau_x\le n)\le e^{-\theta x}$；令 $n\to\infty$ 即得。至于小正参数，若 $\mathbb E e^{\theta_0 Z}<\infty$，则对 $0\le \theta\le\theta_0/2$，$Z^+e^{\theta Z^+}$ 可积且被常数乘 $1+e^{\theta_0Z}$ 所支配，负半轴则用 $Z^-$ 支配。故从右对指数矩在零处求导可交换期望，导数为负的 $\mathbb EZ$。由指数矩在零的值是 $1$，立即得到小正参数的条件。 $\square$

## 17.2 存在正根时，从新概率读取越界余量

写 $\varphi(\theta)=\mathbb E e^{\theta Z_1}$。假设存在正根 $\theta_*$ 满足 $\varphi(\theta_*)=1$，且 $\varphi$ 在 $\theta_*$ 的某个右邻域有限。定义新输入律
$$
Q_Z(dz)=e^{\theta_* z}\,P_Z(dz),
$$
并在新概率 $Q$ 下独立抽取各步。因为正根处总质量为一，无须再除常数。原分布负均值，且正根存在，所以 $Z$ 非常数；$\varphi$ 在从零到根的区间严格凸，根处导数为 $\mathbb E[Ze^{\theta_*Z}]>0$，即新输入的有限正平均。严格性例如由 $\varphi$ 在零处有负导数、严格凸，先取一个内部点使函数值小于 $1$，则过该点与根的割线斜率为正，根处导数至少同样大。

**定理 17.2（越界余量公式与指数率）。** 在上述正根条件下，记 $O_x=L_{\tau_x}-x\ge0$（在 $Q$ 下 $\tau_x<\infty$ 几乎必然）。则
$$
\Pr_P(W\ge x)=e^{-\theta_*x}\,\mathbb E_Q e^{-\theta_*O_x},
\qquad
\lim_{x\to\infty}\frac1x\log\Pr_P(W\ge x)=-\theta_* .
\tag{17.1}
$$

**证明。** 前 $n$ 个输入在 $Q$ 下相对于原概率的密度为 $e^{\theta_* L_n}$。事件 $\{\tau_x=n\}$ 由这 $n$ 步决定，故
$$
\Pr_P(\tau_x=n)=\mathbb E_Q[e^{-\theta_* L_n}\mathbf1_{\{\tau_x=n\}}].
$$
按 $n$ 求和，非负项可直接换序；新漂移为正，强大数定律使 $\tau_x<\infty$ 几乎必然，便得到第一式。这里不需要在无界停时把未检查过的指数鞅直接取期望。

若 $Z\le b$，则 $O_x$ 至多 $b$，故预因子夹在 $e^{-\theta_*b}$ 与 $1$ 之间，指数率立即成立。一般情形，令 $v=\mathbb E_Q Z>0$。由 $L_n/n\to v$，对任意 $0<\varepsilon<v$，足够大 $x$ 时 $\tau_x$ 在 $x/(v+\varepsilon)$ 与 $\lceil x/(v-\varepsilon)\rceil$ 之间：前者因为到达时的平均速度不超 $v+\varepsilon$、后者因为该指定步的累计值已超过门槛。故 $\tau_x/x\to1/v$，进而 $L_{\tau_x}/x\to1$，即 $O_x/x\to0$ 几乎必然。对每个 $\delta>0$，指数预因子至少为 $e^{-\theta_*\delta x}Q(O_x\le\delta x)$，而该概率趋于 $1$。用式（17.1）的第一式夹逼，再令 $\delta\downarrow0$，得对数极限。 $\square$

正根控制的是指数率，并不自动给出一个对所有实数 $x$ 都收敛到同一正数的预因子。整格跳跃时，$O_x$ 可以随着 $x$ 的相位反复变化；研究更精细的常数需要额外的更新极限。

## 17.3 M/M/1 的越界余量可以直接读出

若 $S$ 为率 $\mu$、$A$ 为率 $\lambda$ 的独立指数，且 $0<\lambda<\mu$，则
$$
\varphi(\theta)=\frac{\mu}{\mu-\theta}\frac{\lambda}{\lambda+\theta},
\qquad \theta_*=\mu-\lambda.
$$
在 $Q$ 下，联合密度乘 $e^{\theta_*(S-A)}$ 后正好仍分解为两个指数，且两者的率对调：$S$ 变成率 $\lambda$，$A$ 变成率 $\mu$。给定第 $n$ 步之前的记录和 $A_n$，若尚未越界，要在该步越界便要求 $S_n\ge x-L_{n-1}+A_n>0$。在满足这个事件的条件下，超过所需服务时长的余量仍为率 $\lambda$ 的指数（无记忆性）。对所有可能的越界步求和，得到 $O_x\sim\operatorname{Exp}(\lambda)$，因此
$$
\Pr(W\ge x)=\frac{\lambda}{\mu}\,e^{-(\mu-\lambda)x}\qquad(x>0).
$$
这也给出 $W=0$ 的质量 $1-\lambda/\mu$。这里得到精确预因子是指数律的额外性质，不是换测度本身强迫所有越界余量同分布。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 设 $Z=2$ 的概率为 $p$、$Z=-2$ 的概率为 $q=1-p>p$。求正根和 $O_x$，给出对每个实数 $x>0$ 的精确等待尾。为什么对非格点门槛，预因子会随相位变化？

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** M/M/1 取 $\lambda=1,\mu=3$。写出指数倾斜后的输入对密度；用条件于越界步的无记忆性核对 $\Pr(W\ge x)$，再求 $\mathbb EW$。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 令 $Z=2$ 的概率为 $1/5$，$Z=-1$ 的概率为 $4/5$。用 $u=e^\theta$ 写出正根方程并解出 $\theta_*$。若 $x$ 是正整数，把越界余量界缩到 $1$，给出该格点尾的上、下界。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 若 $Z\le0$ 几乎必然且 $\mathbb E Z<0$，求平稳等待，并证明不存在正根。说明对这种情形为什么指数上界仍然可用，而式（17.1）的正根表示不适用。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 服务时长 $S$ 满足 $\Pr(S>u)=u^{-\alpha}$ 对 $u\ge1$，$\alpha>2$；到达间隔固定为 $a> \mathbb ES$。证明等待均值仍有限，但其尾部不能由任何固定的、正速率指数上界控制。

</div>
