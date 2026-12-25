# 第四十二章　二元风险只看成功次数，怎样少付一点序贯代价

每轮用同一批任务测试多条规则，读数只有通过与不通过。某条规则连续通过了十次，比只知道它的误差可能在零到一之间更有信息；但若在每次新数据到来时都查看这批规则，就需要能在任意时刻用的界。本章给每条规则混合一整条 Bernoulli 参数，而不是先挑一个偏差方向，再逐条调整阈值。用 Beta 积分可将时间代价从 $\log(t+1)$ 降到 $\frac12\log t$ 加一个常数，且能在成功率的两个端点附近继续使用。

## 42.1 给一个候选成功率配一条似然比鞅

沿用[前章](41_time_uniform_entropy_change_of_measure.md)的有限规则集合、信息流和固定严格正权重 $\pi$。 对每条规则 $h$，令 $Y_s(h)\in\{0,1\}$，$Y_s(h)$ 在 $\mathcal F_s$ 可见。假定
$$
\mathbb E[Y_s(h)\mid \mathcal F_{s-1}]=p_h,\qquad 0<p_h<1,
$$
其中 $p_h$ 不随时刻或过去观测变化。不同规则在同一轮甚至不同轮的读数可以相关；假设只要求给出全部过去后，各条规则在下一轮有指定的条件均值。记 $S_t(h)=\sum_{s\le t}Y_s(h)$，$\widehat p_t(h)=S_t(h)/t$（$t\ge1$）。对固定参数 $0<\theta<1$，
$$
M_t(h,\theta)=
\frac{\theta^{S_t(h)}(1-\theta)^{t-S_t(h)}}
     {p_h^{S_t(h)}(1-p_h)^{t-S_t(h)}}
$$
从一出发且是鞅：每步乘 $\theta/p_h$ 或 $(1-\theta)/(1-p_h)$，给定过去后这两个乘数的加权平均恰为一。这里的 $p_h$ 是所比较的真实条件概率，不需要知道它才能计算样本计数或反演区间。为使界成立，不可把逐步变化的成功概率直接换成样本里的某个平均。

设 $s=S_t(h)$、$r=t-s$，记 $\mathrm{kl}(x\Vert p)=x\log(x/p)+(1-x)\log((1-x)/(1-p))$ 为二元相对熵，约定 $0\log0=0$。令 $\ell_\star=(s/t)^s(r/t)^r$，端点时约定零次幂取一；它是 $\theta^s(1-\theta)^r$ 在 $[0,1]$ 上的最大值，且
$$
\frac{\ell_\star}{p_h^s(1-p_h)^r}=\exp\bigl(t\,\mathrm{kl}(\widehat p_t(h)\Vert p_h)\bigr).
$$
但每轮代入最大点 $\widehat p_t(h)$ 不会自动给一条鞅；为保留序贯性质，先固定 $\theta$ 的权重再积分。

## 42.2 均匀混合与Jeffreys 混合

均匀混合把分子的未归一似然替换为
$$
q_U(s,r)=\int_0^1\theta^s(1-\theta)^r\,d\theta
        =\frac{1}{(t+1)\binom{t}{s}}.
$$
等式由 Beta 积分或反复分部积分得出。其中 $\binom{t}{s}\ell_\star\le1$ 是以经验成功率为参数、二项计数正好等于 $s$ 的概率，故 $q_U\ge \ell_\star/(t+1)$。这立刻给时间代价 $\log(t+1)$，但在 $s=0$ 或 $s=t$ 时恰等于这个界，无法在均匀混合下减小。

在两端多分一点权重，令 $\theta$ 取 $\mathrm{Beta}(1/2,1/2)$，其密度为 $1/(\pi\sqrt{\theta(1-\theta)})$（这里 $\pi$ 指圆周率）。混合后的分子是
$$
q_J(s,r)=\frac{\Gamma(s+1/2)\Gamma(r+1/2)}{\pi\,\Gamma(t+1)}
=\frac{\binom{2s}{s}\binom{2r}{r}}
       {4^t\binom{t}{s}}.
$$
递推形式给下一步成功权重 $(s+1/2)/(t+1)$；它也能从 $q_J(s+1,r)/q_J(s,r)$ 直接算出。这里的 Beta 分布是为了组合证据选定的权重，**不**是宣称真实 $p_h$ 由这个分布生成。

**引理 42.1（均匀于两端的平方根代价）。** 对整数 $t\ge1$、$0\le s\le t$，总有 $q_J(s,t-s)\ge\ell_\star/(3\sqrt t)$。

**证明。** 用[带余项的 Stirling 界](https://doi.org/10.2307/2308012)：对整数 $m\ge1$，
$$
\sqrt{2\pi m}(m/e)^m\le m!\le e^{1/(12m)}\sqrt{2\pi m}(m/e)^m.
$$
它给 $\binom{2m}{m}/4^m\ge e^{-1/(6m)}/\sqrt{\pi m}$。端点 $s=0$ 或 $r=0$ 时，$\ell_\star=1$，左边就是 $m=t$ 的中心二项式比值，不小于 $1/(3\sqrt t)$。在 $s,r\ge1$ 时，再对 $t!$ 用上界、$s!,r!$ 用下界，得到
$$
\binom{t}{s}\ell_\star\le e^{1/(12t)}\sqrt{\frac{t}{2\pi sr}}.
$$
把两个中心二项式因子的下界除以此式，有
$$
\frac{q_J(s,r)}{\ell_\star}
\ge e^{-1/(6s)-1/(6r)-1/(12t)}\sqrt{\frac{2}{\pi t}}
\ge e^{-3/8}\sqrt{\frac{2}{\pi t}}
> \frac1{3\sqrt t}.
$$
最后两步使用 $t\ge2$、$s,r\ge1$；由 $e^{-3/8}\ge1-3/8$、$\pi<4$ 也可直接检验所用常数。$\square$

## 42.3 同时对所有时刻与所有随机权重反演

**定理 42.2（混合二元风险界）。** 在第 42.1 节假设下，以至少 $1-\alpha$ 的概率，同时对每个整数 $t\ge1$、每组事后权重 $\rho$ 有
$$
t\,\mathrm{kl}\left(\sum_h\rho_h\widehat p_t(h)\ \middle\Vert\
                       \sum_h\rho_h p_h\right)
\le t\sum_h\rho_h\,\mathrm{kl}(\widehat p_t(h)\Vert p_h)
\le \mathrm{KL}(\rho\Vert\pi)+\log(1/\alpha)+\log(3\sqrt t).
$$

**证明。** 对 $\theta$ 的固定 Beta 权重作非负积分，混合后的 $M_t(h)$ 仍是初值一的鞅，由条件期望可与非负积分交换得到。这条过程在时刻 $t$ 等于 $q_J(s,r)/[p_h^s(1-p_h)^r]$。由引理，$\log M_t(h)\ge t\,\mathrm{kl}(\widehat p_t(h)\Vert p_h)-\log(3\sqrt t)$。把它代入定理 41.2，便有右边的不等式。左边由二元相对熵的联合凸性：对成功坐标和失败坐标分别用 log-sum 不等式，或用带标签 $h$ 的两种联合二元分布在忘掉 $h$ 后相对熵不增。$\square$

设 $x=\sum_h\rho_h\widehat p_t(h)$，右端记作 $B_t$。允许的真实加权成功率 $u=\sum_h\rho_h p_h$ 必须满足 $\mathrm{kl}(x\Vert u)\le B_t/t$，可向 $x$ 两侧各找一次边界。对 $0<u<1$，关于第二变量的导数是 $(u-x)/(u(1-u))$；它在 $x$ 左侧为负、右侧为正。若 $x=0$，上端恰为 $1-e^{-B_t/t}$；若 $x=1$，下端恰为 $e^{-B_t/t}$。把 $t,\rho$ 换成看完数据后选的时刻和规则权重，所得到的是对**这一加权组合**的保证，不是给每条规则重复同一个区间。若任务分布随时间改变，就不能继续声称得到了对一个固定 $p_h$ 的覆盖。

延伸阅读：Krichevsky 与 Trofimov 的[通用编码性能分析](https://doi.org/10.1109/TIT.1981.1056331)也使用这个Jeffreys 混合；在此，编码长度的差正好成为相对于最佳样本拟合的证据代价。

## 42.4 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 四轮、恰有一次成功且比较的 $p_h=1/2$。求均匀混合与Jeffreys 混合在这条已见路径上的分子和似然比。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** $p_h=1/2$ 且一直没有成功。Jeffreys 混合的似然比是什么？算出第五、第六轮的数值，判断 $10$ 这一阈值是否已经跨过。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 对两条规则等权，若 $(\widehat p_1,\widehat p_2)=(0,1)$、$(p_1,p_2)=(1/4,3/4)$，分别算平均二元相对熵与聚合后的二元相对熵。说明两者何时可能相差很多。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 八条规则事前同权，$\alpha=0.05$。某时刻 $t=100$，看过数据后选一条还未成功过的规则。用定理 42.2 给出其成功率上端，不用正态近似。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 某规则以Jeffreys 混合做比较，$p_h=1/2$。当前已观察五次，其中两次成功。写出下一次成功与失败时分别给混合鞅乘上的系数，并核对条件期望。若用当前经验成功率做下一次的预测，得到的两个系数是什么？它与事后重新最大化整段似然有什么区别？

</div>

[查看本章题解](SOLUTIONS.md#第四十二章)
