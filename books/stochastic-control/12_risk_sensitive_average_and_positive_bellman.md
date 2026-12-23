# 第十二章　长期风险怎样变成偏差与一个增长率

把一份维修计划从十轮延长到一千轮，累积成本的指数矩很难继续当作一个稳定的数：它通常按指数速度增长。真正能比较的是每轮增长率。有限模型若各动作下都能以正概率到达每个状态，那么概率倾斜也不会完全隔绝某个状态。我们会用这一点证明，去掉一个无关常数后，Bellman 算子变成严格收缩，并给出不必精确求解就能使用的长期策略证书。

## 12.1 从倾斜转移中抠出公共质量

沿用[第十一章](11_finite_horizon_exponential_risk.md)的 $\theta>0$ 和完全观测有限模型，本章的 $A(x),c(x,a),P(y\mid x,a)$ 不随时间变化。先假设**所有**允许行上的每个转移概率都正，记其最小值和最大值为 $p_{\min},p_{\max}$，置 $\varepsilon=p_{\min}/p_{\max}\in(0,1]$。定义对数 Bellman 算子
$$
(Bv)(x)=\min_{a\in A(x)}\left[c(x,a)+
   \frac1\theta\log\sum_y P(y\mid x,a)e^{\theta v(y)}\right].
$$
它单调且 $B(v+b)=Bv+b$ 对常数 $b$ 成立。记 $\operatorname{sp}(w)=\max_x w(x)-\min_x w(x)$；只有在固定一个坐标为零后，它才是范数。

**引理 12.1（在跨度上的严格收缩）。** 对任意实状态向量 $v,w$，
$$
\operatorname{sp}(Bv-Bw)\le (1-\varepsilon)\operatorname{sp}(v-w).
$$

**证明。** 写 $d=v-w,w_s=w+s d$（$0\le s\le1$）。固定任何一行 $(x,a)$，其中对数和的导数是
$$
\frac{d}{ds}\left[\theta^{-1}\log\sum_yP(y\mid x,a)e^{\theta w_s(y)}\right]
=\sum_y r_s^{x,a}(y)d(y),\quad
r_s^{x,a}(y)=\frac{P(y\mid x,a)e^{\theta w_s(y)}}{\sum_zP(z\mid x,a)e^{\theta w_s(z)}}.
$$
令 $\sigma_s(y)=e^{\theta w_s(y)}/\sum_z e^{\theta w_s(z)}$，和所选行无关。由分子下界和分母上界，$r_s^{x,a}(y)\ge\varepsilon\sigma_s(y)$。因此该导数处处至少为 $\varepsilon\sum_y\sigma_s(y)d(y)+(1-\varepsilon)\min d$，至多为把最后一项换成 $(1-\varepsilon)\max d$ 的表达式。若 $\varepsilon=1$，两端相同，不需再归一化剩余质量。沿 $s$ 积分，这个区间仍对所有行是同一个区间，宽度为 $(1-\varepsilon)\operatorname{sp}(d)$。成本项不随 $s$ 变。固定一个状态，对所有动作取最小后，两个最小值之差也留在同一区间：若每项之差在 $[\ell,u]$，逐项夹逼后取最小即可。再跨状态取跨度得到结论。

这并不要求倾斜后的 $r_s$ 每个坐标都被统一的正数下界控制：$w_s$ 可能把某些坐标压得很小。关键是同一 $s$ 的所有行共享一份质量为 $\varepsilon$ 的概率分布，公共项在跨度中取消。

## 12.2 长期值是加法本征值

**定理 12.2（偏差、增长率与定常最优）。** 固定参考状态 $x_{\rm ref}$。存在唯一 $h$ 满足 $h(x_{\rm ref})=0$，以及唯一实数 $\lambda$，使
$$
Bh=h+\lambda.
$$
给终端成本 $g$，记 $V^{(n)}=B^n g$ 为 $n$ 轮最优指数确定等价。则 $V^{(n)}(x)/n\to\lambda$，各初态上都成立；且相对于参考状态的偏差几何收敛：
$$
\operatorname{sp}(V^{(n)}-h)\le(1-\varepsilon)^n\operatorname{sp}(g-h).
$$
在每个状态选一个实现 $Bh$ 最小值的动作，得到的定常策略对长期风险最优。具体地，它每轮指数确定等价的极限为 $\lambda$，而任何历史策略的相应下极限不小于 $\lambda$。

**证明。** 在 $v(x_{\rm ref})=0$ 的空间，把 $B$ 归一化为 $v\mapsto Bv-(Bv)(x_{\rm ref})$。引理 12.1 是对完整范数 $\operatorname{sp}$ 的收缩，有限维 Banach 不动点定理给唯一 $h$。令 $\lambda=(Bh)(x_{\rm ref})$，即得本征式。$B^n h=h+n\lambda$，用跨度收缩反复比较便得到偏差估计。偏差上界与归一化收敛同义：令 $h(x_{\rm ref})=0$，参考状态平移后的差在参考坐标为零，因而无穷范数不超过其跨度。

写 $m=\min_x(g(x)-h(x))$ 与 $M=\max_x(g(x)-h(x))$。由单调及加常数性质，
$$
h+n\lambda+m\le B^ng\le h+n\lambda+M.
$$
两侧除以 $n$ 即得增长率（对任何固定 $g$，边界效应有界）。对取最优行的定常策略 $\pi^*$，令 $B^{\pi^*}$ 为只保留该动作的算子，仍单调、加常数同量，并满足 $B^{\pi^*}h=h+\lambda$，所以对其 $n$ 轮确定等价同样得此界。无终端罚项时取 $g=0$；任意历史策略的前 $n$ 轮是有限期允许策略，风险成本不小于 $B^n 0$，故每轮成本的下极限不小于 $\lambda$。

本征方程若放回指数坐标 $w(x)=e^{\theta h(x)}>0$，便是
$$
\min_a e^{\theta c(x,a)}\sum_yP(y\mid x,a)w(y)
=e^{\theta\lambda}w(x).
$$
这说明 $\lambda$ 不是每轮成本的普通算术期望：$e^{\theta\lambda}$ 是最优指数评价的一轮乘数。

**例 12.3（正性不是可随意删掉的条件）。** 两个状态都吸收，每轮分别花 $0$ 和 $1$，无动作可选，则 $Bv=v+(0,1)$。起始状态决定长期成本为 $0$ 或 $1$，不存在统一 $\lambda$ 满足本征式。并非所有有零转移的链都会失败；全正转移是本章收缩证明的充分条件。

## 12.3 残差直接限制增长率与贪心策略的损失

**定理 12.4（长期值及策略证书）。** 对任意试算向量 $v$，设
$$
\ell(v)=\min_x[(Bv)(x)-v(x)],\qquad
u(v)=\max_x[(Bv)(x)-v(x)].
$$
则 $\ell(v)\le\lambda\le u(v)$，并且 $\operatorname{sp}(v-h)\le(u(v)-\ell(v))/\varepsilon$。若 $\pi_v$ 是 $v$ 的逐状态贪心定常策略（即 $B^{\pi_v}v=Bv$），其长期增长率 $\lambda_{\pi_v}$ 满足
$$
0\le\lambda_{\pi_v}-\lambda\le u(v)-\ell(v).
$$

**证明。** 从 $v+\ell(v)\le Bv\le v+u(v)$ 出发，用单调和平移性质归纳，得 $v+n\ell(v)\le B^n v\le v+nu(v)$。由定理 12.2 去掉 $n$ 即得区间。另一方面，
$$
\operatorname{sp}(v-h)
\le\operatorname{sp}(v-Bv)+\operatorname{sp}(Bv-Bh)
\le u(v)-\ell(v)+(1-\varepsilon)\operatorname{sp}(v-h),
$$
第一步使用 $Bh=h+\lambda$，加减常数不改变跨度，移项即得偏差界。仅保留任一策略的动作，转移仍为正，同一收缩论证给这个策略独有的长期增长率。对 $\pi_v$ 应用前述区间归纳，由 $B^{\pi_v}v=Bv$，得 $\lambda_{\pi_v}\in[\ell(v),u(v)]$。最优性给它不小于 $\lambda$，合并即得差额上界。

在固定策略 $\pi$ 下，可用非负矩阵 $M_\pi(x,y)=e^{\theta c(x,\pi(x))}P(y\mid x,\pi(x))$ 计算它的指数增长率。该矩阵的正向量 $w_\pi=e^{\theta h_\pi}$ 满足本征方程 $M_\pi w_\pi=e^{\theta\lambda_\pi}w_\pi$。用对角阵 ${\rm diag}(w_\pi)$ 作相似变换，所得矩阵所有行和相同，均是 $e^{\theta\lambda_\pi}$。其无穷范数等于这个行和，且它以常向量取到这个本征值，所以此数恰为谱半径。因此 $\lambda_\pi=\theta^{-1}\log r(M_\pi)$，而逐状态取最小行的策略达到所有定常策略中最小的这个量。

## 习题

<div data-mb-exercise="ch12-ex01">

**习题 12.1。** 两个状态的转移行皆为 $(3/4,1/4)$，每个状态只有一个动作，成本分别是 $0,1$。取 $\theta=\log2$、参考状态为零成本状态，解出 $h,\lambda$。试算 $v=0$ 的区间证书，并说明实际跨度收缩是否更强。

</div>

<div data-mb-exercise="ch12-ex02">

**习题 12.2。** 两状态均吸收，每轮成本是 $0,1$，终端成本为 $g$。求 $B^ng$ 和归一化向量 $B^ng-(B^ng)(0)$。证明不存在同时适用于两个初态的共同长期值，指出哪个假设不成立。

</div>

<div data-mb-exercise="ch12-ex03">

**习题 12.3。** 若试算向量改为 $v+b$（$b$ 为常数），区间证书、偏差跨度界和贪心动作集合各有何变化？若 $u(v)-\ell(v)=0$，进一步说明这对偏差向量和所选策略意味着什么。

</div>

<div data-mb-exercise="ch12-ex04">

**习题 12.4。** 两个状态的基础成本 $s(x)$ 分别为 $0,2$。每状态都能选甲或乙：甲的附加成本为 $0$、进入第二状态的概率 $1/2$，乙的附加成本为 $1/2$、进入第二状态的概率 $1/4$。取 $\theta=\log2$，求最优长期增长率及一个定常最优策略；说明若改为普通平均成本，两个固定动作的比较如何。

</div>

<div data-mb-exercise="ch12-ex05">

**习题 12.5。** 对正转移的有限模型，若一个试算向量满足 $\ell(v)=-0.02,u(v)=0.03,\varepsilon=1/5$，给出 $\lambda$ 的区间、贪心值的最坏次优差及 $\operatorname{sp}(v-h)$ 的上界。为什么不能从该跨度界直接控制某个未归一化坐标的绝对误差？

</div>
