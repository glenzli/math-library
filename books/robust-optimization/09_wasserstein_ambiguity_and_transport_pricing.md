# 第九章　分布鲁棒性里的距离，怎样变成一张价目表

总变差只问搬走多少概率，不问搬到了哪里。在一个等待时间从零分钟到十分钟变化的模型里，把概率从五分钟挪到六分钟，却可能比挪到十分钟更可信。Wasserstein 模型把这种差别写进距离：每份概率按起点到终点的距离付费，全部合起来不能超出预算。本章从离散名义样本出发，把一个测度上的最大化化成一个标量价格，再说明为什么预算为零时公式仍然正确，却未必有一个有限的最优价格。

## 9.1 名义样本的每一行可以拆开

设 $(K,d)$ 是非空紧度量空间，损失 $\ell:K\to\mathbb R$ 连续，名义分布 $q=\sum_{i=1}^N q_i\delta_{x_i}$，其中 $q_i>0$、和为一，$x_i$ 两两不同（重复位置可合并）。用 $\mathcal P(K)$ 表示 Borel 概率测度的集合。对于 $p\in\mathcal P(K)$，一份运输计划是 $K\times K$ 上第一边缘为 $q$、第二边缘为 $p$ 的概率测度。定义
$$
W_1(q,p)=\inf_{\gamma}\int_{K\times K}d(x,y)\,\mathrm d\gamma(x,y),\qquad
\mathcal V(r)=\sup\left\{\int_K\ell\,\mathrm dp:W_1(q,p)\le r\right\}.
\tag{9.1}
$$
对这份有限名义分布，任一个计划恰可拆成 $N$ 行，写作 $\gamma=\sum_i q_i\delta_{x_i}\otimes\nu_i$，其中 $\nu_i\in\mathcal P(K)$。事实上第一边缘支撑在这些原子处，取第 $i$ 行的终点分布并除以其总质量 $q_i$ 即得 $\nu_i$；反过来这些行叠起来就给第一边缘 $q$。计划的第二边缘为 $p=\sum_i q_i\nu_i$，成本和损失分别为
$$
C(\nu)=\sum_i q_i\int_K d(x_i,y)\,\mathrm d\nu_i(y),\qquad
Z(\nu)=\sum_i q_i\int_K\ell(y)\,\mathrm d\nu_i(y).
\tag{9.2}
$$
这里下标 $i$ 始终索引名义原子，终点仍用变量 $y$ 表示，不必也是原来的样本之一。

**引理 9.1（可达的成本和损失）。** 全部行产生的点对 $(C(\nu),Z(\nu))$ 构成一个紧凸集。对于 $r\ge0$，$\mathcal V(r)$ 正是该集合在 $C\le r$ 下的最大 $Z$，特别地存在最坏分布。

**证明。** 以连续函数积分定义概率测度的弱拓扑。由 Riesz 表示与 Banach–Alaoglu 定理，$\mathcal P(K)$ 紧：它对应 $C(K)^*$ 单位球中满足正性与 $\nu(1)=1$ 的弱星闭子集。$N$ 个行的乘积紧，成本和损失是连续函数积分的线性组合，故点对的像紧；逐行可取混合，因此该像凸。若固定第二边缘 $p$，再加上 $\sum_i q_i\int a\,\mathrm d\nu_i=\int a\,\mathrm dp$ 对每个 $a\in C(K)$ 的闭条件，仍紧、且非空（可取每行都是 $p$）。故定义 $W_1$ 的最小成本能取得。于是 $W_1(q,p)\le r$ 等价于至少有一份成本不超过 $r$、第二边缘为 $p$ 的计划。$C\le r$ 的点对集合非空，因原地不动的计划成本为零；在这紧集合上可取最大 $Z$。

## 9.2 从整个分布问题得到一个非负价格

**定理 9.2（紧空间中的标量运输对偶）。** 定义每个名义位置在价格 $\eta\ge0$ 时的净损失上界
$$
\phi_i(\eta)=\max_{y\in K}[\ell(y)-\eta d(x_i,y)].
$$
则对所有 $r\ge0$，
$$
\mathcal V(r)=\inf_{\eta\ge0}\left\{\eta r+\sum_i q_i\phi_i(\eta)\right\}.
\tag{9.3}
$$
当 $r>0$，此下确界由有限的 $\eta$ 取得。

**证明。** 对任意成本不超过 $r$ 的计划，$Z\le \eta r+(Z-\eta C)$，并且按 (9.2) 有 $Z-\eta C\le\sum_i q_i\phi_i(\eta)$，这给右侧上界。对固定 $\eta$ 放开预算限制，每行可以把全部质量放到一个实现其最大值的终点（连续函数在紧空间取最大），所以
$$
\sup_{\nu}\big(Z(\nu)-\eta C(\nu)\big)=\sum_i q_i\phi_i(\eta).
\tag{9.4}
$$
这个等式说的是惩罚问题，不能在没有检查预算的情况下将其某个最优计划直接当成原问题的最优计划。

由引理 9.1，$\mathcal V$ 在 $[0,\infty)$ 上有限且非降；逐行混合两个最优计划可知它凹。对 $r>0$，取
$$
\eta=\sup_{t>r}\frac{\mathcal V(t)-\mathcal V(r)}{t-r}.
$$
每个右割线斜率都非负，并由凹性小于等于每个左割线斜率；例如与 $r/2$ 的割线给一个有限上界。所以 $\eta$ 有限且非负，并且
$$
\mathcal V(t)\le\mathcal V(r)+\eta(t-r)\qquad(t\ge0).
\tag{9.5}
$$
对任何计划，$Z(\nu)\le\mathcal V(C(\nu))$。由 (9.5) 得 $Z-\eta C\le\mathcal V(r)-\eta r$。取所有计划的上确界并用 (9.4)，给出上界的反方向；因此该 $\eta$ 实现 (9.3)。

若 $r=0$，零成本迫使每行都停在 $x_i$，所以 $\mathcal V(0)=\sum_i q_i\ell(x_i)$。另一方面，$\phi_i(\eta)\ge\ell(x_i)$，且给定任意 $\epsilon>0$，可选 $\delta>0$，使 $d(y,x_i)<\delta$ 时 $\ell(y)\le\ell(x_i)+\epsilon$ 对所有 $i$ 成立。对距离至少 $\delta$ 的点，$\ell(y)-\eta d(x_i,y)\le\|\ell\|_\infty-\eta\delta$，当 $\eta$ 大时同样不超过 $\ell(x_i)+\epsilon$。于是 $\phi_i(\eta)\to\ell(x_i)$，取得的是下确界相等，不保证有限价格。更一般的运输距离分布鲁棒对偶见 [Gao 与 Kleywegt 的原论文](https://arxiv.org/abs/1604.02199) 及 [Mohajerin Esfahani 与 Kuhn 的原论文](https://arxiv.org/abs/1505.05116)；本章没有从紧空间结论推出非紧空间的最坏分布存在性或任何采样置信保证。

## 9.3 一个能用 Lipschitz 常数读出的界

若 $\ell$ 是 $L$-Lipschitz 函数，则在 $\eta=L$ 时代入 (9.3)，$\ell(y)-L d(x_i,y)\le\ell(x_i)$，等号可取 $y=x_i$。所以
$$
\mathcal V(r)\le\int \ell\,\mathrm dq+Lr.
\tag{9.6}
$$
也可直接在每份运输计划上积分 $\ell(y)-\ell(x_i)\le Ld(x_i,y)$ 得到。不应总把右侧当成精确最坏值，因为空间中可能没有足够多的点可以按这个斜率继续增加损失。

**例 9.3（先上涨后饱和）。** 取 $K=[0,1]$、$q=\delta_{1/4}$、$\ell(y)=\min(2y,1)$。由 (9.6) 和最大可能损失 $1$，$\mathcal V(r)\le\min(1/2+2r,1)$。把全部概率移到 $\min(1/4+r,1/2)$ 恰达到右侧。对 $0<r<1/4$，价格 $\eta=2$ 给出正确上界；对 $r\ge1/4$，价格 $\eta=0$ 即取到 $1$。同一个 Lipschitz 常数可以在一段距离里完全准确，超过之后却不再是合适的边际价格。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 在有限情景集合上取离散距离 $d(i,j)=\mathbf1_{\{i\ne j\}}$。证明 $W_1(q,p)=d_{\rm TV}(p,q)$（允许 $q$ 有零概率坐标），并将 (9.3) 化为 (8.4) 的形式。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 取 $K=[0,1]$、$q=\delta_0$、$\ell(y)=\sqrt y$。计算 $\mathcal V(r)$，求 $0<r<1$ 时的一个最优价格，并证明 $r=0$ 时没有有限的最优价格。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 在 $K=[0,1]$ 取 $q=\tfrac35\delta_{1/4}+\tfrac25\delta_{3/4}$、$\ell(y)=y$。求每个 $r\ge0$ 的 $\mathcal V(r)$，给出一份逐行可验证的最优运输计划与一个对偶价格。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 在 $K=\{0,1,3\}$ 用通常距离，取 $q=\delta_0$，三个终点的损失依次为 $(0,3,4)$。求 $\mathcal V(r)$ 的分段公式并给出最优计划，说明为何小预算时要先搬到损失不是最高的点。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 设 $r>0$，给定 (9.3) 中一个最优价格 $\eta$。证明一个可行计划最优，当且仅当每一行都把全部质量放在对应的净损失最大点集合内，且 $\eta(r-C(\nu))=0$。为什么价格为零不意味着预算一定会用完？

</div>
