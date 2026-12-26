# 第二章　全局吸引子与完整有界轨道

在第一章的饱和模型里，最低模态有三个平衡，而从 $0$ 和 $1$ 之间出发的点会由小变大。若只看一条这样的轨道，它最终靠近 $1$。若允许从一个有界集合里为每个观察时间重新选初值，轨道可以在零附近先停留很久，再于观察时刻到达两平衡之间。描述所有有界初值的长期行为时，需要把这些中间状态也纳入同一个不变集合。

## 2.1 让晚到的状态有收敛子列

设 $(Z,d)$ 是非空度量空间，$S(t)$ 为 $Z$ 上的连续半流，沿用[第一章](01_heat_semigroups_and_absorbing_sets.md)的吸收集定义。对非空集 $A\subseteq Z$，记 $d(x,A)=\inf_{a\in A}d(x,a)$。对任意 $B\subseteq Z$ 置

$$
\operatorname{dist}(B,A)=\sup_{x\in B}d(x,A),
$$

其中空 $B$ 的值取零，非空 $B$ 可得到无穷值。称 $S(t)$ **渐近紧**，若对每个有界序列 $(x_j)_{j\ge1}$ 和每个 $t_j\to\infty$，都有子列 $S(t_{j_k})x_{j_k}$ 在 $Z$ 中收敛。这里有界的是初值序列。吸收性质可把晚到的轨迹值限制在共同有界集内，而渐近紧进一步保证收敛子列。

一个非空紧集 $\mathcal A$ 称为**全局吸引子**，若 $S(t)\mathcal A=\mathcal A$ 对所有 $t\ge0$ 成立，且 $\operatorname{dist}(S(t)B,\mathcal A)\to0$ 对每个有界集 $B$ 成立。等式中的一个包含保证从吸引子出发仍停留在其中，反向包含保证吸引子中的点有更早的原像，其中原像可以不唯一。吸引要求对每个有界初值集统一趋近。

<a id="dissipative-global-attractor-criterion"></a>

**定理 2.1（吸收与渐近紧性）。** 若 $S(t)$ 有非空有界吸收集 $B_0$，且渐近紧，则全局吸引子存在、唯一，并由

$$
\mathcal A=\bigcap_{T\ge0}\overline{\bigcup_{t\ge T} S(t)B_0} \tag{2.1}
$$

给出，其中闭包在 $Z$ 中取。

**证明。** 利用度量空间的闭包定义，$a\in\mathcal A$ 当且仅当存在 $b_j\in B_0$、$t_j\to\infty$，使 $S(t_j)b_j\to a$。若 $a\in\mathcal A$，从 $T=j$ 的闭包中选一个距离小于 $1/j$ 的点即可；反过来，对每个固定的 $T$，序列末尾都在对应的并集中，所以极限属于其闭包。固定 $b\in B_0$，对 $S(j)b$ 用渐近紧性得到极限子列，因此 $\mathcal A$ 非空。

为证紧性，对任意序列 $a_j\in\mathcal A$，选 $b_j\in B_0$、$t_j\ge j$ 使 $d(S(t_j)b_j,a_j)<1/j$。由渐近紧性，所选轨道点有收敛子列，其极限属于 $\mathcal A$，相应的 $a_j$ 子列也收敛到同一点。度量空间中的序列紧性即紧性。

若 $\operatorname{dist}(S(t)B_0,\mathcal A)$ 不趋于零，则存在 $\epsilon>0$ 和 $t_j\to\infty$、$b_j\in B_0$，使 $d(S(t_j)b_j,\mathcal A)\ge\epsilon$。渐近紧性给出这列轨道点的收敛子列，极限由 (2.1) 属于 $\mathcal A$，与固定正距离矛盾。故 $\mathcal A$ 吸引 $B_0$。对任意有界集 $B$，令 $t_B$ 为吸收时刻。当 $t\ge t_B$，有 $S(t)B\subseteq S(t-t_B)B_0$，所以也吸引 $B$。

固定 $s\ge0$。对 $a\in\mathcal A$，用 $S(t_j)b_j\to a$ 表示它，并用 $S(s)$ 连续性得到 $S(s+t_j)b_j\to S(s)a$，所以 $S(s)a\in\mathcal A$。要证反向包含，可略去有限个 $t_j<s$ 的项。对 $S(t_j-s)b_j$ 用渐近紧性，取收敛子列，其极限 $a_-$ 由 (2.1) 仍属于 $\mathcal A$。连续性和半流律给出 $S(s)a_-=a$，得到 $\mathcal A\subseteq S(s)\mathcal A$。

最后若 $\mathcal A'$ 也是全局吸引子，由 $\mathcal A$ 严格不变且有界，$\mathcal A'$ 对它的吸引给出 $\operatorname{dist}(\mathcal A,\mathcal A')=\operatorname{dist}(S(t)\mathcal A,\mathcal A')\to0$。由于 $\mathcal A'$ 闭，得到 $\mathcal A\subseteq\mathcal A'$。交换两者便得等式。$\square$

**反例 2.2（吸收不保证渐近紧）。** 令 $Z$ 为 $\ell^2$ 的闭单位球，取 $S(t)$ 恒等。$Z$ 是吸收集，但 $x_j=e_j$、$t_j=j$ 给出的像序列两两相距 $\sqrt2$，所以无收敛子列。若有全局吸引子，吸引整个 $Z$ 就要求 $Z\subseteq\mathcal A$，因为 $S(t)Z=Z$ 且 $\mathcal A$ 闭。于是 $\mathcal A=Z$，与 $Z$ 不紧矛盾。

## 2.2 能追溯到过去的状态

严格不变给出了各个更早时刻的原像。若这些原像能依次接上，就可在吸引子里生成一条完整轨道。称连续映射 $u\colon\mathbb R\to Z$ 为**完整轨道**，若对所有 $r\in\mathbb R$、$s\ge0$，有 $u(r+s)=S(s)u(r)$。完整轨道有界是指 $u(\mathbb R)$ 有界。

<a id="dissipative-bounded-complete-trajectories"></a>

**命题 2.3（完整有界轨道刻画）。** 只要连续半流有全局吸引子 $\mathcal A$，就有

$$
\mathcal A=\{u(0): u\text{ 是完整有界轨道}\}.
$$

**证明。** 对 $a_0\in\mathcal A$，由 $S(1)\mathcal A=\mathcal A$，递归选 $a_{-j}\in\mathcal A$ 使 $S(1)a_{-j}=a_{-j+1}$。对 $r\in\mathbb R$，选整数 $j\ge0$ 且 $r+j\ge0$，置 $u(r)=S(r+j)a_{-j}$。若增加 $j$，先用半流律将额外的整数步并入从 $a_{-j}$ 到后继原像的演化，结果不变。每个 $r$ 附近可用同一个足够大的 $j$，所以 $u$ 连续。对 $s\ge0$，在 $r,r+s$ 处采用同一个 $j$，由半流律得到完整轨道关系。正向不变性保证它的值全在紧集 $\mathcal A$ 中，因此有界。

反过来，若 $u$ 为完整有界轨道，取 $B=u(\mathbb R)$。对每个正整数 $j$，有 $u(0)=S(j)u(-j)\in S(j)B$。因此 $d(u(0),\mathcal A)\le\operatorname{dist}(S(j)B,\mathcal A)\to0$。吸引子闭，故 $u(0)\in\mathcal A$。$\square$

## 2.3 饱和的最低模态留下什么

回到 (1.2)。由命题 1.4，吸收集 $B_0$ 存在，且 $S(1)B_0$ 相对紧。对任意有界序列 $x_j$ 和 $t_j\to\infty$，充分大的 $j$ 已有 $S(t_j-1)x_j\in B_0$，故 $S(t_j)x_j\in S(1)B_0$。这给出渐近紧性。

现在可用完整轨道求全局吸引子。若 $u(r)$ 是完整有界轨道，则对 $n\ge2$、整数 $j\ge1$，有 $u_n(0)=e^{-n^2j}u_n(-j)$。因为 $|u_n(-j)|$ 统一有界，令 $j\to\infty$ 得 $u_n(0)=0$。对第一坐标同样观察过去，$|u_1(0)|=|G_j(u_1(-j))|\le(1-e^{-2j})^{-1/2}$，故 $|u_1(0)|\le1$。

反过来，$G_t$ 对 $[-1,1]$ 的限制连续，端点 $-1$、$1$ 都是其不动点，且像仍在该区间。由介值定理，它把区间映满。因此同样的完整轨道构造可在 $[-1,1]e_1$ 内进行。从每个 $a e_1$、$|a|\le1$ 都有一条完整有界轨道。由命题 2.3，得到

$$
\mathcal A=[-1,1]e_1.
$$

区间内的正、负初值分别向两个非零平衡移动。它们能出现在吸引子中，因为把观察时刻往前追溯，可以在同一集合内找到越来越早的初值，而无需让这些初值变得无界。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 对第一章的线性热半群 $T(t)$，证明闭单位球是吸收集，验证渐近紧性，并求全局吸引子。给出它吸引半径为 $R$ 的闭球的显式速率。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 在 $H=\ell^2$ 上取 $(R(t)u)_n=e^{-t/n^2}u_n$。证明每条轨道都趋于零，但不存在全局吸引子。提示以 $t_j=j$ 观察从 $e_j$ 出发的状态。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 对第一章的饱和模型，设 $0<|a|<1$。沿用 (1.2) 中 $G_t(a)$ 的公式到所有 $t\in\mathbb R$，证明 $u(t)=G_t(a)e_1$ 是有界完整轨道，求其在正、负无穷时的极限。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 证明定理 2.1 的两个条件也由全局吸引子的存在推出。可用全局吸引子的闭一邻域构造一个有界吸收集，并比较晚到状态与吸引子中的点来取得收敛子列。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 定义 $\widetilde S(t)u=(e^t u_1,e^{-4t}u_2,e^{-9t}u_3,\ldots)$。证明这是联合连续的线性半群，对每个正时间都把有界集映成相对紧集，却没有有界吸收集。指出定理 2.1 在此缺少哪个条件，并判断它是否渐近紧。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
