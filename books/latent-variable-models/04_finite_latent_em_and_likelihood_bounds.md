# 第四章　有限潜标签的 EM：下界、支撑与固定点

第一章把看不见的来源标签换成条件概率，再用这些概率更新混合比例。那道题的 E 步和 M 步都能直接算出来。现在若一条记录可能来自许多来源，或要同时更改比例与各来源的参数，仍可以这样做吗？一个办法是先把当前参数为每个标签给出的概率暂时固定，再比较新旧参数对这张概率表的解释。

固定概率表会得到比观测对数似然更容易处理的函数。它是一个下界，而且在旧参数处恰好与似然相接。我们要说清这为什么保证似然不降，也要看在某些标签权重变成零时，下界还能不能相减。

## 4.1 固定一份记录，把看不见的概率补出来

设 $x$ 是已观测到的固定记录，$\mathcal Z$ 是非空有限标签集。对每个参数 $\theta$，$f_\theta(x,z)$ 表示完整数据 $(x,z)$ 的联合概率质量，或相对于同一个数据参考测度的联合密度：对离散标签用计数测度。以下都假设所写的 $f_\theta(x,z)$ 在这份记录上取非负有限值。记
$$
L(\theta)=\sum_{z\in\mathcal Z} f_\theta(x,z),\qquad
\ell(\theta)=\log L(\theta),\qquad
\pi_\theta(z)=\frac{f_\theta(x,z)}{L(\theta)}
\quad\text{当 }L(\theta)>0 .
\tag{4.1}
$$
$\pi_\theta$ 是给定记录时潜标签的条件分布。连续数据这里用密度比选取一个条件分布版本，不是用两个点事件的概率相除。若 $L(\theta)=0$，约定 $\ell(\theta)=-\infty$，不要定义这时的 $\pi_\theta$。

**定义 4.1（相对熵与似然下界）。** 对 $\mathcal Z$ 上的两个概率向量 $q,\pi$，定义
$$
D(q\|\pi)=\sum_{z:\,q(z)>0}q(z)\log\frac{q(z)}{\pi(z)}.
$$
若存在 $q(z)>0$ 而 $\pi(z)=0$，取 $D(q\|\pi)=+\infty$；求和中省略 $q(z)=0$ 的项。另令 $H(q)=-\sum_{z:\,q(z)>0}q(z)\log q(z)$，以及
$$
\mathcal F(q,\theta)=\sum_{z:\,q(z)>0}q(z)\log f_\theta(x,z)+H(q).
\tag{4.2}
$$
若求和中出现 $f_\theta(x,z)=0$，约定 $\mathcal F(q,\theta)=-\infty$。这个约定区分了两种情形：概率表根本没给某标签质量，可以忽略该项；概率表给了正质量，而候选模型认为它不可能，则该记录在这张表下有负无穷的对数分数。

**引理 4.2（下界差多少）。** 设 $L(\theta)>0$。如果对每个满足 $q(z)>0$ 的标签都有 $f_\theta(x,z)>0$，则
$$
\ell(\theta)=\mathcal F(q,\theta)+D(q\|\pi_\theta),
\qquad D(q\|\pi_\theta)\ge0,
\tag{4.3}
$$
且相对熵等于零当且仅当 $q=\pi_\theta$。如果支撑条件不满足，式 (4.3) 不作等式相加，而是直接得到 $\mathcal F(q,\theta)=-\infty<\ell(\theta)$。特别地，对固定的 $\theta$ 且 $L(\theta)>0$，$\mathcal F(q,\theta)$ 在所有概率向量上被唯一地最大化于 $q=\pi_\theta$。

**证明。** 在支撑条件下代入 $\log f_\theta(x,z)=\ell(\theta)+\log\pi_\theta(z)$，利用 $\sum_z q(z)=1$，即得式 (4.3) 的等式。由 $\log s\le s-1$，且等号只在 $s=1$ 成立，
$$
D(q\|\pi_\theta)
\ge \sum_{z:\,q(z)>0} \bigl(q(z)-\pi_\theta(z)\bigr)
=1-\sum_{z:\,q(z)>0}\pi_\theta(z)\ \ge0.
$$
若相对熵为零，每一项所用的对数不等式均取等，故 $\pi_\theta(z)=q(z)$ 对 $q(z)>0$ 成立；这些值已占满概率一，其余标签的 $\pi_\theta$ 也都是零。反过来，当两分布相同时，每项为零。支撑缺失情形由定义 4.1，不能用 $-\infty$ 与 $+\infty$ 相消来推出等式。

## 4.2 为什么不必直接最大化观测似然

给定当前参数 $\eta$ 且 $L(\eta)>0$。E 步固定概率表 $q=\pi_\eta$。M 步比较
$$
Q(\theta\mid\eta)=\sum_{z:\,\pi_\eta(z)>0}\pi_\eta(z)\log f_\theta(x,z).
\tag{4.4}
$$
这是用旧参数给标签分配条件概率，但把各标签的完整数据对数似然交给候选参数计算；垂线左边是待优化的参数，右边是提供概率表的参数。由于 $H(\pi_\eta)$ 在比较 $\theta$ 时不变，比较 $Q$ 与比较 $\mathcal F(\pi_\eta,\cdot)$ 是一回事。若 $Q(\cdot\mid\eta)$ 最大值能取到，可以选一个最大点；若只找到令 $Q$ 不降的候选点，同样有下一条结论，常称为广义 EM 的一步。

**命题 4.3（两项共同决定似然增量）。** 若 $L(\eta)>0$ 且 $Q(\theta\mid\eta)\ge Q(\eta\mid\eta)$，则 $L(\theta)>0$，且
$$
\ell(\theta)-\ell(\eta)
=Q(\theta\mid\eta)-Q(\eta\mid\eta)+D(\pi_\eta\|\pi_\theta)\ge0.
\tag{4.5}
$$
在这一步里，似然严格增加当且仅当 $Q$ 严格增加或条件标签分布改变。只要 $Q(\theta\mid\eta)$ 有限，等式也适用，不要求其不降。

**证明。** $Q(\eta\mid\eta)$ 有限：旧条件概率为正的各项，旧完整似然也为正有限。因此在命题的不等式下，候选完整似然对旧支撑上的每个标签都严格为正，尤其 $L(\theta)>0$，可使用式 (4.3)。对 $q=\pi_\eta$，分别在 $\theta$ 与 $\eta$ 处使用引理 4.2 再相减。两处的 $H(q)$ 相消，后一处相对熵是零，得到式 (4.5)。其两项非负，且第二项恰在条件标签分布相同时为零，所以得所述严格性。更一般地，$Q(\theta\mid\eta)$ 有限本身就保证了用到的支撑条件。

**例题 4.4（似然上升，而旧概率表下的分数下降）。** 对同一条记录，旧参数下两个完整质量为 $(1/4,1/4)$，一个候选的完整质量为 $(2/3,1/12)$；其余概率可以放在其他记录上。当前的条件标签概率为 $(1/2,1/2)$。观测质量从 $1/2$ 升为 $3/4$，所以 $\ell$ 增加 $\log(3/2)$。但
$$
Q(\theta\mid\eta)-Q(\eta\mid\eta)
=\frac12\log\frac{(2/3)(1/12)}{(1/4)(1/4)}
=\frac12\log\frac89<0.
$$
新条件标签概率是 $(8/9,1/9)$，所以 $D(\pi_\eta\|\pi_\theta)=\tfrac12\log(81/32)$。这正好填上式 (4.5) 的差额。提升 $Q$ 是确保似然上升的充分条件，不是所有似然上升的参数变化都必须提升 $Q$。

## 4.3 似然值不降，不等于参数已经解出来

如果似然值有有限上界，非降的对数似然序列一定有极限，这是实数序列的性质。它并不说明参数序列收敛，也不说明极限值就是全局最大值。对一个平滑的内点，可以先核对更弱的、真正能够推出的一阶结论。

**命题 4.5（光滑内点的梯度）。** 设参数在 $\mathbb R^d$ 的某开集内变化，固定 $\eta$ 为内点。若每个 $f_\theta(x,z)$ 在 $\eta$ 的一个共同开邻域内严格为正且可微，那么
$$
\left.\nabla_\theta Q(\theta\mid\eta)\right|_{\theta=\eta}
=\nabla \ell(\eta).
\tag{4.6}
$$
特别地，若 $\eta$ 在这个邻域内局部最大化 $Q(\cdot\mid\eta)$，则 $\nabla\ell(\eta)=0$。这不是全局最优的判据；参数在约束边界时，也不能用它直接推出零梯度。

**证明。** 因标签集有限，可逐项求导。将式 (4.1) 的 $\pi_\eta(z)$ 代入
$\sum_z\pi_\eta(z)\nabla_\theta\log f_\theta(x,z)|_{\theta=\eta}$，分子 $f_\eta(x,z)$ 与导数中的分母消去，得到
$$
\frac{1}{L(\eta)}\sum_z\left.\nabla_\theta f_\theta(x,z)\right|_{\theta=\eta}
=\nabla \ell(\eta).
$$
可微函数在开集内取局部最大值时梯度为零，所以有后一条结论。只要求广义 EM 的 $Q$ 不降时，在原地不动也满足条件，不能仅凭“没有移动”用这个推论判断驻点。

EM 的经典来源是 Dempster、Laird 与 Rubin 的 [Maximum Likelihood from Incomplete Data via the EM Algorithm（1977）](https://doi.org/10.1111/j.2517-6161.1977.tb01600.x)。这里的证明限于有限标签，且不额外假设参数序列的收敛性。

## 4.4 下一步已经提不高时，参数能停在哪里

似然增量趋于零以后，命题 4.5 仍不能直接用在参数聚点上。它要求在聚点重新作 E 步以后，这个点也能使自己的 $Q$ 最大。怎样把远处迭代的一次次最大化，传给从子列得到的极限？可以不追踪每次选择了哪个最大点，只追踪可获得的**最大改进量**。

**定理 4.6（紧参数域上精确 EM 的聚点）。** 固定记录 $x$ 和非空有限标签集 $\mathcal Z$。设 EM 的可行参数域是非空紧集 $K\subseteq\mathbb R^d$，且每个 $\theta\mapsto f_\theta(x,z)$ 在 $K$ 上连续、有限且严格为正。由 $\theta_0\in K$ 出发，每步取
$$
\theta_{k+1}\in\mathop{\arg\max}_{\theta\in K}Q(\theta\mid\theta_k),
\qquad k\ge0 .
$$
最大值总能取得。每个参数聚点 $\eta$ 都满足 $\eta\in\arg\max_{\theta\in K}Q(\theta\mid\eta)$，且 $\ell(\eta)$ 等于迭代似然值的极限。最大点不唯一时，每一步都可在其最大集内任选。

**证明。** 式（4.1）的分母在 $K$ 上严格正，且标签有限，所以 $\pi_\eta(z)$ 随 $\eta$ 连续。每个 $\log f_\theta(x,z)$ 也在 $K$ 上连续。由式（4.4），$Q(\theta\mid\eta)$ 在 $K\times K$ 上联合连续。因此对固定 $\eta$，$Q$ 在紧集 $K$ 上能达到最大值。记
$$
\Delta(\eta)=\max_{\theta\in K}Q(\theta\mid\eta)-Q(\eta\mid\eta).
\tag{4.7}
$$
$\Delta(\eta)\ge0$，因为候选点可以取 $\eta$ 自己。比较两次使用的旧参数 $\eta,\eta'$。两次最大值之差的绝对值满足
$$
\left|\max_{\theta\in K}Q(\theta\mid\eta)
-\max_{\theta\in K}Q(\theta\mid\eta')\right|
\le\sup_{\theta\in K}|Q(\theta\mid\eta)-Q(\theta\mid\eta')|.
$$
由于 $Q$ 在紧集 $K\times K$ 上一致连续，右端在 $\eta'\to\eta$ 时趋于零。再扣掉连续的对角值 $Q(\eta\mid\eta)$，得到 $\Delta$ 连续。

精确 M 步使 $Q(\theta_{k+1}\mid\theta_k)-Q(\theta_k\mid\theta_k)=\Delta(\theta_k)$。命题 4.3 给出
$$
0\le\Delta(\theta_k)\le\ell(\theta_{k+1})-\ell(\theta_k).
$$
$\ell$ 在 $K$ 上连续有界，似然值单调不降并趋于某个有限值 $\ell_\infty$，故相邻增量趋于零。若 $\theta_{k_j}\to\eta$，紧性保证 $\eta\in K$，连续性给出 $\Delta(\eta)=0$ 和 $\ell(\eta)=\ell_\infty$。$\Delta(\eta)=0$ 正是 $\eta$ 最大化自己的 $Q$。这里用的是每一步确实取得的最大改进。如果一步只要求 $Q$ 不降，就不能用这一步的增量控制 $\Delta$。

**原参数域可以较大。** 设原可行域是 $\Theta\subseteq\mathbb R^d$，初值 $\theta_0$ 的观测似然为正。若初始的超水平集
$$
K=\{\theta\in\Theta:\ell(\theta)\ge\ell(\theta_0)\}
$$
是紧集，且完整似然在 $K$ 上满足定理 4.6 的正性和连续性，就可在这个 $K$ 上构造最大改进量。对任意当前点 $\eta\in K$，若 $\theta\in\Theta\setminus K$ 且 $Q(\theta\mid\eta)$ 有限，则由命题 4.3 的等式及相对熵非负，
$$
Q(\theta\mid\eta)-Q(\eta\mid\eta)
\le\ell(\theta)-\ell(\eta)<0 .
$$
若 $Q(\theta\mid\eta)=-\infty$，也不能达到 $K$ 内的最大值。因此所有原域的最大点都在 $K$ 内，$K$ 内的最大点也是原域的最大点。原域上的精确 EM 从 $\theta_0$ 起始终留在 $K$，聚点也在**原域**上最大化自己的 $Q$。

**取极限后的导数条件。** 令 $\eta$ 是上述聚点，$\mathcal D$ 为相应的可行域，即定理 4.6 中的 $K$ 或紧超水平集情形中的原域 $\Theta$。若每个完整似然在 $\eta$ 的一个共同开邻域内有严格正的可微延拓，则可用命题 4.5 的式（4.6）。若 $\eta$ 是 $\mathcal D$ 的内点，就有 $\nabla\ell(\eta)=0$。若存在可行曲线 $c:[0,\varepsilon)\to\mathcal D$，$c(0)=\eta$，且右导数 $v=c'_+(0)$ 存在，则
$$
\nabla\ell(\eta)^\top v
=\left.\frac{\mathrm d}{\mathrm dt}Q(c(t)\mid\eta)\right|_{t=0+}\le0 .
$$
不等式来自 $Q(c(t)\mid\eta)\le Q(\eta\mid\eta)$。在凸约束下，可沿从 $\eta$ 到任意可行点的线段取这个方向导数。

如果在 $\ell_\infty$ 的水平上，满足 $\Delta(\eta)=0$ 的点只有一个，那么整个参数列趋于这个点。若参数列没有趋于它，就能选出与它的距离始终大于某个正数的子列，紧性会从中给出另一个聚点，与唯一性矛盾。反过来看练习 4.5，$-1$ 和 $1$ 都满足自己的 $Q$ 最大且似然同值，精确 EM 可以在两点之间交替。关于更一般的 EM 聚点结果，见 [C. F. Jeff Wu，*The Annals of Statistics* 11(1), 95–103（1983），定理 2](https://projecteuclid.org/journals/annals-of-statistics/volume-11/issue-1/On-the-Convergence-Properties-of-the-EM-Algorithm/10.1214/aos/1176346060.full)。这里用的是固定记录的有限标签、完整似然严格正和紧性给出的一种较窄情形。

**例题 4.7（两个来源，反复更新同一份记录）。** 沿用[第一章](01_introduction_to_latent_variable_models.md)的两个来源，标签 $0$ 与 $1$ 的出一概率分别为 $1/4$ 与 $3/4$。把标签 $1$ 的混合权重限制在 $K=[1/4,3/4]$，记录改成 $x=(1,0)$。在这个紧区间上，四种标签组的完整质量全部严格正。

从 $\eta=1/4$ 起算。对一和零的两条记录，来自标签 $1$ 的后验概率分别是
$$
\frac{3\eta}{1+2\eta}=\frac12,\qquad
\frac{\eta}{3-2\eta}=\frac1{10}.
$$
令这两项之和为 $m(\eta)$。去掉与候选参数无关的项，$Q(\theta\mid\eta)$ 是 $m(\eta)\log\theta+[2-m(\eta)]\log(1-\theta)$。它严格凹，最大点是把 $m(\eta)/2$ 截到 $K$ 内。此时 $m(\eta)/2=3/10\in K$，得到第一步。令 $p(\theta)=1/4+\theta/2$，观测似然 $p(\theta)(1-p(\theta))$ 从 $15/64$ 升到 $6/25$。

这个似然的对数在 $1/2$ 左侧导数严格正，在右侧导数严格负。因此两端各有指向区间内部的正方向导数，按定理 4.6 都不能是聚点。区间内唯一驻点是 $\theta=1/2$，且该点的两项后验是 $3/4,1/4$，它确实最大化自己的 $Q$。由聚点唯一性，继续在同一份记录上精确更新，整个参数序列趋于 $1/2$。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 固定一条记录，旧参数下两标签完整质量为 $(1/4,1/4)$，新参数下为 $(3/8,1/8)$，余下概率分配给其他记录。求观测似然变化、$Q$ 的变化和条件标签分布之间的相对熵，核对式 (4.5)。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 把上一题的新完整质量改为 $(3/4,0)$。判断从旧参数走到新参数时，观测似然和 $Q$ 各怎么变。然后交换新旧参数重算 $Q$ 与相对熵。为什么两个方向对支撑的要求不一样？

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 证明对固定 $\theta$，若概率表 $q$ 只能给标签子集 $A\subseteq\mathcal Z$ 分配质量，且 $\sum_{z\in A}f_\theta(x,z)>0$，那么 $\mathcal F(q,\theta)$ 的最大值为 $\log\sum_{z\in A}f_\theta(x,z)$，求能取到它的概率表。对三个完整质量 $(1/8,0,3/8)$，比较允许所有标签与只允许前两个标签时的结果。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 设 $n$ 对 $(X_i,Z_i)$ 在给定参数时相互独立，每对的完整似然是 $f_{\theta,i}(x_i,z_i)$。证明一旦各观测边际似然为正，给定整份数据的条件标签概率表可按 $i$ 相乘，并把整体的 $Q$ 写成 $n$ 个小表的和。若两条记录各有两个潜标签 $0,1$，在旧参数下条件分布分别为 $(1/4,3/4)$ 和 $(2/3,1/3)$，求两标签相同的条件概率和标签 $1$ 出现次数的条件期望。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 令参数 $\theta\in[-1,1]$，记录 $X\in\{a,b\}$，取 $\Pr_\theta(X=a)=(1+\theta^2)/3$，潜标签 $Z$ 是独立的公平二值变量。观测到 $a$。求每个当前参数下的全部精确 M 步解，构造一个似然值从某步起恒定而参数不收敛的精确 EM 序列。另判断内点 $\theta=0$ 是否为观测对数似然的驻点与最大点。

</div>

<div data-mb-exercise="ch04-ex06">

**练习 4.6（最大点恰好在约束边界）。** 将例题 4.7 的可行域改成 $[1/4,2/5]$，记录不变。若当前参数为 $2/5$，求两项后验概率、去掉区间约束时的 $Q$ 最大点和实际的精确 M 步。求 $\ell'(2/5)$，并核对定理 4.6 的约束方向条件。

</div>
