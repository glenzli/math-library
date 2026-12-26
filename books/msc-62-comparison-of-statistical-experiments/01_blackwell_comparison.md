# 第一章　从一种读数能否重现另一种

两台装置都用一个信号报告零件是否异常。第一台有十分之一的概率把信号报反，第二台有十分之三的概率报反。这两个误报比例对合格件和不合格件分别成立。如果只有第一台，可以按一条事先定好的抽签规则翻转其信号，做出一份在两种状态下都像第二台的读数。这样，靠第二台读数制定的放行或复检规则就可以直接移到第一台。更一般地，如果第一台在每种决策问题上都至少一样好，我们能否反过来找到这样一条共同的抽签规则？

## 1.1 比较的是一族观测分布

**定义 1.1（有限统计试验）。** 固定非空有限参数集 $\Theta$。试验 $\mathcal E$ 指定一个非空有限观测集 $\mathcal X$，以及对每个 $\theta\in\Theta$ 的质量函数 $P_\theta\in\Delta(\mathcal X)$。这里 $\Delta(S)$ 表示非空有限集 $S$ 上的概率向量。第二个试验 $\mathcal F$ 在非空有限观测集 $\mathcal Y$ 上给出 $Q_\theta\in\Delta(\mathcal Y)$，使用同一个参数索引。不同参数允许产生相同的观测分布。

**定义 1.2（核与试验比较）。** 随机核 $K$ 从 $\mathcal X$ 到 $\mathcal Y$，为每个 $x\in\mathcal X$ 指定一行概率向量 $K(\cdot\mid x)\in\Delta(\mathcal Y)$。先抽 $X\sim P_\theta$，再按这行概率取新读数 $Y$，所得分布记为
$$
(P_\theta K)(y)=\sum_{x\in\mathcal X}P_\theta(x)K(y\mid x).
\tag{1.1}
$$
各项非负，先对 $y$ 求和得 $\sum_x P_\theta(x)=1$。读数 $x$ 若在某状态下概率为零，该行在式（1.1）里的权重也是零。核仍在每个读数上都有定义。若存在同一个 $K$，使 $P_\theta K=Q_\theta$ 对所有 $\theta$ 成立，就写 $\mathcal E\succeq\mathcal F$，称 $\mathcal E$ 在 Blackwell 意义下至少和 $\mathcal F$ 一样有信息。

若还有从 $\mathcal Y$ 到另一有限集 $\mathcal Z$ 的核 $L$，先用 $K$、再用 $L$ 所得核满足
$$
(KL)(z\mid x)=\sum_{y\in\mathcal Y}K(y\mid x)L(z\mid y).
$$
每行的概率和为一，交换有限求和给出 $(P_\theta K)L=P_\theta(KL)$。因此 $\mathcal E\succeq\mathcal F$ 和 $\mathcal F\succeq\mathcal G$ 蕴含 $\mathcal E\succeq\mathcal G$。每个试验经恒等核可重现自身。若两个方向都成立，就称两试验 **Blackwell 等价**。观测标签、观测集大小和是否有多余的抽签步骤都可以不同。

**例题 1.3（把较准确的二元读数调成较大的误差率）。** 对 $0\le p\le1/2$，记 $\mathcal E_p$ 为参数和读数均取 $0,1$ 的试验，真参数为 $\theta$ 时，读数以概率 $p$ 等于 $1-\theta$，其余时候等于 $\theta$。读到信号后独立地以概率 $t$ 翻转一次，最后报反的概率为
$$
p(1-t)+(1-p)t=p+(1-2p)t.
$$
取 $p=1/10$、$t=1/4$，所得误差率为 $3/10$。代入式（1.1），源试验在状态 $0$ 的分布 $(9/10,1/10)$ 变为 $(7/10,3/10)$，在状态 $1$ 则变为 $(3/10,7/10)$。因此同一条抽签规则重现了目标试验的两行分布。一般地，若 $0\le p\le q\le1/2$ 且 $p<1/2$，可取 $t=(q-p)/(1-2p)\in[0,1/2]$，得到 $\mathcal E_p\succeq\mathcal E_q$。若 $p=q=1/2$，恒等核即可。

## 1.2 重现读数就能重现决策风险

在试验 $\mathcal E$ 中，给定非空有限行动集 $A$ 和有限实值损失 $\ell\colon\Theta\times A\to\mathbb R$，随机决策规则是从 $\mathcal X$ 到 $A$ 的核 $D$。在真参数 $\theta$ 下，平均损失为
$$
R_{\mathcal E}(\theta,D)=\sum_{a\in A}(P_\theta D)(a)\ell(\theta,a).
\tag{1.2}
$$
其余记号对试验 $\mathcal F$ 用 $\mathcal Y,Q_\theta$ 同样定义。给定先验 $\pi\in\Delta(\Theta)$，记 $b_{\mathcal E}(\pi,\ell)$ 为在 $\mathcal E$ 中对所有规则 $D$ 取得的最小先验加权风险 $\sum_\theta\pi(\theta)R_{\mathcal E}(\theta,D)$。有限个单纯形的直积闭且有界，目标是决策规则的连续线性函数，故最小值达到。

若 $K$ 精确重现 $\mathcal F$，则对任一基于 $\mathcal F$ 的规则 $L$，在 $\mathcal E$ 中实行 $KL$。对每个 $\theta$ 都有 $P_\theta(KL)=Q_\theta L$，所以状态逐一对应，行动分布和风险均原样复现。同时重现所有状态比仅让一个先验平均相等提出了更强的要求。下面用一个特意选出的决策问题证明，若共同核不存在，确实有某个平均风险会暴露这种差别。

## 1.3 用一个决策问题证明试验不能重现

**定理 1.4（有限 Blackwell 判别）。** 对具有共同非空有限参数集的两个有限试验 $\mathcal E,\mathcal F$，下列三项等价。

1. $\mathcal E\succeq\mathcal F$。
2. 对任何非空有限行动集 $A$、损失 $\ell\colon\Theta\times A\to[0,1]$ 和基于 $\mathcal F$ 的规则 $L$，存在基于 $\mathcal E$ 的规则 $D$，使 $R_{\mathcal E}(\theta,D)\le R_{\mathcal F}(\theta,L)$ 对每个 $\theta\in\Theta$ 成立。
3. 对任何这样的 $A,\ell$ 与任何先验 $\pi\in\Delta(\Theta)$，有 $b_{\mathcal E}(\pi,\ell)\le b_{\mathcal F}(\pi,\ell)$。

**证明。** 核复合已证明第 1 项推出第 2 项，而且在有重现核时可以让风险逐项相等。给定先验，在第 2 项取一个使 $\mathcal F$ 的平均风险达到最小的规则 $L$。对逐项不等式加权，再用 $\mathcal E$ 的最小平均风险至多为所得规则的平均风险，得到第 3 项。

反过来，设没有重现核。把每个候选核 $K$ 的输出分布排成数组 $S=((P_\theta K)(y))_{\theta,y}$，记全体可达数组为 $\mathcal C\subseteq\mathbb R^{\Theta\times\mathcal Y}$，目标数组为 $Q=(Q_\theta(y))_{\theta,y}$。核空间是单纯形的有限直积，因而非空、紧且凸。式（1.1）给出线性映射，所以 $\mathcal C$ 也非空、紧且凸，而 $Q$ 在 $\mathcal C$ 外。

在 $\mathcal C$ 中取离 $Q$ 的欧氏距离最小的数组 $S_*$，记 $W=S_*-Q\ne 0$。对任意 $S\in\mathcal C$，线段 $S_*+t(S-S_*)$ 在 $0\le t\le1$ 时仍可达。平方距离沿该线段在 $t=0$ 处的右导数非负，故 $\langle W,S-S_*\rangle\ge0$。这里内积对所有 $(\theta,y)$ 逐项求和。于是
$$
\langle W,S-Q\rangle
= \langle W,S-S_*\rangle+\|W\|_2^2
\ge \|W\|_2^2>0.
\tag{1.3}
$$
把行动集取为 $\mathcal Y$ 本身。令 $c=\max_{\theta,y}|W_{\theta y}|>0$，用损失
$$
\ell(\theta,y)=\frac{W_{\theta y}+c}{2c}\in[0,1]
$$
和均匀先验。此时 $\mathcal E$ 的任何决策规则都只是一个从 $\mathcal X$ 到 $\mathcal Y$ 的核，其行为分布是某个 $S\in\mathcal C$。$\mathcal F$ 可直接把读数 $y$ 报为行动，其行为分布为 $Q$。由于 $S$ 和 $Q$ 各行的总和都为一，加上常数 $c$ 的部分在风险差中消掉。由式（1.3），基于 $\mathcal E$ 的任一规则，其先验平均风险比报告读数的规则至少大 $\|W\|_2^2/(2c|\Theta|)$。因此 $b_{\mathcal E}(\pi,\ell)>b_{\mathcal F}(\pi,\ell)$，与第 3 项矛盾。

有限反向证明的关键是，每一个 $(\theta,y)$ 坐标都可以看作在状态 $\theta$ 下选择行动 $y$ 的概率。分离数组 $W$ 的各个系数正好可以变成对这些行动的损失。加常数、再按正数缩放，把损失放进 $[0,1]$ 后仍保留比较的方向。

## 1.4 能弃去的记录与不能补回的信号

从原读数 $X$ 提取统计量 $\tau(X)$ 时，总能从原试验重现摘要试验，只需用确定核报告 $y=\tau(x)$。如果给定摘要 $y$ 后，原读数的条件分布可以用同一行 $J(\cdot\mid y)$ 表示，对所有使 $y$ 有正概率的参数都适用，那么可以从摘要重现原试验。对任何有正概率的摘要，$J(\cdot\mid y)$ 支持在集合 $\{x:\tau(x)=y\}$ 上。对在所有参数下概率都为零的摘要，任选一行概率向量。对每个 $\theta,x$，用 $\tau$ 的这些纤维分解全概率，就得到 $(Q_\theta J)(x)=P_\theta(x)$。这给出充分摘要如何实现两个试验的等价。

二元误差模型则给出严格的方向。取均匀先验，猜中状态损失为零，猜错为一。在 $\mathcal E_p$ 中，读数等于真参数的后验概率为 $1-p$，报读数的错误率为 $p$。由于 $p\le1/2$，逐读数选后验概率较大的状态便给出最小风险 $p$。对 $p<q$，$\mathcal E_q$ 的风险 $q$ 严格更大，所以这个决策问题排除了反向重现。下一章把这种无法完全重现的差距写成一个能计算的数。

## 习题

<div data-mb-exercise="experiments-01-expand-and-forget">

**练习 1.1。** 某二元试验的两行分别为 $(3/4,1/4)$、$(1/4,3/4)$。给每个读数 $x$ 加一个标记 $a$ 或 $b$，在 $x=0$ 上按 $(1/3,2/3)$ 抽取，在 $x=1$ 上按 $(2/3,1/3)$ 抽取。写出新试验以 $(0,a),(0,b),(1,a),(1,b)$ 为列的观测表，并给出两方向的重现核。

</div>

<div data-mb-exercise="experiments-01-binary-reversal">

**练习 1.2。** 对二元误差模型，写出把 $\mathcal E_{1/8}$ 变为 $\mathcal E_{3/8}$ 的二行二列核。用一个具体选择的先验和损失证明反向重现不成立。

</div>

<div data-mb-exercise="experiments-01-one-prior-all-losses">

**练习 1.3。** 固定一个满足 $\pi(\theta)>0$ 对所有参数成立的先验。证明若对这个固定先验及所有有限行动集与 $[0,1]$ 值损失都有 $b_{\mathcal E}\le b_{\mathcal F}$，则仍有 $\mathcal E\succeq\mathcal F$。说明只用集中在一个状态的先验时，为什么不能得到这个反向结论。

</div>

<div data-mb-exercise="experiments-01-incomparable-partitions">

**练习 1.4。** 令 $\Theta=\{0,1,2\}$。试验 $\mathcal E$ 报告参数是否为 0，试验 $\mathcal F$ 报告参数是否为 1。比较两个方向的重现可行性，并各找一个能体现严格 Bayes 风险差的二元判断问题。

</div>

<div data-mb-exercise="experiments-01-explicit-separating-loss">

**练习 1.5。** 设源试验为 $\mathcal E_{1/4}$，目标试验为 $\mathcal E_0$，目标数组就是二行二列的恒等矩阵。证明定理 1.4 中离目标最近的可达数组为源试验原来的分布表。求分离系数数组 $W$，以及规范化后得到的损失函数。

</div>
