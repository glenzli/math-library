# 第二章　重现有误差时会损失多少决策能力

只知道检测台已经完成一轮操作，却没看到读数。此时用抽签猜它的报告，在所有状态下都只能使用同一份抽签分布。如果检测台的信号很可靠，这份分布就难以同时模仿合格件和不合格件的报告。模仿做到最好时，两种状态中较大的误差有多少？要把这个误差换算成决策代价，先需要一个能控制任意有界损失的概率距离。

## 2.1 一个概率距离怎样控制损失差

**定义 2.1（有限总变差距离）。** 对同一非空有限集 $S$ 上的概率向量 $p,q$，令
$$
\|p-q\|_{\mathrm{TV}}=\tfrac12\sum_{s\in S}|p(s)-q(s)|.
$$
由于 $\sum_s(p(s)-q(s))=0$，差向量的正部质量与负部质量相同，均等于这个距离。因此它等于 $\max_{U\subseteq S}|p(U)-q(U)|$。任何集合上的带符号差值都介于正负部总量之间，取 $U=\{s:p(s)>q(s)\}$ 即达上界。它的值在 $[0,1]$ 内。从绝对值的三角不等式还可得，同一集合上的任意三个概率满足通常的三角不等式。

**引理 2.2（有界期望与核收缩）。** 若 $f\colon S\to[0,1]$，则
$$
\left|\sum_{s\in S}(p(s)-q(s))f(s)\right|\le\|p-q\|_{\mathrm{TV}}.
\tag{2.1}
$$
若 $K$ 是从 $S$ 到另一非空有限集 $T$ 的随机核，则
$$
\|pK-qK\|_{\mathrm{TV}}\le\|p-q\|_{\mathrm{TV}}.
\tag{2.2}
$$

**证明。** 在式（2.1）中，正差值的贡献至多为正部总量，负差值的贡献至少是负部总量的相反数，因为 $0\le f(s)\le1$。对式（2.2），对每个 $t\in T$ 用三角不等式展开 $|(pK)(t)-(qK)(t)|$，再求和，得到
$$
\begin{aligned}
\sum_{t\in T}|(pK)(t)-(qK)(t)|
&\le\sum_{t\in T}\sum_{s\in S}|p(s)-q(s)|K(t\mid s)\\
&=\sum_{s\in S}|p(s)-q(s)|.
\end{aligned}
$$
等号一步用了每行 $K(\cdot\mid s)$ 的概率和为一。两边除以二即得结论。

式（2.1）适用于 $[0,1]$ 值的各种损失，式（2.2）给出后续处理后误差的上界。这两条性质允许把相继两个试验的近似重现串起来。

## 2.2 定向误差的最小值与三角不等式

**定义 2.3（单向缺陷）。** 沿用[第一章](01_blackwell_comparison.md)的有限试验 $\mathcal E,\mathcal F$，用 $\mathcal E$ 逼近 $\mathcal F$ 的缺陷（deficiency）为
$$
\delta(\mathcal E,\mathcal F)
=\inf_{K:\mathcal X\to\Delta(\mathcal Y)}
\max_{\theta\in\Theta}\|P_\theta K-Q_\theta\|_{\mathrm{TV}}.
\tag{2.3}
$$
第一个试验提供读数，第二个试验提供希望重现的分布。取最坏状态是为了使用一个共同核，并对每个状态给出相同的误差保证。

**命题 2.4（最小点与三角不等式）。** 对具有共同非空有限参数集的有限试验，式（2.3）的下确界达到，且 $\delta(\mathcal E,\mathcal F)\in[0,1]$。其值为零当且仅当 $\mathcal E\succeq\mathcal F$。若 $\mathcal G$ 也使用同一参数集，则
$$
\delta(\mathcal E,\mathcal G)
\le\delta(\mathcal E,\mathcal F)+\delta(\mathcal F,\mathcal G).
\tag{2.4}
$$

**证明。** 式（2.3）的核空间是有限个单纯形的直积，非空、闭有界。对每个状态，核经有限线性运算得到 $P_\theta K$，总变差由绝对值的有限和给出。因此在核空间上取有限个这样的连续函数的最大值仍连续，最小值存在。总变差的范围给出上下界。若存在精确重现核，目标值取零。反过来，最小值为零时，由取到最小值的同一个核使全部状态的总变差都为零，故其输出分布与对应的 $Q_\theta$ 相同。

设第三个试验的观测律为 $W_\theta$。取使 $\mathcal E$ 到 $\mathcal F$ 的缺陷达到最小的核 $K$，以及使 $\mathcal F$ 到 $\mathcal G$ 的缺陷达到最小的核 $L$。对每个 $\theta$ 比较 $P_\theta(KL)$ 与 $W_\theta$，
$$
\begin{aligned}
\|P_\theta(KL)-W_\theta\|_{\mathrm{TV}}
&\le \|(P_\theta K)L-Q_\theta L\|_{\mathrm{TV}}
   +\|Q_\theta L-W_\theta\|_{\mathrm{TV}}\\
&\le \|P_\theta K-Q_\theta\|_{\mathrm{TV}}
   +\|Q_\theta L-W_\theta\|_{\mathrm{TV}}.
\end{aligned}
$$
先取状态的最大值，再用 $KL$ 是一个候选核，即得式（2.4）。

两个方向可以合在一起，得到对称的 Le Cam 距离
$$
d_{\mathrm{LC}}(\mathcal E,\mathcal F)
=\max\{\delta(\mathcal E,\mathcal F),\delta(\mathcal F,\mathcal E)\}.
$$
式（2.4）分别用于两个方向，再取最大值，就给出这个距离的三角不等式。它取零时，两个试验可以相互精确重现。把 Blackwell 等价的试验归在同一类后，这个距离在等价类上良定义。事实上，把一个试验换成与它等价的试验，三角不等式两次应用给出相反方向的两个距离不等式，因而距离保持相等。

## 2.3 控制同一个行动规则的风险变化

**定理 2.5（有界损失的传递）。** 给定有限试验 $\mathcal E,\mathcal F$、非空有限行动集 $A$、损失 $\ell\colon\Theta\times A\to[0,1]$，以及基于 $\mathcal F$ 的任意规则 $L$。取达到式（2.3）最小值的核 $K$，基于 $\mathcal E$ 实行 $KL$，则
$$
\bigl|R_{\mathcal E}(\theta,KL)-R_{\mathcal F}(\theta,L)\bigr|
\le\delta(\mathcal E,\mathcal F)\qquad(\theta\in\Theta).
\tag{2.5}
$$
特别地，对任意先验 $\pi$，
$$
b_{\mathcal E}(\pi,\ell)\le b_{\mathcal F}(\pi,\ell)+\delta(\mathcal E,\mathcal F).
\tag{2.6}
$$

**证明。** 固定 $\theta$。把目标规则给出的行动损失先对抽签取平均，定义
$$
f_\theta(y)=\sum_{a\in A}L(a\mid y)\ell(\theta,a).
$$
它取值于 $[0,1]$。式（2.5）中的风险差是 $f_\theta$ 在 $(P_\theta K)$ 和 $Q_\theta$ 下的期望差，故由式（2.1）至多为 $\|P_\theta K-Q_\theta\|_{\mathrm{TV}}$。这个距离至多为 $\delta(\mathcal E,\mathcal F)$，因为 $K$ 达到最小最坏误差。给定先验后，在 $\mathcal F$ 中取 Bayes 最优的 $L$，把逐状态的风险上界乘以先验权重求和。$\mathcal E$ 的 Bayes 风险至多是它采用 $KL$ 时的加权风险，得式（2.6）。

对一般有限实值损失，令 $w_\theta=\max_a\ell(\theta,a)-\min_a\ell(\theta,a)$。该状态的损失先减去最小值，再在 $w_\theta>0$ 时除以 $w_\theta$，即可用同一证明把式（2.5）的上界改为 $w_\theta\delta(\mathcal E,\mathcal F)$。若 $w_\theta=0$，任何行动给出的损失都相同，风险差为零。于是式（2.6）的附加项可以写为 $\delta(\mathcal E,\mathcal F)\sum_\theta\pi(\theta)w_\theta$。

## 2.4 一张空白读数表能逼近什么

**例题 2.6（无观测与二元误差信号）。** 参数仍为 $\Theta=\{0,1\}$。记 $\mathcal E_*$ 为只有一个固定读数的试验，目标 $\mathcal E_p$ 为第一章的二元误差模型，$0\le p\le1/2$。任何从 $\mathcal E_*$ 到 $\mathcal E_p$ 的核都只能选择一个共同的报告概率 $r\in[0,1]$，以概率 $r$ 报 1。目标在两个状态下报 1 的概率分别为 $p$ 和 $1-p$。对两个二元分布，总变差等于报 1 的概率之差的绝对值，因此
$$
\delta(\mathcal E_*,\mathcal E_p)
=\min_{r\in[0,1]}\max\{|r-p|,\,|r-(1-p)|\}=\tfrac12-p.
\tag{2.7}
$$
任何 $r$ 到这两个端点的距离之和至少为 $1-2p$，最大距离至少为半数。取中点 $r=1/2$ 后，两段距离相等，达到这个下界。反向只要把任意二元读数都送到固定读数，就有 $\delta(\mathcal E_p,\mathcal E_*)=0$。当 $p=1/2$ 时，两方向都是零。当 $p=0$ 时，忽略状态的模拟与目标之间的最坏差距为 $1/2$。

用均匀先验及猜错损失为一的判断问题再算一次。没有读数时，任取一个行动或抽签，平均猜错率都是 $1/2$。有二元信号时，跟随信号达到最小风险 $p$，如第一章所证。这一次 Bayes 风险差恰好是 $\tfrac12-p$，由此也能从式（2.6）独立核验缺陷的下界。

## 习题

<div data-mb-exercise="experiments-02-binary-deficiency">

**练习 2.1。** 对 $p,q\in[0,1/2]$，求 $\delta(\mathcal E_p,\mathcal E_q)$。给出能达到上界的核，并用一个两行动决策问题证明下界。

</div>

<div data-mb-exercise="experiments-02-perfect-report">

**练习 2.2。** 参数集合有 $m\ge 1$ 个元素。试验 $\mathcal E$ 只给出固定读数，试验 $\mathcal F$ 直接报告真实参数。求两个方向的缺陷，以及从 $\mathcal E$ 模拟 $\mathcal F$ 的最优概率向量。用均匀先验、猜错损失为一时的 Bayes 风险核对所得结果。

</div>

<div data-mb-exercise="experiments-02-tight-triangle">

**练习 2.3。** 将 $\mathcal E_{1/2},\mathcal E_{1/4},\mathcal E_0$ 按此顺序代入式（2.4），说明该方向的三角不等式恰可取等。反向排列的三个单向缺陷各是多少？

</div>

<div data-mb-exercise="experiments-02-loss-range">

**练习 2.4。** 在 $\mathcal E_*$ 和 $\mathcal E_{1/4}$ 之间比较决策。取先验 $(1/3,2/3)$，猜对损失为零，误把 0 报成 1 的损失为 2，误把 1 报成 0 的损失为 1。求两个试验的 Bayes 风险。再从 $\mathcal E_*$ 用等概率的模拟信号重现 $\mathcal E_{1/4}$ 的跟随信号规则，核对两个状态的风险差与按损失范围修正的式（2.5）。

</div>

<div data-mb-exercise="experiments-02-incomparable-deficiencies">

**练习 2.5。** 回到练习 1.4 的两个二元报告试验。求两个方向的单向缺陷。对每个方向找一个能达到最小值的核，并说明为什么任何核都至少有一个状态承担这个误差。

</div>
