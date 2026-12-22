# 第五章　把原样本变成一次新的抽样实验

用几十天的读数算出平均值后，实验者常想知道：如果重新记录同样多的天数，均值会波动多少？只给出这一次的均值，无法回答这个问题；而从原分布再做一批观测通常又不现实。自助法（bootstrap）把每条已记录的读数当作一个等概率的抽样位置，重新抽出一批。它没有增加实际数据，估计的是统计量在重复抽样中的分布。本章先把这个新随机实验写清楚，再证明：对有界读数的均值和若干光滑修正，重复抽样确实复制了原统计量的一阶误差。

## 5.1 固定原数据，才谈重新抽样

设 $X_1,\ldots,X_n$ 独立同分布，公共分布为 $P$。对实值或向量值的可测函数 $h$，写
$$
P_nh=\frac1n\sum_{j=1}^n h(X_j),\qquad Ph=\mathbb E h(X_1)
$$
（后式仅在期望存在时使用）。保持原样本不变，独立均匀地抽取 $I_1,\ldots,I_n$，其中 $I_r$ 是第 $r$ 次重新抽样选中的原样本位置，取值于 $\{1,\ldots,n\}$，且全部 $I_r$ 独立于原样本。令
$$
X_r^\ast=X_{I_r},\qquad P_n^\ast h=\frac1n\sum_{r=1}^n h(X_r^\ast).
$$
下文以 $\mathbb P^\ast,\mathbb E^\ast$ 等表示给定全部原样本后的概率与期望。条件于原样本，$X_r^\ast$ 独立同分布，分布是 $P_n$；不条件于原样本时，不能据此说它们相互独立。例如若原分布连续，两个重抽样读数恰好相等的概率是 $1/n$，而两个独立的连续读数相等的概率为零。

令 $W_j=\sum_{r=1}^n\mathbf 1_{\{I_r=j\}}$ 表示第 $j$ 条记录被抽中的次数。于是
$$
\sum_{j=1}^n W_j=n,\qquad P_n^\ast h=\frac1n\sum_{j=1}^n W_j h(X_j).
$$
给定原数据，$W_j$ 的均值为 $1$、方差为 $1-1/n$；不同位置的次数协方差为 $-1/n$。原因是同一次抽取的两个不同位置互斥，协方差为 $-1/n^2$；不同抽取次数独立。对两个实值函数 $h,g$，直接把 $n$ 次抽取的协方差相加，也得到
$$
\mathbb E^\ast P_n^\ast h=P_nh,\qquad
\operatorname{Cov}^\ast(P_n^\ast h,P_n^\ast g)
=\frac{P_n(hg)-(P_nh)(P_ng)}{n}.
\tag{5.1}
$$
这里的式子对每个固定数据集都成立。原数据中有相同读数也无妨：抽的是位置，不是去重后的数值。

**例 5.1（两个尺度不要混淆）。** 对已观测的三条读数 $0,2,4$，每次重抽样的均值为 $2$、方差为 $8/3$。三次重抽样的平均值 $\overline X_3^\ast$ 仍以 $2$ 为中心，但条件方差是 $8/9$；根号尺度下 $\sqrt3(\overline X_3^\ast-2)$ 的条件方差则回到 $8/3$。如要估计原始随机误差 $\overline X_n-\mathbb E X_1$，用的是 $\overline X_n^\ast-\overline X_n$，不是 $\overline X_n^\ast$ 本身。前者的中心是零，后者的中心还留在数据的测量单位和位置上。

## 5.2 为什么条件分布出现原来的高斯极限

下面的有界数组引理也会用于第六章。它允许每一行的分布不同；行与行之间不需要独立。

**引理 5.2（有界独立行的中心极限定理）。** 对每个 $n$，设 $Y_{n,1},\ldots,Y_{n,n}$ 在 $\mathbb R^d$ 中独立同分布，均值为 $\mu_n$，协方差为 $\Sigma_n$。若存在同一个有限常数 $B$ 使 $\|Y_{n,r}\|\le B$ 几乎必然，且 $\Sigma_n\to\Sigma$（逐项），则
$$
\frac1{\sqrt n}\sum_{r=1}^n (Y_{n,r}-\mu_n)\Rightarrow\mathcal N_d(0,\Sigma).
\tag{5.2}
$$
允许 $\Sigma$ 奇异；右边是相应的退化高斯律。

**证明。** 固定 $t\in\mathbb R^d$，写 $Z=t^{\mathsf T}(Y_{n,1}-\mu_n)$。有 $\mathbb E Z=0$，$\mathbb E Z^2=t^{\mathsf T}\Sigma_n t$，且 $|Z|\le2B\|t\|$。由 $e^{iu}$ 的二阶泰勒式，其余项模至多 $|u|^3/6$，所以
$$
\mathbb E e^{iZ/\sqrt n}=1-\frac{t^{\mathsf T}\Sigma_n t}{2n}+O(n^{-3/2}).
$$
常数可依赖 $t,B$，不依赖 $n$。因行内独立，和的特征函数是上式的 $n$ 次幂，趋于 $\exp(-t^{\mathsf T}\Sigma t/2)$。矩阵极限仍对称半正定，此函数是 $\Sigma^{1/2}G$ 的特征函数，其中 $G$ 是标准高斯向量。由特征函数连续性定理即得（5.2）。

**定理 5.3（有界向量均值的自助相合性）。** 设 $h:\mathbb R\to\mathbb R^d$ 可测有界，$\mu=Ph$、$\Sigma=P[(h-\mu)(h-\mu)^{\mathsf T}]$。统计量 $\sqrt n(P_nh-\mu)$ 的分布，以及给定原数据的 $\sqrt n(P_n^\ast h-P_nh)$ 的分布，都弱收敛到同一个 $\mathcal N_d(0,\Sigma)$。第二个结论是对几乎所有无限原样本成立：固定其中一条样本序列，随 $n$ 改变其前 $n$ 项，所得条件分布弱收敛。

**证明。** 原样本用引理 5.2 的固定行分布情形。对条件分布，给定原样本后，第 $n$ 行的向量均值是 $P_nh$，协方差是
$$
\Sigma_n=P_n(hh^{\mathsf T})-(P_nh)(P_nh)^{\mathsf T}.
$$
强大数定律同时适用于有限个 $h$ 分量及其两两乘积，因此在同一概率一事件上 $\Sigma_n\to\Sigma$。对该事件上的每条固定样本序列使用引理 5.2 即可。这个论证比较的是随样本量变化的条件概率律，没有把某一份实际观测的误差当成已知常数来求分布。

**例 5.4（同一重抽样保住阈值之间的相关）。** 取 $h$ 的两个坐标为 $\mathbf 1_{\{X\le a\}}$、$\mathbf 1_{\{X\le b\}}$，其中 $a<b$。两阈值的极限协方差是 $F(a)[1-F(b)]$，因为同一条记录同时低于两阈值，恰当它低于 $a$。因此，区间 $(a,b]$ 的比例由两个阈值比例相减时，应使用同一次重抽样产生两个坐标。若给每一坐标另抽一套索引，条件协方差会变为零，除非原交叉协方差本来就是零，否则所算出的联合律就不对。

## 5.3 光滑变换后怎样重新定中心

有些估计量不是平均值，而是几个平均值的组合，例如原始二阶矩减均值的平方。取 $g:\mathbb R^d\to\mathbb R^k$，只要求它在含 $\mu$ 的开邻域内连续可微，邻域外假定已作可测的有限值定义。

**命题 5.5（条件增量的 Delta 方法）。** 在定理 5.3 的假设下，令 $A=Dg(\mu)$。对几乎所有原样本序列，给定原样本的
$$
\sqrt n\,[g(P_n^\ast h)-g(P_nh)]\Rightarrow\mathcal N_k(0,A\Sigma A^{\mathsf T}).
\tag{5.3}
$$
原统计量 $\sqrt n[g(P_nh)-g(\mu)]$ 也有同一非条件极限。

**证明。** 固定一条同时满足 $P_nh\to\mu$ 和 $\Sigma_n\to\Sigma$ 的样本序列。记 $V_n^\ast=\sqrt n(P_n^\ast h-P_nh)$。其条件二阶矩是 $\operatorname{tr}\Sigma_n$，故对任意 $L>0$，$\mathbb P^\ast(\|V_n^\ast\|>L)\le\operatorname{tr}\Sigma_n/L^2$。在 $\|V_n^\ast\|\le L$ 上，连接 $P_nh$ 与 $P_n^\ast h$ 的线段离 $\mu$ 至多 $\|P_nh-\mu\|+L/\sqrt n$，最终落在可微邻域的一只小球内。沿该线段积分导数，得到
$$
\bigl\|\sqrt n[g(P_n^\ast h)-g(P_nh)]-A V_n^\ast\bigr\|
\le L\sup_{\|x-\mu\|\le \|P_nh-\mu\|+L/\sqrt n}\|Dg(x)-A\|.
$$
对固定 $L$ 右边趋零，再令 $L$ 足够大，得误差在条件概率下趋零。由定理 5.3 和 Slutsky 定理得（5.3）。原始增量的证明相同：连接 $\mu$ 与 $P_nh$，在 $\sqrt n\|P_nh-\mu\|\le L$ 上用相同导数估计，而该事件的补集概率由原均值的二阶矩控制。若 $A\Sigma A^{\mathsf T}=0$，这里仅断言一阶极限退化，不提供下一阶的分布。

以上结论只用有限个有界函数。整条经验过程的自助极限还要求控制所有索引上的误差，不由这条有限维结论自动得到。方法的原始提出见 [Efron，《Bootstrap Methods: Another Look at the Jackknife》](https://statistics.stanford.edu/technical-reports/bootstrap-methods-another-look-jackknife)；一般渐近框架可读 [van der Vaart，《Asymptotic Statistics》第 23 章](https://www.cambridge.org/core/books/abs/asymptotic-statistics/bootstrap/807BF7F9D3B5376660E59C371474D309)。本章给出的是有界、有限维版本的具体证明。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 原样本为 $1,5$，重抽两次。列出重抽样均值的完整条件分布，求中心和方差，再核对式（5.1）。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 原样本为 $0,0,6$，重抽三次。求重抽样均值等于零和等于原均值的概率；另求原样本三个位置都被抽到的概率。解释为什么后两个概率不同。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 给定两个固定阈值 $a<b$，若 $F(a)=1/4,F(b)=3/4$，给出 $\sqrt n(F_n^\ast(a)-F_n(a),F_n^\ast(b)-F_n(b))$ 的条件极限协方差。用它计算 $(a,b]$ 的比例的根号尺度极限方差，并比较给两个阈值分别重抽样的结果。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 设 $X$ 等概率取 $-1,0,1$，以 $V_n=P_n(X^2)-(P_nX)^2$ 估计方差，其中 $P_nX$ 与 $P_n(X^2)$ 分别指对函数 $x\mapsto x$ 与 $x\mapsto x^2$ 取经验平均；用同一公式得 $V_n^\ast$。求 $\sqrt n(V_n^\ast-V_n)$ 的条件极限，并精确计算任意观测样本下 $\mathbb E^\ast V_n^\ast$。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 一份固定读数 $x_1,\ldots,x_n$ 有均值 $\bar x$、经验方差 $s_n^2=n^{-1}\sum_j(x_j-\bar x)^2$，其中 $n\ge2$。不放回均匀抽取 $m$ 条（$1\le m\le n$），求所抽均值的方差，并和有放回抽取 $m$ 条比较。尤其说明为什么把全部原记录随机重排不能给出通常的均值自助法。

</div>
