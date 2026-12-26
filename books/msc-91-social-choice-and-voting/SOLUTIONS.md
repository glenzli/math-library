# 习题解答

## 第一章　位置计分

<div data-mb-solution="solution-scoring-borda-loses-condorcet" data-mb-for="scoring-borda-loses-condorcet">

**练习 1.1 解答。** 三张 $abc$ 都支持 $a$ 胜过 $b$、$c$，两张 $bca$ 在这两场都支持 $a$ 的对手。因此 $a$ 两场均以 $3:2$ 胜出。每张 $abc$ 对 $(a,b,c)$ 的贡献为 $(2,1,0)$，每张 $bca$ 的贡献为 $(0,2,1)$，所以总分为

$$
3(2,1,0)+2(0,2,1)=(6,7,2).
$$

$b$ 得到唯一的最高分 $7$。逐对胜出与总分最高由不同的候选项取得。

</div>

<div data-mb-solution="solution-scoring-affine-weights" data-mb-for="scoring-affine-weights">

**练习 1.2 解答。** 每张票给 $x$ 的新得分是原得分乘 $\lambda$ 再加 $t$。求和得到 $s_{w',P}(x)=\lambda s_{w,P}(x)+nt$，所以任意一对的分差乘以正数 $\lambda$。原来的严格大小关系和同分关系全部保留，同分仍用同一个 $\tau$，因此排序相同。

若只有 $a,b$ 两项、一张选票 $ab$，用 $w=(1,0)$ 时 $a$ 先于 $b$。取 $\tau$ 将 $b$ 排在 $a$ 前。$\lambda=0$ 时两项的新总分都为 $t$，社会排序改为 $b$ 在前。

</div>

<div data-mb-solution="solution-scoring-raising-one-candidate" data-mb-for="scoring-raising-one-candidate">

**练习 1.3 解答。** 若原名次为 $r_i(x)$，改后是 $r_i(x)-k$，所以这一张票给 $x$ 增加 $k$ 分。被越过的恰好 $k$ 项各后移一位，各少 $1$ 分。其余项没有更换位置，分数不变。未改的选票贡献保持原样，故这些就是总分改变量。

对任何原先排在 $x$ 后面的 $y$，原分差 $B_P(x)-B_P(y)$ 至少为 $0$，同分时原排名由 $\tau$ 决定。改票使此差增加 $k$ 或 $k+1$，两种情形都严格为正，因此 $y$ 仍排在 $x$ 后面。原来在 $x$ 后的候选项数只可能增加，故 $x$ 的社会名次不会下降。

</div>

<div data-mb-solution="solution-scoring-plurality-iia" data-mb-for="scoring-plurality-iia">

**练习 1.4 解答。** 以 $(a,b,c)$ 为顺序，$P$ 的首位票分是 $(3,2,0)$，$Q$ 的首位票分是 $(0,2,3)$。前三人两次都把 $a$ 排在 $b$ 前，后两人两次都把 $b$ 排在 $a$ 前。社会结果中 $a$ 从得分严格高于 $b$ 变为严格低于 $b$。因此这个变化违反 IIA，与同分次序无关。

</div>

<div data-mb-solution="solution-scoring-equal-borda-different-margins" data-mb-for="scoring-equal-borda-different-margins">

**练习 1.5 解答。** $P$ 中每项恰获两次第一、两次第二、两次第三，故每项得 $2\cdot 2+2\cdot 1+2\cdot 0=6$ 分。$Q$ 的每对正反选票 $abc,cba$ 给每项共 $2$ 分，有三对，故每项也得 $6$ 分。

在 $P$ 中，$abc,cab$ 支持 $a$ 胜过 $b$，$abc,bca$ 支持 $b$ 胜过 $c$，$bca,cab$ 支持 $c$ 胜过 $a$。每一种支持方向都有四张票，比反向多两张，因此三项票差为 $(2,2,2)$。在 $Q$ 中每一对候选项的两个方向都是三票，票差为 $(0,0,0)$。两剖面有同一总分向量，票差矩阵却不同。

</div>

## 第二章　多数锦标赛

<div data-mb-solution="solution-tournaments-three-component-scores" data-mb-for="tournaments-three-component-scores">

**练习 2.1 解答。** 前三候选项沿有向环互相可达，构成一个分量。$d$ 的唯一出边去往 $e$，而 $e$ 没有出边，所以它们各成一个分量。分量顺序是 $\{a,b,c\}$ 在 $\{d\}$ 前，$\{d\}$ 在 $\{e\}$ 前。由定理 2.1，首分量 $\{a,b,c\}$ 即 Smith 集。

前三项各赢一场环内比较，再分别击败 $d$ 与 $e$，故各得三胜。$d$ 只胜 $e$，$e$ 全输。按 $(a,b,c,d,e)$ 排列，胜场数为 $(3,3,3,1,0)$，Copeland 获胜集合为 $\{a,b,c\}$。

</div>

<div data-mb-solution="solution-tournaments-possible-smith-sizes" data-mb-for="tournaments-possible-smith-sizes">

**练习 2.2 解答。** 可取的大小为 $1$ 以及 $3,4,\ldots,m$，当 $m=2$ 时后面一列为空。设一个顶点击败所有其他顶点，其余方向任意，就得到大小为 $1$ 的 Smith 集。若 Smith 集是 $\{x,y\}$ 且 $x\to y$，则 $x$ 同时击败组外各项，故 $\{x\}$ 已是支配集，矛盾。若方向为 $y\to x$，同一论证把支配集缩至 $\{y\}$。

对任意 $3\le k\le m$，在选中的 $k$ 个顶点间设置一个经过全部 $k$ 项的有向环，将环上每项到组外的边都向外，其余未指定比较任取方向。环内每项都沿环到达任一环内项。环外没有进入环内的边，因而不同组的顶点不能互相可达。环内是击败所有其余分量的首分量，定理 2.1 给出大小为 $k$ 的 Smith 集。

</div>

<div data-mb-solution="solution-tournaments-drop-outside-smith" data-mb-for="tournaments-drop-outside-smith">

**练习 2.3 解答。** $S$ 在 $A$ 内仍是支配集，因为它击败 $X\setminus S$ 全部顶点，当然也击败 $A\setminus S$。令 $D$ 为 $A$ 的 Smith 集，最小性给出 $D\subseteq S$。若这是严格包含，$D$ 击败 $S\setminus D$，因为 $D$ 支配 $A$ 内的一切组外顶点。又因为 $D\subseteq S$，$D$ 也击败 $X\setminus S$ 的一切顶点，故它在 $X$ 中已是支配集，矛盾。因此 $D=S$。

由命题 2.2，$X$ 与 $A$ 内的最高胜场者都在 $S$ 内。删去的每项均在 $X\setminus S$ 内，所有 $x\in S$ 对每项都赢一场，故

$$
c_A(x)=c_X(x)-|X\setminus A|\qquad(x\in S).
$$

组内所有胜场数一起减去同一常数，最大项集合保持不变。

</div>

<div data-mb-solution="solution-tournaments-isolate-one-margin" data-mb-for="tournaments-isolate-one-margin">

**练习 2.4 解答。** 取 $acbd$ 和 $dbac$。$a$ 在两张票上都排在 $c$ 前，所以 $M(a,c)$ 增加 $2$。按表头中的有序对记录各票的贡献，得到

| 选票 | $(a,b)$ | $(a,c)$ | $(a,d)$ | $(b,c)$ | $(b,d)$ | $(c,d)$ |
| --- | --- | --- | --- | --- | --- | --- |
| $acbd$ | $1$ | $1$ | $1$ | $-1$ | $1$ | $1$ |
| $dbac$ | $-1$ | $1$ | $-1$ | $1$ | $-1$ | $-1$ |

除 $(a,c)$ 外，每列相加均为零。对六条边各用两张票，共十二张，沿每个指定方向的票差都为 $2$。再加入一张后，总票数为 $13$。每对新增贡献为 $1$ 或 $-1$，所以指定方向上票差为 $3$ 或 $1$。

</div>

<div data-mb-solution="solution-tournaments-ties-break-component-order" data-mb-for="tournaments-ties-break-component-order">

**练习 2.5 解答。** 两张票互为逆序，每对候选项的比较都是 $1:1$，故没有有向边。长度零的游走仍使每个顶点与自己互相可达，三个强连通分量是 $\{a\}$、$\{b\}$、$\{c\}$，它们之间没有边。对任一非空真子集，组外至少还有一项，而组内没有边指向它，因此该集无法支配组外。全体候选项满足组外为空的支配条件，是唯一支配集。此图有空缺的比较方向，分量之间没有定理 2.1 所说的严格次序，也没有一个击败其他分量的首分量。

</div>

## 第三章　议程与路径独立

<div data-mb-solution="solution-agenda-cyclic-brackets" data-mb-for="agenda-cyclic-brackets">

**练习 3.1 解答。** 从 $\{a,b\}$ 开始时先选 $a$，再由 $c\to a$ 得到 $c$。从 $\{b,c\}$ 开始时先选 $b$，再由 $a\to b$ 得到 $a$。从 $\{c,a\}$ 开始时先选 $c$，再由 $b\to c$ 得到 $b$。三个分组的并集都为 $\{a,b,c\}$。路径独立要求同一个 $f(\{a,b,c\})$ 同时等于三种流程的结果。三项各不相同，故没有这样的单值扩展。

</div>

<div data-mb-solution="solution-agenda-many-overlapping-groups" data-mb-for="agenda-many-overlapping-groups">

**练习 3.2 解答。** 由定理 3.1，$f$ 按某个严格次序选每个议程的首项。令 $U=\bigcup_{i=1}^k A_i$ 并设 $u=f(U)$。$u$ 至少属于一个议程 $A_j$，且在该议程中仍排在首位，所以 $u=f(A_j)$。故 $u$ 属于集合 $\{f(A_i):1\le i\le k\}$，其中其他不同的项也都属于 $U$，并排在 $u$ 之后。再选择便得到 $u$。集合只记录候选项是否出现，某项重复成为几个小组的首项不会对上述大小关系增加任何条件。

</div>

<div data-mb-solution="solution-agenda-recover-order-from-choices" data-mb-for="agenda-recover-order-from-choices">

**练习 3.3 解答。** 由定理 3.1，三项 $\{a,b,c\}$ 中选 $b$，所以 $b\succ a$ 且 $b\succ c$。两项观察给 $a\succ d$、$d\succ c$。合起来得到

$$
b\succ a\succ d\succ c.
$$

链上的任意两项都由传递性确定方向，因此这是唯一可能的严格次序。它确实在三项 $\{a,b,c\}$ 中首选 $b$，也分别在 $\{a,d\}$、$\{c,d\}$ 中首选 $a,d$，与观察相容。按同一次序，从 $\{b,c,d\}$ 选 $b$，从 $\{a,c,d\}$ 选 $a$。

</div>

<div data-mb-solution="solution-agenda-smith-contraction-failure" data-mb-for="agenda-smith-contraction-failure">

**练习 3.4 解答。** 全部三项在一个环上，因此 $C(\{a,b,c\})=\{a,b,c\}$。在二元议程 $\{a,b\}$ 上，$a$ 是 Condorcet 胜者，故 $C(\{a,b\})=\{a\}$。$b$ 原先被选且留在小议程里，却未被小议程选出，违反收缩一致性。

将三项分成 $\{a,b\}$ 与 $\{c\}$，两个小组的选择并起来为 $\{a,c\}$。由于 $c\to a$，在这个并集选择只得 $\{c\}$。直接从全体选出三项，路径独立等式的两边不同。

</div>

<div data-mb-solution="solution-agenda-contraction-alone-set-valued" data-mb-for="agenda-contraction-alone-set-valued">

**练习 3.5 解答。** 每个单项议程都选择其中唯一的一项。其余四个取值设为

$$
C(\{a,b\})=\{a,b\},\qquad C(\{a,c\})=\{a\},\qquad
C(\{b,c\})=\{b\},\qquad C(X)=\{a\}.
$$

检验从 $X$ 收缩时，只要小议程含 $a$，它的选择就含 $a$。不含 $a$ 时，$C(X)$ 与小议程的交集为空，所需包含成立。二项议程收缩到一个单项时，如果该项原被选出，它仍会被单项议程选出。因此所有收缩都满足条件。

然而 $C(X)=\{a\}\subseteq\{a,b\}\subseteq X$，$C(\{a,b\})=\{a,b\}$ 并不等于 $C(X)$。直接比路径独立，取两组 $\{a\},\{b,c\}$。小组先分别选 $\{a\},\{b\}$，再选得到 $\{a,b\}$，在两组并集 $X$ 直接选却得到 $\{a\}$。

</div>
