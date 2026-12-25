# 第三十四章　短博弈的停值、热图与降温

[第十一章](11_alternating_switch_sums_and_cooling.md)给有限开关和定义了逐项降温。现在设 $S=\{\mathbf5\mid\mathbf1\}$，再把它装进局面 $G=\{\mathbf2,S\mid\mathbf{-3}\}$。左方可以一步把局面变成数 $\mathbf2$，也可以走进 $S$，让右方接手。在没有走步代价时，右方能把 $S$ 降到 $\mathbf1$，因此 $\mathbf2$ 给左方较高的停值。一旦每走一步都要付费，右方在 $S$ 中的应对会使数值回升。增大代价，两条左方走法的高下会改变，到最后连 $S$ 本身也会冻结。只看 $G$ 原来停在 $2$ 和 $-3$ 这两个数上，无法读出这些转折。

这里沿用[第四章](04_partizan_games_and_order.md)的短非公平正常博弈：左右选项集有限，沿选项下降的路径长度有上界，轮到无步的一方输。记 $G^L,G^R$ 为任取的左右选项，用 $\equiv$ 表示合局等值，用 $\mathbb D=\{m/2^k:m\in\mathbb Z,\ k\in\mathbb Z_{\ge0}\}$ 表示二进有理数。[第五章](05_dyadic_numbers_and_simplicity.md)把 $x\in\mathbb D$ 的标准局面记为 $\mathbf x$。这里说 $G$ 是数，指存在 $x\in\mathbb D$ 使 $G\equiv\mathbf x$。

## 34.1 先找与数不可比的范围

**定义 34.1（左、右停值）。** 对任意短博弈 $G$，令
$$
\ell(G)=\inf\{x\in\mathbb D:G<\mathbf x\},\qquad
r(G)=\sup\{x\in\mathbb D:\mathbf x<G\}.
$$
上下确界取在实数中。为验证两者有限，按局面高度归纳。设正整数 $N$ 已足够大，使 $G$ 的所有选项严格介于 $\mathbf{-N}$ 和 $\mathbf N$ 之间。由于 $\mathbf N$ 没有右选项，且没有 $G^L\ge\mathbf N$，命题 4.8 给出 $G\le\mathbf N$。由于 $\mathbf{-N}$ 没有左选项，且没有 $G^R\le\mathbf{-N}$，同一判据给出 $\mathbf{-N}\le G$。无选项时两个比较照样成立。将 $N$ 再增加一便得到严格界，因此两个定义集合均非空且各有相应的界。

由数的全序和博弈比较的传递性，下侧集合中的每个数都小于上侧集合中的每个数，所以 $r(G)\le\ell(G)$。上侧集合向上封闭，下侧集合向下封闭。于是 $x>\ell(G)$ 时 $G<\mathbf x$，$x<r(G)$ 时 $\mathbf x<G$。若 $r(G)<x<\ell(G)$，则 $G$ 与 $\mathbf x$ 不可比：两个严格比较都被上下确界排除，等值也不可能，因为数 $\mathbf x$ 的上下确界都等于 $x$。这两条界本身与 $\mathbf x$ 的比较要看具体选项。

在直接利用选项计算这两条界之前，先处理一个可能被漏掉的情形。一个局面的选项中即使有非数，它本身仍可能是数。要识别这种局面，应检查每条选项能否推翻同一个候选值。

**引理 34.2（用走法认出数）。** 对任意短博弈 $G$，令 $P_G(x)$ 表示以下条件，变量 $x$ 取遍 $\mathbb D$：

- 没有左选项满足 $G^L\ge\mathbf x$；
- 没有右选项满足 $G^R\le\mathbf x$。

则 $G$ 等值于数当且仅当至少有一个 $x$ 满足 $P_G(x)$。存在这样的 $x$ 时，在所有候选值中取标准局面高度最小的一个 $q$，便有 $G\equiv\mathbf q$。

**证明。** 若 $G\equiv\mathbf q$，命题 4.8 应用于 $G\ge G$，给出 $P_G(q)$。反过来，取满足条件且标准高度最小的 $q$。若 $\mathbf q$ 有左选项 $\boldsymbol{\lambda(q)}$，它的高度更低，所以 $P_G(\lambda(q))$ 失败。任何右选项若 $\le\boldsymbol{\lambda(q)}$ 也会 $\le\mathbf q$，这与 $P_G(q)$ 矛盾。因此失败来自某个 $G^L\ge\boldsymbol{\lambda(q)}$。该选项按命题 4.8 阻止 $G\le\boldsymbol{\lambda(q)}$。若 $\mathbf q$ 有右选项 $\boldsymbol{\rho(q)}$，它也因高度更低而不能满足条件。任何左选项若 $\ge\boldsymbol{\rho(q)}$ 也会 $\ge\mathbf q$，因此存在 $G^R\le\boldsymbol{\rho(q)}$，阻止 $G\ge\boldsymbol{\rho(q)}$。

现在命题 4.8 给出两次比较。$G\ge\mathbf q$ 需要没有 $G^R\le\mathbf q$，且在 $\mathbf q$ 有左选项时满足 $G\not\le\boldsymbol{\lambda(q)}$。$\mathbf q\ge G$ 需要没有 $G^L\ge\mathbf q$，且在 $\mathbf q$ 有右选项时满足 $G\not\ge\boldsymbol{\rho(q)}$。四项都已验证，缺少标准选项的一侧没有额外条件。故 $G\equiv\mathbf q$，数值由命题 5.2 唯一确定。

**定理 34.3（停值递推）。** 若短博弈 $G\equiv\mathbf x$，则 $\ell(G)=r(G)=x$。若 $G$ 不等值于数，则左右选项集均非空，并且
$$
\ell(G)=\max_{G^L}r(G^L),\qquad
r(G)=\min_{G^R}\ell(G^R).
$$
两条停值总是二进有理数。

**证明。** 数的情形由定义 34.1 和二进有理数的稠密性给出。对任意 $G$，先令 $a=\max_{G^L}r(G^L)$、$b=\min_{G^R}\ell(G^R)$。仅在这一步暂用空集约定 $\max\varnothing=-\infty$、$\min\varnothing=+\infty$。若 $a<x<b$，每个 $G^L$ 都满足 $r(G^L)<x$，故不能有 $G^L\ge\mathbf x$。否则所有 $y<x$ 都满足 $\mathbf y<G^L$，会令 $r(G^L)\ge x$。每个 $G^R$ 都满足 $x<\ell(G^R)$，故不能有 $G^R\le\mathbf x$。否则所有 $y>x$ 都满足 $G^R<\mathbf y$，会令 $\ell(G^R)\le x$。所以 $P_G(x)$ 成立，$G$ 是数。

若 $G$ 不是数，便有 $a\ge b$，且任一侧为空都会造成 $a<b$，所以两侧非空。对 $x>a$，没有 $G^L\ge\mathbf x$。由于 $P_G(x)$ 必失败，存在 $G^R\le\mathbf x$，故 $G\not\ge\mathbf x$。若 $\mathbf x$ 有右选项 $\boldsymbol{\rho(x)}$，同样因为 $\rho(x)>a$，$P_G(\rho(x))$ 也只能在右方选项上失败，故 $G\not\ge\boldsymbol{\rho(x)}$。命题 4.8 遂给出 $G\le\mathbf x$，即 $G<\mathbf x$。对 $x<a$，取达到 $a$ 的左选项 $A$。由 $x<r(A)$ 得 $\mathbf x<A$，故命题 4.8 排除 $G\le\mathbf x$。两侧合在一起给出 $\ell(G)=a$。

对 $x<b$，没有 $G^R\le\mathbf x$，而 $P_G(x)$ 必失败，故存在 $G^L\ge\mathbf x$，并有 $G\not\le\mathbf x$。若 $\mathbf x$ 有左选项 $\boldsymbol{\lambda(x)}$，由 $\lambda(x)<b$ 也得 $G\not\le\boldsymbol{\lambda(x)}$，于是命题 4.8 给出 $G\ge\mathbf x$，即 $\mathbf x<G$。对 $x>b$，取达到 $b$ 的右选项 $B$，由 $\ell(B)<x$ 得 $B<\mathbf x$，故不能有 $G\ge\mathbf x$。所以 $r(G)=b$。最后按高度归纳，数值局面的停值是二进有理数，非数的停值是有限集上的最大值和最小值，因而仍为二进有理数。

该证明也给出计算时的认数步骤。先求所有选项的停值，再求上面暂记的 $a,b$。若 $G\equiv\mathbf q$，则 $P_G(q)$ 迫使 $a\le q\le b$：当 $q<a$ 时，有左选项严格大于 $\mathbf q$，当 $q>b$ 时，有右选项严格小于 $\mathbf q$。因此 $a>b$ 时直接判为非数，$a=b$ 时只需检查 $P_G(a)$，$a<b$ 时按引理 34.2 寻找高度最小的候选值。最后一种搜索会结束，因为严格介于两界的二进有理数存在，且给定高度上界的标准数局面只有有限个：其绝对值和分母指数都被第五章的高度公式所限制。

停值也可以从走法理解。设想在首次达到一个等值于数的局面时暂停，把那个数记作左方得分，左方尽量提高得分，右方尽量降低得分。若初始局面已经是数，双方起手得到相同分数。否则，定理 34.3 保证轮到谁都有步可走，而每步都降低局面高度。按高度归纳，左方起手时，选右方接手后得分最高的一项。右方起手时，选左方接手后得分最低的一项。两种起手的得分恰是停值递推给出的 $\ell(G),r(G)$。

例如 $*=\{\mathbf0\mid\mathbf0\}$ 在两边都停于 $0$，与 $\mathbf0$ 不可比。$U=\{\mathbf0\mid *\}$ 也在两边都停于 $0$，却有 $U>\mathbf0$，因为右选项 $*$ 不满足 $*\le\mathbf0$，而左选项 $\mathbf0$ 阻止 $U\le\mathbf0$。停值夹出的开区间能读出中间的不可比性。要在端点判断胜负，仍须回到递归比较。

下文的走步代价是加减一个数。由命题 5.2、定理 5.6 和偏序的平移不变性，$G+\mathbf c<\mathbf x$ 当且仅当 $G<\mathbf{x-c}$，且 $\mathbf x<G+\mathbf c$ 当且仅当 $\mathbf{x-c}<G$。取上下确界便得到
$$
\ell(G+\mathbf c)=\ell(G)+c,\qquad r(G+\mathbf c)=r(G)+c
\qquad(c\in\mathbb D).
$$

## 34.2 每走一步付费，何时该停止

取 $\tau\in\mathbb D_{\ge0}$ 为每步的数值代价。左方走后减去 $\boldsymbol\tau$，右方走后加上 $\boldsymbol\tau$，所以代价始终由走步者承担。后续局面也要先按同样的 $\tau$ 降温。若局面已经冻结成数，便直接保留这个数；在两条停值第一次相等的那一刻，仍保留带代价的走法。临界时刻能否走进真正的数，可以由上一节的认数步骤判断。

为找出临界代价，把 $\tau$ 放宽到实数 $[0,\infty)$ 来作图。写 $\ell_G,r_G:[0,\infty)\to\mathbb R$ 表示热图的两条壁，用 $G_\tau$ 表示仅在二进有理 $\tau\ge0$ 上定义的降温局面。以下递推同时构造两条壁与 $G_\tau$，依次处理高度较小的局面：

1. 若 $G\equiv\mathbf x$，令两条壁恒等于 $x$、$G_\tau=\mathbf x$，并记 $\theta(G)=0$、$m(G)=x$。这里 $\theta$ 只记录非负代价上的首次重合，所以数在零代价处已经冻结。
2. 若 $G$ 非数，先从选项的壁计算两条候选线
   $$
   u_G(\tau)=\max_{G^L}r_{G^L}(\tau)-\tau,\qquad
   v_G(\tau)=\min_{G^R}\ell_{G^R}(\tau)+\tau .
   $$
   令 $\theta(G)$ 为 $u_G=v_G$ 的最小非负解，$m(G)$ 为该处共同值。两条壁在 $\tau\le\theta(G)$ 时等于候选线，此后恒等于 $m(G)$。对二进有理代价，设
   $$
   G_\tau=
   \begin{cases}
   \{(G^L)_\tau-\boldsymbol\tau\mid (G^R)_\tau+\boldsymbol\tau\},
       &0\le\tau\le\theta(G),\\
   \mathbf{m(G)}, &\tau>\theta(G).
   \end{cases}
   $$

称 $\theta(G)$ 为本章的非负温度，$m(G)$ 为冻结值。热图可将代价画在纵轴、停值画在横轴，使重合后的两条壁成为一根竖线。候选线即使在一整段上相等，也从首次相等处冻结。

**定理 34.4（热图构造）。** 对任意短博弈 $G$，上述递推存在且终止。$\theta(G)\in\mathbb D_{\ge0}$，$m(G)\in\mathbb D$。两条壁连续且只有有限段，$\ell_G$ 的斜率是 $-1$ 或 $0$，$r_G$ 的斜率是 $0$ 或 $1$，所有有限折点的坐标都是二进有理数。对每个二进有理 $\tau\ge0$，有
$$
\ell(G_\tau)=\ell_G(\tau),\qquad r(G_\tau)=r_G(\tau),\qquad G_0\equiv G.
$$

**证明。** 按局面高度归纳。若 $G$ 等值于数，取常值便得到全部结论，包括无选项的零局面。设 $G$ 非数。由定理 34.3 两边有选项，且归纳假设已经构造了它们的两条壁。每条 $r_{G^L}(\tau)-\tau$ 的斜率是 $-1$ 或 $0$，每条 $\ell_{G^R}(\tau)+\tau$ 的斜率是 $0$ 或 $1$。取最大值或最小值时，先以选项壁的全部折点划分区间，再加入同一侧候选直线的相交点。在每个细分区间，最大或最小值由其中一条直线给出。各直线的截距都是二进有理数，因为其端点坐标是二进有理数且斜率为整数。非平行直线的斜率差在同一侧只能是 $1$ 或 $-1$，所以新增分点仍是二进有理数。两条候选线连续，且分别不增和不减，斜率取值如上。

在 $\tau=0$，由归纳假设和定理 34.3，$u_G(0)=\ell(G)\ge r(G)=v_G(0)$。当 $\tau$ 大于所有选项的温度时，各选项的两壁都已固定，故 $u_G(\tau)=\max_{G^L}m(G^L)-\tau$、$v_G(\tau)=\min_{G^R}m(G^R)+\tau$。这时两线的差最终严格为负。由连续性，首次相等必在有限非负代价处发生。若首次相等在已有分点处，代价已是二进有理数；若在某个线段内部，两边斜率不同，解交点时只需将二进有理的截距差除以 $1$ 或 $2$。同斜率且重合的一段则以左端为首次相等处。故 $\theta(G)$ 与 $m(G)$ 都是二进有理数。把相等后的两壁接成常值，保留了连续性和斜率性质。

再核对降温局面。对 $\tau\le\theta(G)$，利用选项的归纳假设及停值的平移公式，有
$$
\max_{G^L}r\big((G^L)_\tau-\boldsymbol\tau\big)=u_G(\tau),\qquad
\min_{G^R}\ell\big((G^R)_\tau+\boldsymbol\tau\big)=v_G(\tau).
$$
若 $u_G(\tau)>v_G(\tau)$，第 34.1 节的认数步骤判定 $G_\tau$ 非数，定理 34.3 给出所需的两条停值。若两者相等，$G_\tau$ 非数时仍使用定理 34.3，$G_\tau$ 为数时则由认数步骤知数值只能是这一个共同值。$\tau>\theta(G)$ 时，定义已把 $G_\tau$ 取作对应的数。最后，$\tau=0$ 的带价选项等值于原选项，故由引理 6.1 的同侧等值替换得到 $G_0\equiv G$。

## 34.3 一条壁怎样先斜、再直、再斜

回到章首的 $S=\{\mathbf5\mid\mathbf1\}$。它的候选线是 $5-\tau$ 与 $1+\tau$，所以 $\theta(S)=2$、$m(S)=3$，且 $r_S(\tau)=\min(1+\tau,3)$。代入 $G=\{\mathbf2,S\mid\mathbf{-3}\}$ 的递推，得到
$$
u_G(\tau)=
\begin{cases}
2-\tau,&0\le\tau\le1,\\
1,&1\le\tau\le2,\\
3-\tau,&\tau\ge2,
\end{cases}
\qquad v_G(\tau)=-3+\tau.
$$
当 $\tau<1$，左方走到 $\mathbf2$ 给出较高的候选停值。超过 $1$ 时，走到 $S$ 的候选停值更高，因为右方在 $S$ 中的应对同样要付代价；当 $\tau>2$，$S$ 冻结，左方这一步就像走到固定的数 $\mathbf3$ 再付费。两线第一次相等在 $\tau=3$，值为 $0$。真正的热图在这里改成共同的常值。由折点能读出每一次改变的原因：

| 代价 $\tau$ | 左壁 $\ell_G(\tau)$ | 右壁 $r_G(\tau)$ | 所发生的变化 |
| ---: | ---: | ---: | --- |
| $0$ | $2$ | $-3$ | 原局面 |
| $1$ | $1$ | $-2$ | 两个左选项给出相同停值 |
| $2$ | $1$ | $-1$ | 子局面 $S$ 到达冻结临界点 |
| $3$ | $0$ | $0$ | 局面 $G$ 到达冻结临界点 |

在 $\tau=3$，左选项等值于 $\mathbf{-1},\mathbf0$，右选项等值于 $\mathbf0$。左方的 $\mathbf{-1}$ 被 $\mathbf0$ 支配，故由[第六章的支配化简](06_dominated_and_reversible_options.md)得 $G_3\equiv*$。对 $\tau>3$ 则有 $G_\tau\equiv\mathbf0$。原来两条停值的中点是 $-1/2$，实际冻结值却是 $0$。单个开关冻结在初始停值的中点，因为它的候选线一直以相反的单位斜率靠近。这里子局面的冻结和多个选项之间的比较改变了斜率，也改变了冻结值。

## 34.4 冻结值为什么也是合局均值

热图计算把一个局面的变化分成若干段。要把冻结值用到析取和，还需要一个关于降温局面等值的定理。

**外部输入定理 34.5（降温的加法性）。** 设 $G,H$ 是短非公平正常博弈，$\tau\in\mathbb D_{\ge0}$。使用第 34.2 节的降温，在首次两停值重合处保留带价选项，并在更大的代价上冻结。则
$$
(G+H)_\tau\equiv G_\tau+H_\tau .
$$
此处采用非负二进有理代价的版本，见 [Antonie Blom，*Combinatorial Game Theory: An Introduction Guided by the Game of Go*（2021），§5.2 定义 5.7、定理 5.12(i)](https://www.math.ru.nl/~bosma/Students/AntonieBlomBSc.pdf#page=34)。加法性的证明见 [J. H. Conway，*On Numbers and Games*，第 2 版，第 9 章定理 64（第 107 页）](https://www.routledge.com/On-Numbers-and-Games/Conway/p/book/9781568811277)。

按局面高度归纳，在零代价处，Blom 定义中的选项逐个与原选项等值，由引理 6.1 得零代价局面仍与原局面等值，因此数值局面的两停值已在零处相等，任一正代价都冻结为原数值。对非数，归纳假设也使两套递推的带价选项等值。定理 34.4 给出两停值首次相等的同一代价及共同值，两套定义都在该点保留带价选项，并在代价严格超过该点时冻结为同一个数。

**推论 34.6（界宽和均值）。** 对任意短博弈 $G,H$，降温尊重博弈等值，且有
$$
\theta(G+H)\le\max\{\theta(G),\theta(H)\},\qquad
m(G+H)=m(G)+m(H).
$$
设 $nG$ 是 $n\ge1$ 个 $G$ 的析取和。对每个 $n$，有
$$
nm(G)-\theta(G)\ \le\ r(nG)\ \le\ nm(G)\ \le\
\ell(nG)\ \le\ nm(G)+\theta(G).
$$
因此 $\ell(nG)/n$ 与 $r(nG)/n$ 都趋于 $m(G)$。

**证明。** 若 $G\equiv H$，则 $G-H$ 与 $H-H$ 都等值于 $\mathbf0$。数在降温中不变，由外部输入 34.5 得 $G_\tau+(-H)_\tau\equiv H_\tau+(-H)_\tau$，消去公共项便得 $G_\tau\equiv H_\tau$。停值只依赖等值类，而两条壁连续，因此它们在所有实代价上也相同。

对任意二进有理 $\tau>\max\{\theta(G),\theta(H)\}$，$G_\tau+H_\tau$ 等值于数 $\mathbf{m(G)+m(H)}$。因此 $(G+H)_\tau$ 在该处停值相等。由定理 34.4，温度是两壁首次相等的代价，故 $\theta(G+H)\le\tau$。将 $\tau$ 从上方逼近给定最大值，得到温度上界。再取一个严格大于三者温度的 $\tau$，比较降温得到的数，得冻结值的加法公式。

对单一局面 $K$，左壁从 $\ell(K)$ 降到 $m(K)$，右壁从 $r(K)$ 升到 $m(K)$，两边斜率的绝对值都至多为 $1$。于是 $0\le\ell(K)-m(K)\le\theta(K)$，且 $0\le m(K)-r(K)\le\theta(K)$。令 $K=nG$，反复应用刚证明的两条合局公式，得 $m(nG)=nm(G)$、$\theta(nG)\le\theta(G)$，代入即为所求不等式。除以 $n$ 后，误差至多为 $\theta(G)/n$。

温度给出了这个均值估计的误差界。完整热图也会丢失走法信息，例如 $\mathbf0$ 与 $*$ 的两条壁都恒为零，而在零代价下这两局的先手胜负相反。

## 习题

[本章习题解答](SOLUTIONS.md#第三十四章)

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 设 $X=\{*\mid\mathbf1\}$，$Y=\{*\mid\mathbf{-1}\}$。先求两局由选项给出的候选停值 $a,b$，再用递归比较求 $X$ 是否等值于一个数，并判断 $Y$ 与 $\mathbf0,\mathbf{-1}$ 的比较结果。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 先从停值的上下确界定义证明 $\ell(-G)=-r(G)$、$r(-G)=-\ell(G)$。再按局面高度归纳，直接从热图公式证明 $\ell_{-G}=-r_G$、$r_{-G}=-\ell_G$，并求 $\theta(-G),m(-G)$。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 设 $H=\{\mathbf4\mid\mathbf0\}$、$J=\{H\mid\mathbf{-1}\}$。求 $J$ 的两条壁、温度与冻结值，并判断临界局面 $J_{\theta(J)}$ 与冻结后的数谁大。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 设 $A=\{\mathbf2\mid\mathbf{-2}\}$、$B=\{\mathbf1\mid\mathbf{-1}\}$。求 $A+A$ 与 $A+B$ 的温度和冻结值。计算 $A+B$ 时，用 $1<\tau<2$ 范围内的降温局面证明温度的下界。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 设 $S=\{\mathbf5\mid\mathbf0\}$、$K=\{\mathbf1,S\mid -S,\mathbf{-1}\}$。求两条候选线在 $\tau\ge0$ 上全部重合点的代价集合。据此求实际温度和冻结值，再用递归比较判断 $K_{\theta(K)}$ 与冻结后的数能否比较。

</div>
