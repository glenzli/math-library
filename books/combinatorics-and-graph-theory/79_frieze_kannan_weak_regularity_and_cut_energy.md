# 第七十九章　Frieze–Kannan 弱正则：每发现一处割误差，就多知道一点

一张图极限核有无穷多个位置，只用几种「块之间的平均值」似乎很难近似它。不过，如果关心的是所有可测矩形的总误差，而非每个位置是否完全相同，就可以按错误的证据逐步切分。只要还能找到一个矩形有明显残差，就用矩形的两个边集合重新划分底空间。细分前后块平均值的平方和会增加一个可量化的数；平方和又始终不超过一。因此即使不知道图里原先有什么结构，也能保证宏观误差在有限轮内消失，而且块数的界与原图大小无关。

## 79.1 把一张核压缩到方块平均值

设 $W:[0,1]^2\to[0,1]$ 是对称可测核。对可测有限分区 $\mathcal P=\{P_1,\ldots,P_k\}$（零测块可丢弃），定义 $W_{\mathcal P}$ 在 $P_i\times P_j$ 上恒等于 $W$ 在该矩形的平均。它仍对称、取值于 $[0,1]$。把这样的分块常数函数全体记作 $\mathcal S_{\mathcal P}$。

**命题。** 对每个 $D\in\mathcal S_{\mathcal P}$，
$\langle W-W_{\mathcal P},D\rangle_{L^2}=0$。若 $\mathcal Q$ 细于 $\mathcal P$，则

$$
 \|W_{\mathcal Q}\|_2^2-\|W_{\mathcal P}\|_2^2
 =\|W_{\mathcal Q}-W_{\mathcal P}\|_2^2 .
$$

**证明。** 在每个旧矩形上，$W-W_{\mathcal P}$ 积分为零；$D$ 在此常值，故相乘后各矩形积分仍为零。因细分使 $\mathcal S_{\mathcal P}\subseteq\mathcal S_{\mathcal Q}$，$W-W_{\mathcal Q}$ 对旧空间也正交，故
$W_{\mathcal Q}-W_{\mathcal P}=(W-W_{\mathcal P})-(W-W_{\mathcal Q})$ 对 $W_{\mathcal P}$ 正交。平方展开即得。这个平方能量至多为 $\|W\|_2^2\le1$，因 $W_{\mathcal P}$ 与剩余误差正交。

## 79.2 一个割见证能提供多少能量

**引理。** 若当前的[割范数](77_graphon_cut_norm_and_homomorphism_counting.md)误差 $\|W-W_{\mathcal P}\|_\square>\varepsilon$，则可找到细分 $\mathcal Q$，其块数至多为原来的四倍，并且平方能量增加严格超过 $\varepsilon^2$。

**证明。** 由上确界定义，存在可测 $S,T$ 使
$\left|\int_{S\times T}(W-W_{\mathcal P})\right|>\varepsilon$。将每个旧块依其在 $S$ 内外、$T$ 内外分成至多四块。$S,T$ 都成为新块的并，矩形指示函数属于 $\mathcal S_{\mathcal Q}$。因此该矩形内 $W$ 的积分等于 $W_{\mathcal Q}$ 的积分。结合 Cauchy–Schwarz，

$$
 \varepsilon
 <|\langle W_{\mathcal Q}-W_{\mathcal P},\mathbf1_{S\times T}\rangle|
 \le \|W_{\mathcal Q}-W_{\mathcal P}\|_2\sqrt{|S||T|}
 \le \|W_{\mathcal Q}-W_{\mathcal P}\|_2.
$$

这里 $|S|$ 为测度。平方并用上一节的能量差式得到结论。两个见证集合可能不同；在一维空间同时按两者切分，让新核自动保持对称。

**定理（Frieze–Kannan 弱正则）。** 对任意 $\varepsilon>0$，存在块数至多 $4^{\lceil\varepsilon^{-2}\rceil}$ 的有限分区，使
$\|W-W_{\mathcal P}\|_\square\le\varepsilon$。

**证明。** 从只有一个块的分区开始；若还不能停，就用引理细分。每轮增加严格超过 $\varepsilon^2$ 的能量，而能量不能超过一，故至多 $\lceil\varepsilon^{-2}\rceil$ 轮；块数每轮至多乘四。停下时即具所需宏观误差。

## 79.3 这份近似保证什么

由同态计数引理，定理同时对每张给定小图 $F$ 保证
$|t(F,W)-t(F,W_{\mathcal P})|\le |E(F)|\varepsilon$。它并不保证每一对块各自都满足传统[图正则分割](35_weighted_graph_regularity_and_energy_increments.md)的条件，也不声称核在点值或 $L^1$ 中接近。弱正则的好处是只要控制矩形的整体误差，分区就有显式指数界，而且直接适合比较同态密度。

若 $W$ 本来是有限图的阶梯核，可以在整个顶点块的层级找割见证。对阶梯差 $U$，固定 $T$ 后，矩形积分是 $|S\cap P_i|$ 的线性函数，最大或最小都可在每一项取零或 $|P_i|$ 时达到；再对 $T$ 同理。故可选择 $S,T$ 为整块的并，从顶点分区出发的所有细分仍是顶点分区。这为密集有限图提供同一个分块算法，而不必把一个顶点切成不同的块。下一章会把这个统一的近似界用来控制任意一列核的极限。

## 习题

<div data-mb-exercise="ch79-ex01">

令 $W$ 为等分完全二部核，$W_{\mathcal P}$ 为单块近似。分别求其平方能量和割误差；按两部细分后能量增加多少？

</div>

<div data-mb-exercise="ch79-ex02">

不使用条件期望的一般理论，从矩形平均值证明 $W_{\mathcal P}$ 是 $\mathcal S_{\mathcal P}$ 中距离 $W$ 最近的唯一 $L^2$ 元素。

</div>

<div data-mb-exercise="ch79-ex03">

证明对分区 $\mathcal P$ 上的阶梯实核，割范数确可在两集合都是整块之并时达到。若块数为 $k$，说明为何只需尝试一侧的 $2^k$ 种选择，再直接决定另一侧。

</div>

<div data-mb-exercise="ch79-ex04">

设初始只有一块、边密度 $e$，且每次都用割误差严格大于 $\varepsilon$ 的见证细分。给出用 $e$ 改进的轮数界。对 $e=1/2,\varepsilon=1/5$，这个能量界至多允许多少轮？

</div>

<div data-mb-exercise="ch79-ex05">

给定可积实核 $U$，令 $U_{\mathcal P}$ 按块取平均，证明 $\|U_{\mathcal P}\|_\square\le\|U\|_\square$。据此证明若 $\mathcal Q$ 细于 $\mathcal P$，则
$\|W-W_{\mathcal Q}\|_\square\le2\|W-W_{\mathcal P}\|_\square$。

</div>
