# 第七章　切开大盒子，压力会改变多少？

把一张方格板划成小方块，再擦掉划线上的键。小方块之间失去相互作用，配分函数就能按块相乘。但图上还有原来没有擦掉的键：大部分格子即使拆板，附近的权重也原样保留。这提示我们不要追踪每个构型的概率，而应先问：擦掉的键能把对数配分函数改变多少？如果这笔误差比格子总数长得慢，就能用有限的小方块约束任意大的盒子。

## 7.1 一条界面能造成多大的误差

**定义 7.1（近邻盒与压力）。** 固定整数 $d\ge1$、方向耦合 $K_1,\ldots,K_d\in\mathbb R$、无量纲外场 $h\in\mathbb R$。第 $j$ 个标准坐标向量记为 $e_j$。对有限非空集合 $\Lambda\subset\mathbb Z^d$，构型是 $\sigma\in\{-1,+1\}^{\Lambda}$，自由边界的对数权重为
$$
F_{\Lambda,h}(\sigma)=\sum_{j=1}^{d}K_j
\sum_{\substack{x\in\Lambda\\ x+e_j\in\Lambda}}\sigma_x\sigma_{x+e_j}
+h\sum_{x\in\Lambda}\sigma_x.
$$
每条无向近邻键只按正方向计一次。“自由”指未加跨到 $\Lambda$ 外部的键。配分函数和每格压力为
$$
Z_{\Lambda}(h)=\sum_\sigma e^{F_{\Lambda,h}(\sigma)},\qquad
p_\Lambda(h)=\frac{\log Z_\Lambda(h)}{|\Lambda|}.
$$
以 $P_{\Lambda,h}$ 表示用 $Z_\Lambda(h)$ 归一化后的概率。若原能量的耦合和外场分别为 $J_j,b$，则在逆温 $\beta>0$ 时 $K_j=\beta J_j$、$h=\beta b$，每格自由能为 $-p_\Lambda/\beta$；本章的 $p_\Lambda$ 始终是无量纲的。记 $S=\sum_{j=1}^d|K_j|$，$B=\log2+S+|h|$。

**命题 7.2（删键比较）。** 若同一非空有限构型集上的两套对数权重之差的绝对值处处不超过 $C\ge0$，相应的 $\log Z$ 之差的绝对值也不超过 $C$。因而将 $\Lambda$ 分成非空的互不相交块 $\Lambda_1,\ldots,\Lambda_k$ 后，
$$
\left|\log Z_\Lambda(h)-\sum_{i=1}^{k}\log Z_{\Lambda_i}(h)\right|
\le\sum_{j=1}^d |K_j|\,N_j,
$$
其中 $N_j$ 是 $\Lambda$ 内横跨不同块、方向为 $e_j$ 的键数。另外 $|p_\Lambda(h)|\le B$。

**证明。** 逐构型看，新的指数权重介于旧权重的 $e^{-C}$ 倍与 $e^C$ 倍之间；求和再取对数即得比较。切去横跨不同块的键之后，构型可按各块独立枚举，保留下来的各块权重相乘，因此配分函数变为 $\prod_i Z_{\Lambda_i}(h)$。被切掉的每一条 $j$ 向键在对数权重中贡献绝对值 $|K_j|$，故比较界给出所需不等式。每个方向至多有 $|\Lambda|$ 条原有键，故 $|F_{\Lambda,h}|\le(S+|h|)|\Lambda|$。全体 $2^{|\Lambda|}$ 个构型求和后，
$$
\log2-S-|h|\le p_\Lambda(h)\le\log2+S+|h|.
$$
取绝对值便可用 $B$ 作界。

## 7.2 拼块构造热力学极限

用 $\Lambda_n=\{1,\ldots,n\}^{d}$ 表示边长为 $n$ 的方箱，简写 $p_n=p_{\Lambda_n}$。

**定理 7.3（方箱压力极限与误差）。** 对定义 7.1 的任意有限实耦合与外场，极限 $p(h)=\lim_{n\to\infty}p_n(h)$ 存在，并且对所有整数 $m\ge1$，
$$
|p(h)-p_m(h)|\le\frac{S}{m}.
$$
结论对耦合符号没有限制。

**证明。** 固定 $m$，写 $n=qm+r$，其中 $q=\lfloor n/m\rfloor$、$0\le r<m$，只需考虑 $n\ge m$。先把内方箱 $\Lambda_{qm}$ 切成 $q^d$ 个互相平移的 $m$ 方箱，把剩余格集 $A=\Lambda_n\setminus\Lambda_{qm}$ 当作若干单格。内方箱中每个方向有 $q-1$ 个切面，每面跨过 $(qm)^{d-1}$ 条该方向的键，所以这些删键的误差总和至多为
$$
S(q-1)(qm)^{d-1}\le S n^d/m.
$$
其余被删的键至少接触 $A$ 中一格；一个格点至多接触每个方向的两条键，所以它们的加权误差至多为 $2S|A|$。由平移不变性，所有 $m$ 方箱的压力都等于 $p_m(h)$，单格压力为 $p_1(h)$。命题 7.2 给出
$$
\left|p_n(h)-\frac{(qm)^d}{n^d}p_m(h)-\frac{|A|}{n^d}p_1(h)\right|
\le\frac{S}{m}+2S\frac{|A|}{n^d}.
$$
再利用 $\left|p_1(h)-p_m(h)\right|\le2B$，可将左侧的块平均换成 $p_m(h)$，右侧多出至多 $2B|A|/n^d$。固定 $m$ 时，$|A|/n^d=1-(qm/n)^d\to0$，所以 $p_n(h)$ 的上、下极限都落在以 $p_m(h)$ 为中心、半宽 $S/m$ 的区间里。上、下极限有限且相差至多 $2S/m$；这对任意 $m$ 成立，令 $m\to\infty$ 即得二者相等。已经得到的区间约束就是有限箱的误差界。

这个证明只需要切掉的加权键数，不需要先证明自旋相关随距离衰减。因此即使存在独立于盒子大小的长程相关，压力仍有可能满足同一个误差界。

**例题 7.4（有一条方向完全没连起来）。** 取 $d=2$、$K_1=K$、$K_2=0$、$h=0$。方箱分成 $n$ 条独立的长为 $n$ 的开链。[第六章](06_ising_chain_domain_walls.md)命题 6.2 给出
$$
p_n(0)=\frac{n\log[2(2\cosh K)^{n-1}]}{n^2}
=\log(2\cosh K)-\frac{\log\cosh K}{n}.
$$
所以 $p(0)=\log(2\cosh K)$。真正的每格误差为 $(\log\cosh K)/n$；由 $1\le\cosh K\le e^{|K|}$，它符合定理 7.3 的 $|K|/n$ 上界。若 $K\ne0$，误差恰按 $1/n$ 衰减，说明即使方箱内部可以完全算清，边缘仍能留下同阶修正。

## 7.3 改边界不改压力，是否也不改平均朝向？

考虑另两种方箱权重。一种固定一套外部自旋 $\tau_y\in\{-1,+1\}$（$y\notin\Lambda_n$），把一端在箱内、一端在箱外的邻键加进 $F_{\Lambda_n,h}$，外面的自旋不参与求和；记相应压力为 $p_n^\tau$。另一种对 $n\ge3$ 把每个方向的两侧相接，额外计入从第 $n$ 层回到第 $1$ 层的 $n^{d-1}$ 条环绕键，记为 $p_n^{\mathrm{per}}$。各方向的固定外部边界键有 $2n^{d-1}$ 条。

**推论 7.5（固定与周期边界）。** 在上述边界形式下，
$$
|p_n^\tau(h)-p_n(h)|\le 2S/n,\qquad
|p_n^{\mathrm{per}}(h)-p_n(h)|\le S/n.
$$
因此两种压力都趋于 $p(h)$；固定外部朝向甚至可以随 $n$ 变化。

**证明。** 对每个内部构型，新旧对数权重只相差新增的那些键。把该差的绝对值用新增键的总绝对耦合估计，依次得到 $2S n^{d-1}$、$S n^{d-1}$。命题 7.2 用于同一个内部构型集，再除以 $n^d$，即得有限误差；定理 7.3 给出极限。界与 $\tau$ 无关。

压力是对整盒求和并除以格数的量。这个结论尚不能比较一格或一小块的分布。要找出哪些大量平均不取决于边界，可以考察压力随外场的斜率。

**定理 7.6（可微处的磁化与集中）。** 固定方向耦合后，$h\mapsto p(h)$ 是凸且 $1$-Lipschitz 的。若它在 $h_0$ 可微，令 $m=p'(h_0)$。对在 $h_0$ 下的自由方箱、任意固定外部朝向的方箱及周期方箱，定义每格磁化
$$
M_n(\sigma)=\frac{1}{n^d}\sum_{x\in\Lambda_n}\sigma_x.
$$
对每个 $\varepsilon>0$，存在 $\gamma>0$ 和整数 $n_0$，使任一上述概率都满足
$$
P_{n,h_0}(|M_n-m|\ge\varepsilon)\le 2e^{-\gamma n^d}\qquad(n\ge n_0).
$$
特别地，均值趋于 $m$。固定外部朝向时，指数界对所选朝向一致；在同一个方箱里改变 $h$ 时，应保持这一套朝向不变。

**证明。** 任取一种边界形式，记其压力为 $\tilde p_n$。对有限求和直接求导，
$$
\tilde p_n'(h)=\mathbb E_{n,h}M_n,\qquad
\tilde p_n''(h)=n^d\operatorname{Var}_{n,h}(M_n)\ge0.
$$
第一式由对数求导得到，第二式继续对归一化后的均值求导。由于 $|M_n|\le1$，每个 $\tilde p_n$ 都凸且 $1$-Lipschitz。点态极限保持凸性不等式和 Lipschitz 界，故 $p$ 也有这两种性质，导数存在时 $|m|\le1$。

对每个实数 $t$，有限求和还给出
$$
\mathbb E_{n,h_0}e^{t n^d M_n}
=\exp\big(n^d[\tilde p_n(h_0+t)-\tilde p_n(h_0)]\big).
$$
令 $p_\pm=p(h_0\pm t)$、$p_0=p(h_0)$。由可微性可选 $t>0$ 使
$$
p_+-p_0\le t(m+\varepsilon/2),\qquad
p_--p_0\le -t(m-\varepsilon/2).
$$
定理 7.3 和推论 7.5 使任何一种有限箱压力在任一外场的误差都至多 $3S/n$。选 $n_0\ge3$，使 $6S/n\le t\varepsilon/4$。对上尾，在 $M_n\ge m+\varepsilon$ 时指数变量 $e^{t n^d M_n}$ 至少为 $e^{t n^d(m+\varepsilon)}$。取期望，用上述压力比较，上尾概率至多是 $e^{-n^d t\varepsilon/4}$。对下尾 $M_n\le m-\varepsilon$，改用 $e^{-t n^d M_n}$，得到相同上界。两者相加即可取 $\gamma=t\varepsilon/4$。最后
$$
\big|\mathbb E_{n,h_0}M_n-m\big|
\le \mathbb E_{n,h_0}|M_n-m|
\le\varepsilon+2P_{n,h_0}(|M_n-m|\ge\varepsilon);
$$
令 $n\to\infty$，再令 $\varepsilon\downarrow0$。

压力的极限存在与可微是两件事。看一个只有全上、全下两种允许构型的有限模型：体积为 $V$ 时 $Z_V(h)=2\cosh(Vh)$，故
$$
|h|\le V^{-1}\log Z_V(h)\le |h|+\frac{\log 2}{V}.
$$
极限是 $|h|$。在 $h=0$，任何有限 $V$ 的平均磁化均值都是零，但实际磁化仍等概率为 $+1$ 或 $-1$，不向零集中。这不是定义 7.1 的有限耦合模型，而是说明仅有凸压力收敛不能越过尖点得到集中结论的反例。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1（没有剩余条带时的误差）。** 若 $n=qm$，其中 $q,m\ge1$ 为整数，精确数出把 $\Lambda_n$ 切成 $m$ 方箱时每个方向的删键数。推出
$$
|p_{qm}(h)-p_m(h)|\le \frac{S}{m}(1-1/q).
$$
判断该公式是否需要各 $K_j$ 同号，并解释为什么不把每一条切面上的键数乘以 $2$。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2（越来越长的长方盒）。** 令 $\Lambda=\prod_{j=1}^{d}\{1,\ldots,n_j\}$。证明只要 $\min_j n_j\to\infty$，自由及任意固定外部朝向的每格压力都趋于定理 7.3 的 $p(h)$，即使最大和最小边长的比值没有上界。说明证明在哪一步需要最小边长也变大。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3（闭合链的边界账单）。** 对 $d=1$、$h=0$ 的长度 $n\ge3$ 的开链，设 $K_1=K$、$c=\tanh K$。通过在开链权重中加上最后的环绕键，证明
$$
Z_n^{\mathrm{per}}(0)/Z_n(0)=\cosh K\,(1+c^n).
$$
由此求 $n(p_n^{\mathrm{per}}(0)-p_n(0))$ 的极限。另从逐构型比较说明对每个 $n\ge3$，上述压力差的绝对值不超过 $|K|/n$。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4（相同尖点，不同有限体积选择）。** 在只有全上、全下两种构型的反例中，令 $\delta_V\in\mathbb R$ 满足 $\delta_V/V\to0$，两种权重改为 $e^{Vh+\delta_V}$ 与 $e^{-Vh-\delta_V}$。证明极限压力仍是 $|h|$，计算有限模型在 $h=0$ 的磁化均值，并找出：
（a）极限磁化均值为给定 $u\in(-1,1)$ 的一套 $\delta_V$；
（b）均值趋于 $1$ 的一套；
（c）均值没有极限的一套。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5（无键时可把指数常数算出来）。** 在任一边界形式下取 $K_j=0$（$1\le j\le d$）。求 $p(h)$、$\mathbb E_{n,h}M_n$ 和 $\operatorname{Var}_{n,h}(M_n)$。用 $p''(h)\le1$ 和有限箱矩生成函数，证明对所有 $n$ 与 $\varepsilon>0$，
$$
P_{n,h}(|M_n-\tanh h|\ge\varepsilon)\le 2e^{-n^d\varepsilon^2/2}
$$
（周期箱仍取 $n\ge3$）。

</div>
