# 第三十二章　固定数目的玻色粒子处在几个简并基态时，大量粒子怎样分配

第二十章将有限等能模式中的正则玻色占据律写成单纯形上的均匀混合；第二十一章推广到能量不等的有限模式。这里在固定有限模式数的前提下，让粒子总数很大。若若干基态完全简并，其他激发模式与它们有固定正能隙，则大量粒子进入基态，但不必集中在同一个基态模式。本章将正则配分函数分成基态分割数与激发模式的几何权重，精确得到激发占据的联合极限、基态比例的随机极限及配分函数的首个有限数修正。这是有限模式、大粒子数的数学极限，不等同于空间体积和粒子数一起趋大的热力学凝聚极限。

## 32.1　正则占据律的分解

取 $g\ge1$ 个零能基态模式、$r\ge1$ 个激发模式，其能量为 $\varepsilon_j>0$（$1\le j\le r$）。固定反温度 $\beta>0$，令 $q_j=e^{-\beta\varepsilon_j}\in(0,1)$。系统含 $N$ 个无相互作用玻色粒子，基态占据用 $\boldsymbol K=(K_1,\ldots,K_g)$，激发占据用 $\boldsymbol M=(M_1,\ldots,M_r)$ 表示，均非负整数且 $\sum K_i+\sum M_j=N$。写 $|\boldsymbol m|=\sum_j m_j$。

第二十一章的正则律对一个完整占据向量给
$$
 \mathbb P_N(\boldsymbol K=\boldsymbol k,\boldsymbol M=\boldsymbol m)
 =\frac{\prod_j q_j^{m_j}}{Z_N},
 \qquad \sum_i k_i+|\boldsymbol m|=N.
 \tag{32.1}
$$
没有有标签粒子的排列因子。给定激发占据，剩余 $N-|\boldsymbol m|$ 个粒子分到 $g$ 个基态的非负整数分割数就是
$$
 D_n=\binom{n+g-1}{g-1}\quad(n\ge0),\qquad D_n=0\quad(n<0).
$$
因此
$$
 Z_N=\sum_{\boldsymbol m\in\mathbb N_0^r}
           D_{N-|\boldsymbol m|}\prod_j q_j^{m_j},\qquad
 \mathbb P_N(\boldsymbol M=\boldsymbol m)
       =\frac{D_{N-|\boldsymbol m|}\prod_j q_j^{m_j}}{Z_N}.
 \tag{32.2}
$$
且只要 $|\boldsymbol m|\le N$，条件基态占据就是剩余粒子数的均匀整数分割。

引入独立的几何变量 $\boldsymbol G=(G_1,\ldots,G_r)$，
$$
 \mathbb P(G_j=m)=(1-q_j)q_j^m,\qquad
 C=\prod_{j=1}^r(1-q_j)^{-1},\qquad S=\sum_j G_j .
$$
它们的联合分布记为 $Q$。其总和有某个正的指数矩：只要 $\tau>0$ 小到 $q_je^\tau<1$ 对所有 $j$ 成立，就有 $\mathbb E_Qe^{\tau S}<\infty$。用 (32.2)，
$$
 Z_N=C D_N\,\mathbb E_Q R_N(S),\qquad
 \frac{\mathbb P_N(\boldsymbol M=\boldsymbol m)}{Q(\boldsymbol m)}
   =\frac{R_N(|\boldsymbol m|)}{\mathbb E_Q R_N(S)},\qquad
 R_N(s)=\frac{D_{N-s}}{D_N}.
 \tag{32.3}
$$
有 $0\le R_N(s)\le1$，每个固定整数 $s\ge0$ 上 $R_N(s)\to1$。这是由几何分布构造正则激发占据的一个简单重加权公式，并非假定正则激发模式起初就独立。

## 32.2　激发占据的极限与配分函数的首项

**定理 32.1（有限激发模式的独立几何极限）。** 当 $N\to\infty$，
$$
 \frac{Z_N}{CD_N}\to1,\qquad
 \|\mathcal L_N(\boldsymbol M)-Q\|_{\rm TV}\to0.
 \tag{32.4}
$$
这里全变差距离定义为离散概率质量差绝对值之和的一半。对 $g\ge2$，全变差误差为 $O(N^{-1})$；对 $g=1$，误差为 $O(e^{-\tau N})$，其中可取某个 $\tau>0$。此外激发占据的任意固定阶混合矩收敛到 $Q$ 对应的矩。

**证明。** 由 $R_N(S)\le1$、逐点趋一，支配收敛给 $\mathbb E_QR_N(S)\to1$、配分函数比值极限；同理 $Q$ 下的重加权密度趋一于 $L^1$，即全变差极限。

若 $g\ge2$ 且 $0\le s\le N$，
$$
 R_N(s)=\prod_{l=1}^{g-1}\left(1-\frac{s}{N+l}\right).
$$
对 $a_l\in[0,1]$，$1-\prod_l(1-a_l)\le\sum_l a_l$，故 $1-R_N(s)\le(g-1)s/N$。若 $s>N$，$R_N(s)=0$，右边至少一，因此同一界仍成立。取期望得 $1-\mathbb E_QR_N(S)=O(1/N)$。重加权的全变差由
$\mathbb E_Q|R_N(S)-\mathbb E_QR_N(S)|/(2\mathbb E_QR_N(S))$
控制，分子至多 $2\mathbb E_Q(1-R_N(S))$，得 $O(1/N)$。若 $g=1$，$R_N(S)={\bf1}_{S\le N}$，激发律就是 $Q$ 在该事件条件下的分布，全变差恰为 $Q(S>N)$，由指数矩得指数界。混合矩收敛来自有限的所有阶几何矩：重加权密度在充分大 $N$ 时被 $2$ 控制，故支配收敛也适用于固定阶多项式。证毕。

由此平均激发粒子数趋于 $\sum_j q_j/(1-q_j)$，并且 $\sum M_j$ 作为随机变量保持紧。因而基态总占据 $N-\sum M_j$ 的比例趋于一（依概率）。但单个基态模式中的占据比例仍可能有非零极限波动。

## 32.3　简并时配分函数的首个有限数修正

**命题 32.2（固定简并度下的展开）。** 若 $g\ge2$，则
$$
 Z_N=\frac{C N^{g-1}}{(g-1)!}
 \left[1+\frac{g(g-1)/2-(g-1)\mathbb E_Q S}{N}
                  +O(N^{-2})\right].
 \tag{32.5}
$$

**证明。** 记 $h=g-1\ge1$。对 $0\le s\le N$ 展开有限乘积，
$$
 \frac{h!D_{N-s}}{N^h}
 =\prod_{l=1}^h\left(1+\frac{l-s}{N}\right)
 =1+\frac{h(h+1)/2-hs}{N}
      +O\!\left(\frac{(1+s)^2}{N^2}\right).
$$
余项界对 $s\le N$ 一致：有限乘积中的每个二次及以上项由常数乘 $((1+s)/N)^2$ 控制，因为其余因子尺度不超过固定常数。对 $s>N$，$D_{N-s}=0$；指数尾控制其概率及相应多项式矩，例如 $\mathbb E[(1+S)^2{\bf1}_{S>N}]=O(e^{-\tau' N})$（用更小的正指数参数 $\tau'<\tau$）。故在 $Q$ 下取期望时可将常数和一次项的截断去掉只产生指数小误差，余项期望为 $O(N^{-2})$。再由 $Z_N=C\mathbb E_QD_{N-S}$，并代 $h=g-1$ 得 (32.5)。证毕。

**例题 32.3。** 取 $g=2,r=1$，激发几何权 $q\in(0,1)$，则
$$
 Z_N=\sum_{m=0}^N (N-m+1)q^m
   =\frac{(N+1)-(N+2)q+q^{N+2}}{(1-q)^2}.
$$
由此展开 $Z_N=(1-q)^{-1}N[1+(1-q/(1-q))/N]+O(q^N)$，与 (32.5) 对 $g=2$ 的修正系数 $1-\mathbb E_QS$ 一致。

## 32.4　基态简并比例的单纯形极限

令 $\nu_g$ 是 $g$ 个非负比例 $p_i$ 之和为一的均匀单纯形概率分布；当 $g=1$，它退化于 $p_1=1$。对于 $g\ge2$，使用前 $g-1$ 坐标的 Lebesgue 测度，$\nu_g$ 密度恒为 $(g-1)!$。第二十章证明了它与参数全为一的 Dirichlet 分布相同。

**定理 32.4（基态比例与激发占据的联合极限）。** 当 $N\to\infty$，
$$
 \left(\frac{\boldsymbol K}{N},\boldsymbol M\right)
       \Longrightarrow (P,\boldsymbol G),
 \quad P\sim\nu_g,\quad P\ \text{与}\ \boldsymbol G\ \text{独立}.
 \tag{32.6}
$$
这里 $\boldsymbol G$ 的法为 $Q$，激发占据在可数离散空间理解。

**证明。** 固定某个 $\boldsymbol m$ 且令 $N>|\boldsymbol m|$。条件于 $\boldsymbol M=\boldsymbol m$，基态占据均匀分割 $n=N-|\boldsymbol m|$。对任意连续函数 $f$ 在紧单纯形上的积分，均匀整数分割的 $n^{-1}$ 比例分布趋于 $\nu_g$：由第二十章的 Dirichlet–多项混合，条件于 $P$ 时重复 $n$ 次独立模式选择，比例均方趋于 $P$，混合后即给弱收敛。乘 $n/N\to1$ 得固定 $\boldsymbol m$ 条件下 $\boldsymbol K/N$ 亦趋于 $P$ 的法。再由定理32.1，全变差收敛给每个 $\boldsymbol m$ 的边际概率趋 $Q(\boldsymbol m)$，且激发占据族紧。对任意有界连续联合测试函数，先在有限个 $\boldsymbol m$ 上逐点取极限，再用紧性控制其余尾部，即得到联合独立极限。证毕。

例如 $g=2$ 时，单个基态的粒子比例在极限中是 $[0,1]$ 上均匀分布，方差 $1/12$ 而非零；两基态总比例却趋于一。这里每个基态的占据仍可高度随机，因为它们能量恰相同，系统的正则权重没有偏好某一个模式。

## 习题

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 对 $g=1,r=1$，求配分函数的准确式与激发占据的概率，验证它是几何分布在不超过 $N$ 条件下的法，并求全变差距离。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 对 $g=2,r=1$，从 (32.2) 用有限几何和求出例题32.3 的配分函数。检查 $N=0$ 和 $N=1$ 两种特殊值。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 取 $g=3$，激发模式两个且 $q_1=q_2=1/2$，求 (32.5) 的领先项与 $1/N$ 修正系数。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 取 $g\ge2$，由定理32.4 及第20章的 Dirichlet 矩求 $\lim_{N\to\infty}\mathbb E[K_i/N]$、该比例的极限方差和不同基态比例的极限协方差。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 给定 $g,r,q_j$，证明基态总数比例 $(\sum_iK_i)/N$ 在 $L^2$ 中趋于一，且 $N-\sum_iK_i$ 的期望与方差分别趋向 $\sum_jq_j/(1-q_j)$、$\sum_jq_j/(1-q_j)^2$。

</div>
