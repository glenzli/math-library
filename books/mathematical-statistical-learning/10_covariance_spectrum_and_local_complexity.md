# 第十章　不必让最弱的方向决定整个局部复杂度

同一份特征可能有几个稳定方向，其余方向只产生微小变化。若把所有方向都按最小特征值折成一只欧氏球，一个极弱的方向就可能把所有候选的误差界一起放大。本章保留协方差的整个谱，先比较欧氏约束与预测约束各自在哪里更紧，再给出可直接计算的局部符号复杂度。

## 10.1 两个约束合取，每个方向取较紧的尺度

设 $X\in\mathbb R^d$ 有有限二阶矩，记 $\Sigma=\mathbb E XX^{\mathsf T}$。不需要 $X$ 均值为零；这里量的是线性预测的平方期望。对预测扰动 $x\mapsto w^{\mathsf T}x$，固定 $R,r>0$，定义
$$
W(R,r)=\{w:\|w\|_2\le R,\quad w^{\mathsf T}\Sigma w\le r\}.
$$
第一项限制参数，第二项限制预测大小。在 $\Sigma$ 的正交特征基中写其特征值为 $s_j\ge0$，取 $a_j^2=\min(R^2,r/s_j)$；若 $s_j=0$，直接令 $a_j^2=R^2$。设 $E_a=\{w:\sum_jw_j^2/a_j^2\le1\}$。则
$$
E_a\subset W(R,r)\subset\sqrt2\,E_a .
$$
第一条因为椭球的每个权重 $a_j^{-2}$ 同时不小于 $R^{-2}$ 和 $s_j/r$。第二条因为
$\sum_j w_j^2/a_j^2=\sum_j\max(w_j^2/R^2,s_jw_j^2/r)\le \|w\|^2/R^2+w^{\mathsf T}\Sigma w/r\le2$。这是几何上的可逆比较，不是把两种约束各自最优的方向随意拼在一起。

## 10.2 由协方差特征值给出复杂度

令 $X_1,\ldots,X_n$ 独立同分布，$\sigma_i$ 为独立公平正负号且独立于样本。记
$$
\mathfrak R_n(R,r)=\mathbb E_{X,\sigma}\sup_{w\in W(R,r)}
\frac1n\sum_i\sigma_i w^{\mathsf T}X_i .
$$
类的参数集紧，对每个样本的打分连续，所以上确界可用可数稠密子集计算。

**定理 10.1（局部谱上界）。** 若 $S(r)=\sum_{j=1}^d\min(R^2s_j,r)$，则
$$
\mathfrak R_n(R,r)\le \sqrt{\frac{2 S(r)}n}.
$$
若 $X$ 是零均值高斯向量，还可下界为 $\sqrt{S(r)/n}/(12\sqrt2)$；若 $S(r)=0$，两边都为零。

**证明。** 将样本坐标转到特征基，设 $B=n^{-1}\sum_i\sigma_iX_i$。椭球支撑函数是 $\sup_{w\in E_a}w^{\mathsf T}B=\|\operatorname{diag}(a)B\|_2$，由 Cauchy–Schwarz 和沿加权 $B$ 的取等方向可得。$W(R,r)\subset\sqrt2E_a$，再用 Jensen，
$$
\mathfrak R_n(R,r)\le\sqrt{2\mathbb E\sum_j a_j^2B_j^2}.
$$
不同样本交叉项在符号平均下为零，$\mathbb EB_j^2=s_j/n$，得上界。对高斯样本，给定一份符号，$B\sim N(0,\Sigma/n)$，因而 $\sum_j a_j^2 B_j^2$ 的分布为 $Z/n$，其中 $Z=\sum_j a_j^2s_jG_j^2$，$G_j$ 独立标准正态。$\mathbb EZ=S(r)$、$\mathbb EZ^2=S(r)^2+2\sum_j(a_j^2s_j)^2\le3S(r)^2$。若 $S(r)>0$，将 $\mathbb EZ$ 按 $Z<S(r)/2$ 和其补集拆开，Cauchy–Schwarz 给
$S(r)/2\le\sqrt{\mathbb EZ^2\Pr(Z\ge S(r)/2)}$。故该概率至少 $1/12$，得到 $\mathbb E\sqrt{Z}\ge\sqrt{S(r)/2}/12$。用 $E_a\subset W(R,r)$ 即得下界。 $\square$

这个复杂度计算只针对线性打分；若要代入损失类，仍需像[第九章](09_local_rademacher_and_risk_boundary.md)那样另证损失收缩、和风险半径相符以及集中步骤。尤其不能把用样本挑出的一个局部集合直接替代固定总体集合后，继续沿用完全相同的概率证明。有关局部复杂度与谱的更一般研究见 [Bartlett、Bousquet 与 Mendelson](https://doi.org/10.1214/009053605000000282)。

## 10.3 大特征值数出方向，小特征值记下总尾量

每个 $s_j\ge r/R^2$ 的方向贡献 $r$，其余方向贡献 $R^2s_j$。所以无论是有许多弱方向还是秩本来就很低，都不必让最小非零特征值乘进全局常数。若 $s_j\le Cj^{-2\beta}$、$\beta>1/2$，令 $K=R^2C$，对 $0<r\le K$ 取 $J=\lceil(K/r)^{1/(2\beta)}\rceil$。按排名在 $J$ 处拆开得
$$
S(r)\le Jr+K\sum_{j>J}j^{-2\beta}
\le \left(2+\frac1{2\beta-1}\right)K^{1/(2\beta)}r^{1-1/(2\beta)} .
$$
这里对高排名用积分上界，对低排名用每项至多 $r$。若进一步把这个复杂度上界和 $r$ 比大小（其余系数固定），平方后得到尺度 $r$ 至少约为 $n^{-2\beta/(2\beta+1)}$，这只是相应固定点的量级。它并没有附带一个新的无限维风险定理；在固定有限秩下，$S(r)$ 到足够小的 $r$ 还会进入另一段恰好线性的区间。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 当只有两个方向，$R=r=1$、$(s_1,s_2)=(4,0)$，写出 $W(R,r)$ 和 $E_a$ 的约束，指出第二方向为什么预测方差半径没有给额外限制。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 若 $R=1$、$r=0.1$、特征值为 $1,0.01,0$，算出三项各自贡献，写出定理上界。在 $r$ 进一步小到 $0.01$ 以下时，$S(r)$ 变成什么？

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 一维给定样本 $x_1=x_2=2$，$R=1$，总体二阶矩为 $4$，取 $r=1$。直接计算条件在这份样本下的符号复杂度，并与用符号二阶矩得出的上界比较。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 若 $s_j\le C j^{-2}$，写出第 10.3 节对 $S(r)$ 的界。设 $R,C$ 固定，解 $\sqrt{2S(r)/n}\le c r$ 的一个充分尺度，其中 $c>0$ 固定。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 若协方差恰为秩一、非零特征值为 $s>0$，且 $X$ 零均值高斯，在本章的约束下精确计算 $\mathfrak R_n(R,r)$；说明半径何时不再由参数约束主导。

</div>
