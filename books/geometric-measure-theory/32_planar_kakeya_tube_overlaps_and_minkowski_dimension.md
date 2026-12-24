# 第三十二章　方向各不相同的细管，能挤进多小的面积

把平面中每条单位线段加粗成细管。同方向的管完全可以重合，但夹角一旦变大，它们即使交错通过，相交部分也只能留在小小的平行四边形里。若每个方向都有一条管，面积会不会仍被挤得只剩几个小圆点？逐对算重叠，再把重叠相加，可以看出面积至多被压掉一个对数因子；这已经足以确定邻域的盒维数。

## 32.1 两条管相交只看两个法向坐标

把方向看作角度模 $\pi$ 的圆，方向距离 $\alpha$ 取较短圆弧长，故在 $[0,\pi/2]$ 中。对 $0<\delta\le1/4$，一条 $\delta$ 管是沿某个单位线段放置的、长度 $1$、总宽 $\delta$ 的闭矩形。其面积恰为 $\delta$；此处宽度不是半宽。

**引理 32.1（相交面积与夹角）。** 若两条 $\delta$ 管的方向距离为 $\alpha>0$，则
$$
 |T\cap T'|\le \min\left(\delta,\frac{\delta^2}{\sin\alpha}\right)
 \le \min\left(\delta,\frac{\pi\delta^2}{2\alpha}\right).
 \tag{32.1}
$$

**证明。** 将两条管各延长成无限长带。令 $n,n'$ 是两个单位法向量，两个带分别由 $n\cdot x$、$n'\cdot x$ 各落在一个长为 $\delta$ 的区间内给出。合起来，在线性映射 $x\mapsto(n\cdot x,n'\cdot x)$ 下，带的交会恰映到面积 $\delta^2$ 的直角矩形，映射行列式绝对值为 $\sin\alpha$。所以带的交面积为 $\delta^2/\sin\alpha$，而有限管的交不超过这个数或单管面积。本章只在 $0<\alpha\le\pi/2$ 使用 $\sin\alpha\ge2\alpha/\pi$。

## 32.2 分开角度以后，重叠和只长一个对数

**定理 32.2（平面管并集）。** 若 $T_1,\ldots,T_N$ 的方向两两至少相距 $\delta$，则有与方向位置无关的常数 $c,C>0$，使
$$
 \int_{\mathbb R^2}\left(\sum_{i=1}^N\boldsymbol 1_{T_i}\right)^2
   \le C N\delta(1+\log N),\qquad
 \left|\bigcup_{i=1}^N T_i\right|
   \ge \frac{cN\delta}{1+\log N}.
 \tag{32.2}
$$
这一平方积分思路源自平面 Kakeya 估计，可进一步参看 Córdoba 的 [The Kakeya Maximal Function and the Spherical Summation Multipliers](https://www.jstor.org/stable/2374006)。

**证明。** 固定第 $i$ 条方向，把其余方向按到它的距离递增排列，记第 $k$ 个距离为 $\alpha_{i,k}$。从方向圆上截出长 $2\alpha_{i,k}$ 的弧，至少容纳第 $i$ 条及另 $k$ 条方向；由最小间距，$k\delta\le2\alpha_{i,k}$。利用 (32.1)，对这条管和其他管的相交面积求和，得到
$$
 \sum_{j\ne i}|T_i\cap T_j|
    \le C\sum_{k=1}^{N-1}\frac{\delta}{k}
    \le C\delta(1+\log N).
$$
再加对角的 $|T_i|=\delta$，在所有 $i$ 上求和，得到平方积分。令 $m=\sum_i\boldsymbol 1_{T_i}$、$U=\bigcup_i T_i$。由 $\int m=N\delta$ 与 Cauchy–Schwarz，
$$
 (N\delta)^2=\left(\int_U m\right)^2
       \le |U|\int_{\mathbb R^2}m^2,
$$
故有并集面积下界。$N=1$ 时没有非对角项，公式仍成立。

**推论 32.3（部分管也可用同一分母）。** 若 $S_i\subseteq T_i$ 可测，且 $\sum_i|S_i|\ge aN\delta$，其中 $0<a\le1$，则
$$
 \left|\bigcup_{i=1}^N S_i\right|\ge
 \frac{ca^2N\delta}{1+\log N}.
 \tag{32.3}
$$

**证明。** 计数函数换成 $m_S=\sum_i\boldsymbol 1_{S_i}$。它的一次积分至少为 $aN\delta$，平方被整管的平方逐点控制，故同一个 Cauchy–Schwarz 不等式给结论。它不要求每条管上的那部分连续，也不要求每条管保留相同面积。

## 32.3 单尺度估计给出平面 Kakeya 的盒维数

设有界集 $E\subseteq\mathbb R^2$ 每个方向上都含有一条单位线段，这里称它为平面 Kakeya 集。记 $E_\delta=\{x:\operatorname{dist}(x,E)<\delta\}$，$N_\delta(E)$ 为半径 $\delta$ 的球覆盖所需的最少个数。

**推论 32.4（盒维数）。** 对这样的 $E$，
$$
 |E_\delta|\ge \frac{c}{1+\log(1/\delta)},\qquad
 N_\delta(E)\ge\frac{c'}{\delta^2(1+\log(1/\delta))}.
 \tag{32.4}
$$
因此上下盒维数都为 $2$。

**证明。** 取方向圆上等间距的 $N=\lfloor\pi/\delta\rfloor$ 个方向，间距为 $\pi/N\ge\delta$，且 $N\delta$ 有一个正的绝对下界。在各单位线段中心加宽成 $\delta$ 管，每点距原线段至多 $\delta/2$，故这些管都在 $E_\delta$ 中。(32.2) 给第一条界。若以 $N_\delta(E)$ 个半径 $\delta$ 的球盖住 $E$，将它们半径加倍即盖住 $E_\delta$，得 $|E_\delta|\le 4\pi\delta^2 N_\delta(E)$，于是有第二条界。有界平面集另有 $N_\delta(E)\le C_E\delta^{-2}$ 的格网覆盖上界。对这些界取对数后除以 $\log(1/\delta)$，对数损失对极限没有贡献，所以上下盒维数相同且等于二。

这里控制的是所有球同一半径的覆盖。Hausdorff 维数允许一部分用很小的球，另一部分用略大的球，不能从 (32.4) 直接推出。下一章将使用 (32.3) 把被各尺度盖住的线段片段分别计数。

## 32.4 习题

<div data-mb-exercise="ch32-ex01">

**32.1** 两条总宽均为 $\delta$ 的无限长带夹角为 $\pi/6$。算它们交的面积；说明改变两条带的横向位置为何不影响结果，而截成有限管后这个量只给上界。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2** 若 $N$ 条 $\delta$ 管的方向实际至少相距 $K\delta$，其中 $K\ge1$，证明并集面积下界可以改成
$$
 cN\delta\left(1+\frac{1+\log N}{K}\right)^{-1}.
$$

</div>

<div data-mb-exercise="ch32-ex03">

**32.3** 设 $N\ge2$，至少一半的 $\delta$ 管各有可测部分面积不小于 $\delta/4$，其余部分可能都空。用推论 32.3 给出这些保留部分并集面积的下界，无需再挑出恰好一半的管。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4** 若 $E$ 仅在某个角度集合 $D$ 的每个方向内含单位线段，但 $D$ 的圆弧外测度为 $m>0$，证明 $E$ 的上下盒维数仍为 $2$。不要预设 $D$ 可测。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5** 解释为什么有理点集 $\mathbb Q^2\cap[0,1]^2$ 的盒维数为 $2$，而它的 Hausdorff 维数为 $0$。它说明单尺度覆盖可能漏掉什么？

</div>

[查看习题解答](SOLUTIONS.md#第三十二章)
