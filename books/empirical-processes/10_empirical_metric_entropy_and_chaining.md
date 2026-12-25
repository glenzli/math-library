# 第十章　从粗草图到细轮廓，多尺度能省下多少误差

在同一份样本上，两套函数可能只在几处预测值略有差别。若每套函数都按完全不同的候选项计数，就会忽略这些共有的部分。我们可以先用几个粗轮廓代替全体曲线，然后只为从粗轮廓到细轮廓的变化付代价。较细尺度虽然需要更多轮廓，但一次改动也更小。把各层的代价加起来，就得到比单一分辨率更灵活的上界。这里的距离不是参数之间的距离，而是它们在已经看到的样本上，预测到底差了多少。

## 10.1 经验距离决定符号和的增量尺度

固定一个非空有限集合 $T\subseteq\mathbb R^n$，定义
$$
Z(t)=n^{-1}\sum_{i=1}^n\varepsilon_i t_i,\qquad
d_n(s,t)=\left(n^{-1}\sum_{i=1}^n(s_i-t_i)^2\right)^{1/2}.
$$
$T$ 允许由样本确定，但条件在该样本后，它必须不再依赖待抽的符号 $\varepsilon$。独立性和 $\cosh x\le e^{x^2/2}$（比较偶次幂系数即可）给
$$
\mathbb E_\varepsilon e^{\lambda(Z(t)-Z(s))}
\le \exp\!\left(\frac{\lambda^2d_n(s,t)^2}{2n}\right).
$$
任取不一定独立的 $m$ 个增量，如果所用距离都至多 $a$，则它们绝对值的最大值的期望不超过 $a\sqrt{2\log(2m)/n}$。这是因为 $e^{\lambda\max_i|U_i|}\le\sum_i(e^{\lambda U_i}+e^{-\lambda U_i})$；再用 Jensen 和对 $\lambda>0$ 优化得到。

定义内部覆盖数 $N(u)$ 为最少用多少个中心在 $T$ 内、半径 $u$ 的 $d_n$ 闭球能覆盖 $T$。$\log N(u)$ 是度量熵；它依赖选的距离和尺度，不能只看集合有多少元素。

## 10.2 链式逼近：把每一步的计数与步长配对

**定理 10.1（固定样本的二进制熵界）。** 令 $D=\max_{s,t\in T}d_n(s,t)>0$，固定 $t_0\in T$。记 $\epsilon_j=D2^{-j}$。则对任意整数 $J\ge1$，
$$
\mathbb E_\varepsilon\sup_{t\in T}|Z(t)-Z(t_0)|
\le \epsilon_J+\frac{6}{\sqrt n}\sum_{j=1}^J\epsilon_j\sqrt{\log(2N(\epsilon_j))}.
$$
特别地，
$$
\mathbb E_\varepsilon\sup_{t\in T}|Z(t)-Z(t_0)|
\le \frac{12}{\sqrt n}\int_0^D \sqrt{\log(2N(u))}\,du .
$$
当 $D=0$ 时左侧为零。

**证明。** 对每层 $j\ge1$ 选大小为 $N(\epsilon_j)$ 的内部网，为每个 $t$ 选距它不超过 $\epsilon_j$ 的代表 $\pi_j(t)$。令 $\pi_0(t)=t_0$，半径为 $\epsilon_0=D$。用
$$
Z(t)-Z(t_0)=Z(t)-Z(\pi_J(t))+\sum_{j=1}^J[Z(\pi_j(t))-Z(\pi_{j-1}(t))]
$$
分开各层。Cauchy–Schwarz 给首项的绝对值至多 $d_n(t,\pi_J(t))\le\epsilon_J$。第 $j$ 层实际使用的配对最多有 $N(\epsilon_j)N(\epsilon_{j-1})$ 个，并且每对距离不超过 $\epsilon_j+\epsilon_{j-1}=3\epsilon_j$。用上一节的最大值估计，再用 $N(\epsilon_{j-1})\le N(\epsilon_j)$，得到第 $j$ 层的贡献至多 $6\epsilon_j\sqrt{\log(2N(\epsilon_j))}/\sqrt n$。

在区间 $[\epsilon_{j+1},\epsilon_j]$ 上，$N(u)\ge N(\epsilon_j)$，且区间长度为 $\epsilon_j/2$，因此相应的积分至少是 $\frac{\epsilon_j}2\sqrt{\log(2N(\epsilon_j))}$。故所有层的和可用积分控制，再令 $J\to\infty$，残差 $\epsilon_J$ 消失。 $\square$

若只允许一个覆盖尺度，过细的覆盖会把大量细节的对数计数都放进同一个粗步长。分层后，粗步长只付少数粗代表的代价，细层即便多也各自乘了较小的 $\epsilon_j$。这是 Dudley 型熵积分背后的主要机制；历史上的高斯过程版本见 [Dudley 的原始论文](https://doi.org/10.1016/0022-1236(67)90017-1)。

## 10.3 低维预测面不必按外部维数计数

**例 10.2（落在 $p$ 维面上的有限类）。** 若 $T$ 在 $d_n$ 意义下包含于一个 $p$ 维子空间内的半径 $R$ 的球，$p\ge1$，则
$$
N(u)\le(1+2R/u)^p .
$$
证明这一点可取一个极大的两两距离大于 $u$ 的子集，它一定覆盖 $T$。以这些点为中心取 $u/2$ 的开球，两两不交，又全落在半径 $R+u/2$ 的球里。比较同一子空间内的 $p$ 维体积即得。

因 $D\le2R$，定理中的积分上界至多
$$
2R\left[\sqrt{\log 2}
+\sqrt p\left(\sqrt{\log2}+\frac{\sqrt\pi}{2}\right)\right].
$$
具体地，代入 $s=u/(2R)$，用 $1+1/s\le2/s$（$0<s\le1$）及 $\int_0^1\sqrt{\log(1/s)}\,ds=\sqrt\pi/2$。所以对于这种几何，复杂度可以按 $R\sqrt{p/n}$ 的量级控制。这个界只利用了投影后的预测集合；如果还有额外结构，如[第九章](09_rademacher_contraction_and_lipschitz_loss.md)的线性对偶范数计算，则应选更贴合问题的界，而不是强行套熵估计。

## 10.4 随机少看几个坐标，仍可分开哪些迹

[第八章](08_vc_dimension_and_uniform_deviation.md)先把所有不同的指示迹数出来，所以它给出的误差界里有 $\log n$。链式逼近在尺度 $u$ 上只需分开相距超过 $u$ 的迹。对于两个指示迹，$d_n^2$ 就是它们在样本坐标上意见不合的比例。一对迹若在很多坐标上不合，即使只抽查部分坐标，也有很大机会看出它们的差别。

**命题 10.3（有限 VC 维的经验覆盖）。** 设 $\mathcal A$ 为非空集合类，VC 维为有限整数 $d$。对任意固定样本 $x_1,\ldots,x_n$（$n\ge1$），令 $T$ 为由 $\mathcal A$ 给出的指示向量全体。对于 $d\ge1$ 和 $0<u\le1$，经验距离的内部覆盖数满足
$$
N(u)\le (6e/u^2)^{2d}.
\tag{10.2}
$$
若 $d=0$，则 $T$ 只含一个向量，$N(u)=1$。

**证明。** 选取一个极大的两两 $d_n$ 距离大于 $u$ 的子集，大小记为 $M$。极大性保证它是内部 $u$-网，故 $N(u)\le M$。若 $M=1$ 已得结论。否则在 $n$ 个坐标中独立有放回地抽 $k=\max\{d,\lceil3u^{-2}\log M\rceil\}$ 次。对极大子集中的每一对迹，一次抽查仍看不出区别的概率至多 $1-u^2$，这对迹在全部抽查坐标上相同的概率至多 $e^{-ku^2}$。按 $\binom M2$ 对取并集，任一对没被分开的概率至多 $\binom M2 M^{-3}<1$。因此存在一份 $k$ 坐标列表，把这 $M$ 个迹全部分开。

这份列表所能实现的迹数仍受 Sauer 界控制，重复坐标也在定理 8.2 的允许范围内。因 $k\ge d$，有 $M\le(ek/d)^d$。写 $z=(\log M)/d$，则 $k/d\le2+3z/u^2$，进而
$$
z\le 1+\log(2+3z/u^2)
\le 1+\log(3/u^2)+\log(1+z).
$$
由 $1+z\le 2e^{z/2}$，得到 $z\le 2\log(6e/u^2)$，即 (10.2)。若 $d=0$，任何一点都不能在两集合之间切换是否被选中，故所有指示迹相同。

**推论 10.4（经验分布的 VC 一致偏差）。** 在定理 8.3 的可数可测集合类与独立同分布样本设定下，存在与 $n,d$ 无关的常数 $C$，使
$$
\mathbb E D_n\le C\sqrt{(d+1)/n}.
$$
因此对任意 $0<\delta<1$，以至少 $1-\delta$ 的概率有
$$
D_n\le C\sqrt{(d+1)/n}+\sqrt{\frac{\log(1/\delta)}{2n}} .
\tag{10.3}
$$

**证明。** 固定样本后，从指示迹中选一个锚点 $t_0$。因各坐标为零或一，$\mathbb E_\varepsilon|Z(t_0)|\le(\mathbb E_\varepsilon Z(t_0)^2)^{1/2}\le n^{-1/2}$。若直径为零，这已经控制了使用绝对值的全部符号复杂度。否则 $D\le1$，用命题 10.3 和定理 10.1，并将积分上限放宽到 $1$，得到
$$
\begin{aligned}
\int_0^D\sqrt{\log(2N(u))}\,du
&\le \int_0^1
\left[\sqrt{\log 2+2d\log(6e)}+2\sqrt{d\log(1/u)}\right]du\\
&=\sqrt{\log 2+2d\log(6e)}+\sqrt{\pi d}.
\end{aligned}
$$
在第一行用了 $\sqrt{v+w}\le\sqrt v+\sqrt w$，最后的积分与例 10.2 相同。加回锚点的一项就得到对所有固定样本一致的 $C_0\sqrt{(d+1)/n}$ 上界。代入[定理 7.1](07_symmetrization_and_bounded_differences.md)的对称化不等式，得期望界，最后应用定理 7.3 的有界差分尾界。

例如，对实线上的有理端点区间，$d=2$，所以统一概率误差的期望界按 $n^{-1/2}$ 缩小。在同一批观测上要比较许多区间时，用 (10.3) 控制的是所有区间的最大误差，仍允许最后才决定报告哪一个。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 令 $n=4$，$s=(0,0,0,0)$、$t=(1,1,1,1)$。求 $d_n(s,t)$、$Z(t)-Z(s)$ 的精确指数矩，并算它的绝对值期望。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 在 $n=1$ 时取 $T=\{0,\eta,a,a+\eta\}$，其中 $a>3\eta>0$。求 $N(D/2)$，以及 $0<u<\eta$ 时的 $N(u)$。这两个数字各描述什么精度？

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 将 $T$ 整体平移后再按正数 $b$ 缩放。给出锚定符号增量上确界、直径、覆盖数和定理 10.1 的积分各如何变化。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 已知 $0<D\le A$，且 $N(u)\le(A/u)^v$ 对所有 $0<u\le D$ 成立，其中 $v>0$。给出熵积分只用 $A,D,v$ 表示的上界。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 令 $T=\{0,(\varepsilon_1,\ldots,\varepsilon_n)\}$，用零向量作锚点。求 $\sup_{t\in T}|Z(t)-Z(0)|$，并指出为何不能将 §10.1 的固定增量指数矩界用于这个随符号变化的集合。

</div>

<div data-mb-exercise="ch10-ex06">

**练习 10.6。** 对实线上的有理左阈值集合，固定一份有 $n$ 个互异点的样本，把样本坐标按大小排列。用 $t_j$ 表示恰选中前 $j$ 点的迹。写出 $d_n(t_j,t_k)$，再用等间隔的前缀长度选择一个内部 $u$-网，证明 $N(u)\le 1+u^{-2}$ 对 $0<u\le1$ 成立。

</div>
