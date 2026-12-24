# 第八十五章　Schauder 不动点与紧像的有限维近似

压缩映射能通过重复迭代找到唯一不动点；然而许多方程给出的算子并不缩短距离。另一条路是问：所有输出能否用有限个点近似？如果可以，先把输出压到这些点生成的有限维凸集，在那里找一个近似不动点，再借输出的紧性取极限。这个过程只证明存在，不会偷偷得到唯一性或迭代收敛。

## 85.1 从紧像中挑有限个代表

设 $X$ 为实 Banach 空间，$C\subset X$ 非空、闭且凸，连续映射 $T:C\to C$ 的像相对紧。记 $K=\overline{T(C)}\subset C$。对每个 $\varepsilon>0$，可选 $y_1,\ldots,y_m\in K$，使 $K$ 被中心在这些点的开 $\varepsilon$ 球覆盖。定义

$$
b_j(y)=(\varepsilon-\|y-y_j\|)_+,\qquad
P_\varepsilon(y)
=\frac{\sum_j b_j(y)y_j}{\sum_j b_j(y)}\quad(y\in K).
$$

因覆盖为开球，分母处处正，$P_\varepsilon$ 连续。它的值落在有限凸包 $C_\varepsilon=\operatorname{conv}\{y_1,\ldots,y_m\}\subset C$。由凸组合及三角不等式，

$$
\|P_\varepsilon(y)-y\|
\le \frac{\sum_j b_j(y)\|y_j-y\|}{\sum_j b_j(y)}
<\varepsilon.
$$

这里没有为每个点直接挑最近的网点，那样的取整一般不连续。凸权既保留误差，又把具有不连续边界的选择改成一个连续映射。

## 85.2 先在有限维里找近似不动点

**Schauder 不动点定理。** 在上述条件下，存在 $x\in C$ 使 $Tx=x$。

对固定 $\varepsilon$，$S_\varepsilon=P_\varepsilon T$ 把有限维紧凸集 $C_\varepsilon$ 连续地映到自身。由 Brouwer 定理，它有不动点 $x_\varepsilon$，因而

$$
\|x_\varepsilon-Tx_\varepsilon\|
=\|P_\varepsilon(Tx_\varepsilon)-Tx_\varepsilon\|<\varepsilon.
$$

这里用的是 Brouwer 在非空紧凸集上的形式。如果只知道闭球版本，可在凸集的有限维仿射包内选包含它的闭球，借欧氏最近点投影先把闭球送到凸集，再复合 $S_\varepsilon$。闭球自映射的不动点必已落入凸集，故仍然适用。

令 $\varepsilon_n\downarrow0$。因 $Tx_{\varepsilon_n}$ 在紧集 $K$ 内，一条子列收敛到 $x\in K$。残差界保证相应的 $x_{\varepsilon_n}$ 也趋于 $x$，再由 $T$ 连续得到 $Tx=x$。我们用的是 $T(C)$ 紧，而不是整个 $C$ 紧；$C$ 不必有界。若 $X$ 是复 Banach 空间，可以在证明中把它按实数看，范数与通常凸性没有改变。

## 85.3 为什么有界不能代替紧像

在实 $\ell^2$ 的闭单位球 $B$ 上定义

$$
T(x_1,x_2,\ldots)=\bigl(\sqrt{1-\|x\|_2^2},x_1,x_2,\ldots\bigr).
$$

它连续且将 $B$ 映入单位球面。若 $Tx=x$，后续坐标给出 $x_{n+1}=x_n$；平方可和的常数序列只能为零，但 $Tx$ 始终范数一，矛盾。这里 $T(B)$ 只是有界：标准单位向量 $e_n$ 被移到 $e_{n+1}$，这些点没有收敛子列。有限维 Brouwer 的有界球想法不能在无限维不经紧性就原样使用。

闭性与凸性也各有职责。闭性保证极限仍在可行集，凸性保证有限近似的输出不会跑出可行集。从 $[0,1]$ 去掉左端点后，例子是 $T(t)=t/2$：像在实线中相对紧，集合凸，但找不到区间内不动点。若用单位圆作非凸可行集，非平凡旋转也没有不动点。

## 85.4 得到一个不动点，不等于知道怎么走过去

取 $T(x)=1-x$ 在 $[0,1]$ 上。Schauder 的假设全满足，不动点是 $1/2$；但从任何其它点开始做 $x_{n+1}=T(x_n)$，会在两个点间交替。证明中真正趋于零的是从不同有限维近似得到的残差，而不是同一条原始轨道的步长。若需要具体可计算的误差界，仍要另加收缩性、单调性或其它条件。下一章将从“已知不动点全都不会出一个大球”出发，用这条存在定理反过来构造一个解。

## 85.5 习题

<div data-mb-exercise="ch85-ex01">

用网点 $0,1$ 与 $\varepsilon=2/3$ 在 $K=[0,1]$ 实现 85.1 的 $P_\varepsilon$。求 $P_\varepsilon(1/2)$ 与 $P_\varepsilon(1/6)$，说明这种近似是否必须在网点间等于恒等映射。

</div>

<div data-mb-exercise="ch85-ex02">

在 $X=C([0,1])$ 取闭球 $\|f\|_\infty\le2$，设

$$
(Tf)(t)=t\left(1+\tfrac12\int_0^1 f(s)\,ds\right).
$$

验证 Schauder 的条件，然后不用迭代直接找出它的所有不动点。

</div>

<div data-mb-exercise="ch85-ex03">

把 85.3 的移位例子完整核对一遍：说明 $T$ 连续、像的范数等于一、没有不动点，且用像中的一列给出不同点之间的精确距离以排除紧性。

</div>

<div data-mb-exercise="ch85-ex04">

证明 Banach 空间中紧集 $K$ 的闭凸包仍紧。提示：先逼近每个凸组合中的支点，再用有限维凸包本身的全有界性。

</div>

<div data-mb-exercise="ch85-ex05">

在 $\mathbb R^2$ 的单位圆上取 $T(x_1,x_2)=(-x_2,x_1)$。说明这一例保留了 Schauder 的哪些假设、漏掉了哪一个，以及为什么没有不动点。

</div>

[本章习题解答](SOLUTIONS.md#第八十五章)
