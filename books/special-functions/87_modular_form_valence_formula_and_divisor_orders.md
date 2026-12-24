# 第八十七章 亚纯模形式的价数公式与零极点阶

模形式必须同时满足解析性和群变换律，因此零点的位置及总数并非任意。上一章已经确定模不变量 $j$ 在完备化模空间上是一一坐标，本章将这一结构与第85章的弱全纯及亚纯生成形式结合，推出任意偶整数权模形式的价数公式。该公式不仅约束全纯形式能有多少零点，也准确处理尖点、两个椭圆轨道和极点，并明确说明为什么两个椭圆点的零阶带分数权重。

## 87.1 零极点阶的约定与不变性

设 $k\in 2\mathbb Z$，$f$ 为非零权 $k$ 亚纯模形式，即它在 $\mathbb H$ 亚纯，在模变换下满足

$$
f(\gamma\tau)=(c\tau+d)^k f(\tau),
$$

并在尖点坐标 $q$ 中亚纯。记 $\operatorname{ord}_\tau f$ 为通常局部 Laurent 首个非零指数，零点为正，极点为负，非零全纯点为零。$\operatorname{ord}_\infty f$ 为尖点 $q$ 展开的最低幂。

在上半平面，$c\tau+d$ 不为零，而 $\gamma$ 是局部双全纯映射，所以 $\operatorname{ord}_{\gamma\tau}f=\operatorname{ord}_\tau f$。因此普通阶数可按模轨道记录。各个轨道的零极点总数有限：在尖点穿孔邻域内 Laurent 首项保证没有额外零极点；剩下的上半平面代表可以取在一个截断的紧基本区域之内。非零亚纯函数的零极点在紧集内只有有限个。

设 $e_\tau=|\Gamma_\tau|$，上一章证明 $e_\tau=2$ 或 $3$ 分别当 $\tau$ 属于 $i$ 或 $\rho$ 的模轨道，其他情况下为1。对不变的亚纯函数 $f$（权零），自然商坐标 $w^{e_\tau}$ 中的阶数就是 $\operatorname{ord}_\tau f/e_\tau$，这是整数。对非零权一般不必是整数，但保留普通阶数除以稳定子阶数的权重仍会给出统一计数公式。

## 87.2 生成形式的显式价数

第85章给出每个偶权唯一的残余指数 $a\in\{0,1,2\}$、$b\in\{0,1\}$，使 $4a+6b\equiv k\pmod{12}$，并置

$$
m=\frac{k-4a-6b}{12},\qquad F_k=Q^aR^b\Delta^m.
$$

第86章的轨道分类和第83章的简单零点结论说明：

$$
\operatorname{ord}_{\rho}F_k=a,\quad
\operatorname{ord}_{i}F_k=b,\quad
\operatorname{ord}_{\infty}F_k=m.
$$

其余轨道的阶数全部为零：因为 $\Delta$ 在 $\mathbb H$ 无零点，$Q$ 的零点全在 $\rho$ 轨道，$R$ 的零点全在 $i$ 轨道。尖点公式来自 $\Delta=q+O(q^2)$、$Q=1+O(q)$、$R=1+O(q)$。因此生成形式的加权总阶恰是

$$
m+\frac b2+\frac a3=\frac k{12}.
$$

其中 $m$ 可负，亚纯性允许尖点极点。这一等式已经揭示一般价数公式的权重和右侧。

## 87.3 价数公式与证明

**定理（全模群亚纯模形式价数公式）。** 对任意满足前述假设的非零权 $k$ 亚纯模形式，

$$
\boxed{
\operatorname{ord}_\infty f+\frac12\operatorname{ord}_i f+
\frac13\operatorname{ord}_\rho f+
\sum_{\tau\in\mathcal R}\operatorname{ord}_\tau f=\frac k{12}.}
$$

这里 $\mathcal R$ 从除 $i,\rho$ 外的上半平面每个模轨道选择一个代表，仅有限多项非零。若使用闭基本区域列举点，须将发生边界识别的点合并为同一轨道，不能将边界两份均重复计数。

**证明。** 第85.5节给出唯一表示 $f=F_k H(j)$，其中 $H$ 为非零有理函数。根据第86章，$j:X\to\widehat{\mathbb C}$ 为双全纯对应。设有理函数在球面点 $z$ 的阶为 $\operatorname{ord}_z H$。用局部复合的 Taylor（或 Laurent）首项，以及上半平面到商自然坐标的局部次数 $e_\tau$，得

$$
\operatorname{ord}_\tau H(j)=e_\tau\operatorname{ord}_{j(\tau)}H,\qquad
\operatorname{ord}_\infty H(j)=\operatorname{ord}_\infty H.
$$

对于尖点第二式，目标端局部坐标 $1/j=q+O(q^2)$，不再额外乘稳定子阶数。再用代数基本定理，对于有理函数 $H=P/S$（$P,S$ 为非零多项式），球面全部阶数和为零：有限根的计重总数分母分子相减是 $\deg P-\deg S$，而无穷远阶数为 $\deg S-\deg P$。

$$
\operatorname{ord}_\infty H+\sum_{z\in\mathbb C}\operatorname{ord}_zH=0.
$$

通过轨道一一对应，将上式转换为 $H(j)$ 的加权总阶为零。阶数在函数相乘时相加，于是 $f$ 的加权总阶等于 $F_k$ 的加权总阶，即 $k/12$。证毕。

这一证明从生成结构和局部商坐标直接导出，不使用沿基本区域边界积分时需处理顶点半圆与三分之一圆的技巧；两类分数权重是有限稳定子阶数的倒数，不是任意插入的系数。

## 87.4 椭圆点的强制零阶与全纯性判定

写 $f=F_k H(j)$，因 $j(i)=1728$、$j(\rho)=0$，可把局部阶数完整表达为

$$
\begin{aligned}
\operatorname{ord}_\rho f&=a+3\operatorname{ord}_0H,\\
\operatorname{ord}_i f&=b+2\operatorname{ord}_{1728}H,\\
\operatorname{ord}_\infty f&=m+\operatorname{ord}_\infty H.
\end{aligned}
$$

其余上半平面点阶数恰为 $\operatorname{ord}_{j(\tau)}H$。特别 $\operatorname{ord}_\rho f\equiv a\pmod3$、$\operatorname{ord}_i f\equiv b\pmod2$。这两个同余适用于任何非零亚纯形式，包括出现极点的形式。

若 $f$ 在 $\mathbb H$ 全纯，由 $0\le a<3$、$0\le b<2$，$H$ 不能在 $0,1728$ 有极点，否则相应上半平面零阶变成负数；其他有限值也不能有极点。故 $H$ 是多项式，这从局部阶数重新证明了第85.2节。对于非零多项式 $H$，尖点非负阶的条件恰为 $\deg H\le m$。要求尖点消失则进一步要求 $\deg H\le m-1$。

另一方面通过价数公式，任意非零全纯形式满足

$$
\operatorname{ord}_\infty f\le
\frac k{12}-\frac a3-\frac b2=m.
$$

这与前述最大可能尖点消失阶相同；只要 $m\ge0$，该上界由 $F_k$ 自身达到。若 $m<0$，全纯形式必为零。

## 87.5 明确构造示例及 Fourier 判等

对任意 $\alpha\in\mathbb C$，构造权12全纯形式

$$
f_\alpha=Q^3-\alpha\Delta=\Delta(j-\alpha).
$$

它在尖点常数项为1。若 $\alpha\notin\{0,1728\}$，它的零点模轨道恰一个且上半平面单零；若 $\alpha=0$，$f_0=Q^3$ 在 $\rho$ 轨道有三重零；若 $\alpha=1728$，$f_{1728}=R^2$ 在 $i$ 轨道有二重零。三类加权总阶均为一，即 $12/12$，展示了普通零点与两类椭圆零点的交换关系。

对于任意权 $k$ 非零全纯模形式，若已知其 $q^0,\ldots,q^m$ 系数均为零，其中 $m\ge0$ 是第87.2节的整数，则其尖点阶至少 $m+1$，与上节矛盾。故两个权 $k$ 全纯模形式只要前 $m+1$ 项（包括常数项）相同，就必恒等。

这一有限判据比直接使用权重的整数部分 $\lfloor k/12\rfloor$ 在 $k\equiv2\pmod{12}$ 有一项改进：此时 $a=2,b=1$，即两个椭圆点组合贡献 $7/6$，从而 $m=\lfloor k/12\rfloor-1$。例如权14的全纯形式只能是 $Q^2R$ 的常数倍，仅比较常数项即可判等；权26只需要常数项和 $q$ 一次项。这个改进来自被迫存在的椭圆点零阶，不是针对 Fourier 系数的偶然经验。

## 习题

<div data-mb-exercise="ch87-ex01">

对权 $k=-2,2,4,8,14,26$ 计算 $a,b,m$ 和生成形式的三个特殊阶数，并验证其加权总阶。

</div>
<div data-mb-exercise="ch87-ex02">

直接利用第83章的 $Dj=-Q^2R/\Delta$ 与整体轨道分类，求 $Dj$ 的全部非零阶数并验证价数公式。为什么它是弱全纯而非全纯权二形式？

</div>
<div data-mb-exercise="ch87-ex03">

当 $\alpha,\beta$ 为不同且都不等于 $0,1728$ 的复数，研究权12亚纯形式 $\Delta(j-\alpha)^3/[(j-\beta)(j-1728)]$。计算它的零极点阶及加权总和，判断是否弱全纯。

</div>
<div data-mb-exercise="ch87-ex04">

设 $k=48$，给出具有尖点二重消失、$i$ 轨道恰二重零、$\rho$ 轨道恰三重零且其他轨道无零点的非零全纯形式；证明这些要求决定其至多相差非零常数倍。检验若额外要求一个普通轨道的零点是否可能。

</div>
<div data-mb-exercise="ch87-ex05">

求权38、40、42的全纯模形式 Fourier 判等所需的最少首项个数（常数项计入），并证明这些个数不能进一步统一减小。

</div>

[本章习题解答](SOLUTIONS.md#第八十七章)
