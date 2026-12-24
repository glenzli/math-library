# 第三十四章　两份生成族相减，为什么临界值正是 Reeb 弦的长度

在一阶喷流空间里，Reeb 方向只改变高度。要从一层 Legendrian 到另一层，起点与终点必须有同一个底点和同一个斜率，只有高度不同。若两层都由上一章的生成族给出，可以把这些条件一起收进一个差函数：纤维求导挑出两层的真正分支，底点求导让斜率相同，函数值给出旅行时间。这里还要区分两种信息：弦本身不依赖增加了多少辅助变量，但差函数临界点的未归一化 Morse 指标会随之改变。

## 34.1 一条弦对应一对高度不同的临界分支

取生成族 $S_0(q,\xi)$ 与 $S_1(q,\eta)$，相应的 Legendrian 浸入记为 $i_0,i_1$，它们的纤维临界集记为 $\Sigma_0,\Sigma_1$。在公共底点上定义差函数

$$
\mathcal D(q,\xi,\eta)=S_1(q,\eta)-S_0(q,\xi).
\tag{34.1}
$$

接触形式 $\alpha=dz-p\,dq$ 的 Reeb 场为 $\partial_z$：它使 $\alpha(R)=1$ 且 $d\alpha(R,\cdot)=0$。因此一条从 $i_0$ 到 $i_1$ 的正向 Reeb 弦是保持 $q,p$ 不变、沿 $z$ 增大的线段。

**命题 34.1（弦和差函数临界点）。** $\mathcal D$ 取正值的临界点，恰对应由一个 $i_0$ 参数代表开始、在一个 $i_1$ 参数代表结束的正向 Reeb 弦。临界值等于弦的时间及 $\int\alpha$。

**证明。** 对 $\xi,\eta$ 的临界条件是 $\partial_\xi S_0=0$ 与 $\partial_\eta S_1=0$，给两份临界集上的点。对 $q$ 的条件为 $\partial_q S_1=\partial_q S_0$，恰让两个代表有同一 $p$。两代表的 $z$ 差就是 $\mathcal D$；差为正时沿 $\partial_z$ 流该时长正好从下层到上层，并且 $\alpha(\partial_z)=1$。反过来看一条弦及两端的生成参数，逐一复原这三个临界条件。若 $i_0,i_1$ 都嵌入，同一几何弦只有这一对参数；若仅浸入，几何端点的不同参数代表可以造成重复记数。

若用同一生成族找同一 Legendrian 的弦，仍应取两个独立的纤维参数。取相同参数时 $\mathcal D=0$，给临界集的一条对角副本，却不是真正的正时长 Reeb 弦。

## 34.2 Morse 指标怎样拆成三个部分

选一个临界参数 $(q_*,\xi_*,\eta_*)$，假设两端的纤维 Hessian

$$
B_0=S_{0,\xi\xi}(q_*,\xi_*),\qquad
B_1=S_{1,\eta\eta}(q_*,\eta_*)
$$

均非退化。由[上一章](33_legendrian_generating_families_and_caustics.md)的隐函数结论，两个分支在 $q_*$ 附近可写成 $j^1f_0,j^1f_1$。

**定理 34.2（差函数 Hessian 的惯性分解）。** 在临界参数处，$\operatorname{Hess}\mathcal D$ 与下列对称块矩阵合同：

$$
\operatorname{Hess}(f_1-f_0)\ \oplus\ (-B_0)\ \oplus\ B_1 .
\tag{34.2}
$$

因此差函数非退化当且仅当 $f_1-f_0$ 在底点非退化；非退化时其 Morse 指标为

$$
\operatorname{ind}(f_1-f_0)+\operatorname{ind}(-B_0)+\operatorname{ind}(B_1),
\tag{34.3}
$$

其中 $\operatorname{ind}$ 记负特征值的重数。

**证明。** 将两个纤维坐标分别平移到随 $q$ 移动的临界点 $\xi_0(q)$、$\eta_1(q)$。在新坐标 $(q,\widetilde\xi,\widetilde\eta)$ 中，两函数在纤维坐标为零时就是 $f_i(q)$，纤维一阶导数则在整条零截面上恒为零。因此对底点求导后，所有混合二阶项在此处都为零；纤维二阶项就是 $B_i$。于是新坐标下的 Hessian 恰为 (34.2)。在临界点 Hessian 坐标变换只有合同项，不多出含一阶导数的项；Sylvester 惯性定律给 (34.3)。

若把下层稳定化为 $S_0+Q_0$、上层为 $S_1+Q_1$，非退化二次型 $Q_i$ 不添弦，且其临界值均为零，所以作用量 $\int\alpha$ 不变。Hessian 却添加 $-\operatorname{Hess}Q_0$ 和 $\operatorname{Hess}Q_1$ 两块；未归一化指标统一平移。因此不能把这个原始指标脱离生成族选择，当成弦的绝对整数标号。

## 34.3 一张底图与一张略高的波纹图

取 $Q=S^1$，$f_0=0$，$f_1=A+\cos q$、$A>1$。没有辅助变量时，差函数就是 $A+\cos q$。两条弦分别在 $q=0,\pi$，作用量为 $A+1,A-1$，而底面的 Morse 指标分别是一和零。即使始终将两层图拉开，弦也并非处处出现：只有等斜率位置能让竖直流线从一图到另一图。加上不影响前沿的稳定化以后，作用量仍是这两个数，但差函数中可多出同样数目的负纤维方向。

## 习题

[查看本章题解](SOLUTIONS.md#第三十四章)

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 设两个 Legendrian 都是函数的喷流图 $j^1f_0,j^1f_1$。推导从前一图到后一图的正向弦条件，解释 $f_1-f_0$ 的负临界值意味着什么。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 对同一个生成族自身的差函数，证明同参数对角 $\{(q,\xi,\xi):(q,\xi)\in\Sigma_S\}$ 由零临界值的临界点组成。若 $\dim Q>0$，解释它不是一族孤立的 Morse 临界点。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 在 $f_0=0,f_1=3+\cos q$ 的例子中，将下层生成族加上 $+\xi^2/2$，上层加上 $-\eta^2/2$。求两条弦的作用量和稳定化后的原始指标。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 若某临界参数的两纤维 Hessian 分别为 $B_0=\operatorname{diag}(1,-2)$ 与 $B_1=\operatorname{diag}(-1,4,-5)$，且 $f_1-f_0$ 的底面 Morse 指标为二，求 $\mathcal D$ 的 Morse 指标。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 以下层 $j^1(-q)$、上层尖点生成族 $S_1(q,\xi)=\xi^3/3-q\xi$ 为例，找所有从下层到上层的正向弦，并直接对差函数算 Hessian 指标。

</div>
