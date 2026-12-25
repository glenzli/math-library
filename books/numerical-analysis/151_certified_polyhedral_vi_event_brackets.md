# 第一百五十一章 用线性求解残差括住片区事件

续算到下一条边界，本来只需要比较几个“剩余距离除以前进速度”。但两条边界若几乎同时到达，一个很小的线性求解误差就可能交换次序。直接解出较小的时间是一个估计，不是一张证书。还可能出现另一种误判：某个仿射分支的线性方程已经求得很准，却没有证明该分支在那一点生效。这里把这两种误差分开处理，先判定一个片区是否适用，再用含误差的分子和分母给每个事件加上可靠的时间括区。

## 151.1 线性分支可以算准，但也可能完全没用上

沿用[第150章](150_affine_vi_piecewise_affine_parameter_path.md)的设定：$C\subseteq\mathbb R^n$ 是非空闭凸多面体，$F(x)=Ax+b$ 为仿射场，$(A+A^T)/2\succeq mI$、$\|A\|\le L$、$0<m\le L$，尺度 $a>0$。法映射 $\Phi_a$ 在闭片区 $Q_i$ 上的表达式是 $G_i z+\ell_i$，并且 $G_i$ 可逆。固定一个片区写成 $Q_i=\{z:g_j^Tz\le c_j,\ j=1,\ldots,J\}$。若有零约束行，由片区非空可知该行恒成立，可以删除。

对任何右端 $\beta$，先定义只属于这一分支的逆像

$$
\zeta_i(\beta)=G_i^{-1}(a\beta-\ell_i).
$$

这一定义在全空间良定，即使 $\zeta_i(\beta)\notin Q_i$。它在片区中当且仅当真实的 $z(\beta)$ 在片区中：若 $\zeta_i(\beta)\in Q_i$，仿射公式变成实际法映射，故唯一性给 $z(\beta)=\zeta_i(\beta)$；反之若 $z(\beta)\in Q_i$，则该点满足分支线性系统，所以等于 $\zeta_i(\beta)$。

**命题（可保证的片区归属）。** 设 $\widetilde z$ 为分支线性系统的近似解，已知 $\|G_i\widetilde z+\ell_i-a\beta\|\le e$。定义 $\widetilde s_j=c_j-g_j^T\widetilde z$、$\delta_j=\|g_j\|K_a e$，其中 $K_a$ 为[第148章](148_polyhedral_normal_map_newton_finite_termination.md)的统一逆界。那么：
- 若对每个 $j$ 有 $\widetilde s_j-\delta_j\ge0$，则真实解在 $Q_i$；
- 若存在 $j$ 使 $\widetilde s_j+\delta_j<0$，则真实解不在 $Q_i$。

**证明。** 减去分支的精确方程可得 $\|\widetilde z-\zeta_i(\beta)\|\le K_a e$。因此真实分支松弛量 $c_j-g_j^T\zeta_i(\beta)$ 在闭区间 $[\widetilde s_j-\delta_j,\widetilde s_j+\delta_j]$ 中。分别用所有下界非负与有一个上界严格负，再用上面的等价关系。证毕。

两个判据都可能不适用。第二个判据不能把严格负替换为非正，因为零也属于闭片区。沿仿射的参数线，若两个端点都通过第一个判据，则所有中间时刻都在同一片区：$\zeta_i(\beta)$ 关于 $\beta$ 仿射，故中间分支点恰在这两个端点之间，而 $Q_i$ 是凸集。这个推导只认证这一段的片区归属，不要求端点近似解本身都可行。

## 151.2 把斜率的不确定性也计入过界时间

现在令 $\beta(t_0+u)=\beta_0+u d$，$u\ge0$。已由上节或其他精确证据确认 $z(\beta_0)$ 在 $Q_i$ 中。以 $\zeta_0=\zeta_i(\beta_0)$、$h_i=G_i^{-1}a d$ 表示该片区的精确初值和仿射斜率。对第 $j$ 条不等式，定义

$$
s_j=c_j-g_j^T\zeta_0\ge0,\qquad p_j=g_j^T h_i .
$$

沿分支逆像，松弛量是 $s_j-u p_j$。若 $p_j\le0$，此约束没有有限退出时间；若 $p_j>0$，在 $u=s_j/p_j$ 处到达边界，再往前违反约束。故将每条约束的上限记为 $\tau_j\in[0,+\infty]$，相应地有 $\tau_j=+\infty$ 或 $s_j/p_j$。允许 $\tau_j=0$，这表示刚好在边界而所选分支立即失效；当第150章的前向选择通过精确检查时，不会选到这种分支。

实际计算只给 $\widetilde z_0,\widetilde h$，但有两条线性系统残差上界：

$$
\|G_i\widetilde z_0+\ell_i-a\beta_0\|\le e_0,\qquad
\|G_i\widetilde h-ad\|\le e_1 .
$$

于是 $s_j$ 落在 $[\underline s_j,\overline s_j]$，$p_j$ 落在 $[\underline p_j,\overline p_j]$，其中松弛量区间以 $c_j-g_j^T\widetilde z_0$ 为中心，加减 $\|g_j\|K_a e_0$；斜率区间以 $g_j^T\widetilde h$ 为中心，加减 $\|g_j\|K_a e_1$。可将 $\underline s_j$ 与0取最大值，因为初值的片区条件已经确认；若尚未确认，不可用这一步替代初值验收。

**定理（事件括区）。** 在上述初值和残差条件下，令

$$
\begin{aligned}
\ell_j &=
\begin{cases}
\underline s_j/\overline p_j,&\overline p_j>0,\\
+\infty,&\overline p_j\le0,
\end{cases}\\
u_j &=
\begin{cases}
\overline s_j/\underline p_j,&\underline p_j>0,\\
+\infty,&\underline p_j\le0 .
\end{cases}
\end{aligned}
$$

则 $\ell_j\le\tau_j\le u_j$，片区的前向步长上限 $\tau=\min_j\tau_j$ 满足 $\min_j\ell_j\le\tau\le\min_j u_j$。若无约束行，三个最小值都按 $+\infty$ 解释。若某条约束 $j$ 的有限 $u_j$ 严格小于所有其他 $\ell_k$，可认证它是这一分支上唯一最早达到退出上限的约束。

**证明。** 若 $\overline p_j\le0$，则真 $p_j\le0$，没有退出时间，因而 $\ell_j=\tau_j=+\infty$。其他情形若 $p_j>0$，有 $0\le\underline s_j\le s_j$ 且 $0<p_j\le\overline p_j$，故 $s_j/p_j\ge\underline s_j/\overline p_j$；若 $p_j\le0$，该有限下界也不超过 $+\infty$。对有限上界，$\underline p_j>0$ 保证真分母为正，放大分子并缩小分母得到 $s_j/p_j\le u_j$。其他情形上界是 $+\infty$，始终成立。两侧逐项取最小值得整体括区；如果 $u_j<\ell_k$，则 $\tau_j\le u_j<\ell_k\le\tau_k$。证毕。

若两个时间括区重叠，残差证书可能没分出次序，重叠不意味着真事件同时发生。若要用有限精度执行这些比较，应使用保证外包的残差范数、松弛量、斜率及商的上下界；对无证书的浮点近似值，精确算术的结论不能直接套用。

## 151.3 看似并列和确实可分的两个实验

取 $C=\{z:z_1\le1,z_2\le1\}$，$F(x)=x$，$a=1$，则 $\Phi_1(z)=z$，所以 $Q_i=C$ 可以作为投影恒等的一个闭片区。用 $m=L=1$ 得 $q_a=0,K_a=1$。若 $z_0=0$ 已精确知道，两条约束初始松弛量都是1。先假定近似斜率为 $(1,1)^T$，线性误差范数的上界为 $1/1000$。两个斜率区间都从 $999/1000$ 到 $1001/1000$，故时间括区均为

$$
[1000/1001,1000/999].
$$

仅凭这些区间无法排序：真实斜率 $(1,1001/1000)^T$、$(1,999/1000)^T$ 都符合误差界，前一种第二条更早，后一种第一条更早。真斜率也可能就是 $(1,1)^T$，于是并列发生。这里比较的是给定精度的证书；若能精确算出斜率，当然可以直接判定。

改为近似斜率 $(1,101/100)^T$，误差上界不变。第二个时间括区是 $[1000/1011,1000/1009]$，其上界小于第一个时间的下界 $1000/1001$，不必再细化线性系统就能认证第二条最早。此结论只是关于固定仿射片区的退出；离开后的速度仍要由新片区或临界锥计算。

## 习题

<div data-mb-exercise="ch151-ex01">

将某条约束 $g_j^Tz\le c_j$ 两边乘同一个正数，证明片区验收判据和对应时间括区不变。若约束行是零，为什么在非空片区可删去？

</div>

<div data-mb-exercise="ch151-ex02">

取 $C=[0,\infty)$、$F(x)=2x$、$a=1$，只试正半轴分支。对 $\beta=1/50$ 和近似值 $\widetilde z=-1/1000$，用统一逆界计算松弛量区间并检查真实分支归属。再取 $\beta=-1/50,\widetilde z=-1/100$；此时分支线性残差为零，实际法映射残差是否也为零？

</div>

<div data-mb-exercise="ch151-ex03">

三条约束的松弛量区间分别为 $[19/10,21/10]$、$[29/10,31/10]$、$[1,2]$，斜率区间分别为 $[9/10,11/10]$、$[19/10,21/10]$、$[-1,0]$。给出每条的时间括区、整体括区以及可认证的最早事件。

</div>

<div data-mb-exercise="ch151-ex04">

已知某约束初始松弛量精确为0，而斜率只知在 $[-\delta,\delta]$，其中 $\delta>0$。计算它的时间括区，并构造同一个一维片区、两种可允许斜率分别实现退出时间0和 $+\infty$。解释为何“分母接近0，所以事件很远”在此不可靠。

</div>

<div data-mb-exercise="ch151-ex05">

想对某一行 $g_j^Tz\le c_j$ 获得较紧的松弛量界。用一个近似转置解 $\widetilde w$ 代替 $w=G_i^{-T}g_j$，从分支的实际残差向量 $r=G_i\widetilde z+\ell_i-a\beta$ 推导带中心修正的松弛量区间。对 $G_i=\operatorname{diag}(6,1)$、$g_j=(1,0)^T$、$\widetilde w=(1/6,0)^T$、$r=(3/5,4)^T$ 写出中心修正量。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十一章)
