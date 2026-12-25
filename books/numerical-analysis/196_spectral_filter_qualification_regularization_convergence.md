# 第一百九十六章 统一的谱滤波条件与不假定源阶的正则化收敛

截断 SVD、Tikhonov、Landweber 和迭代 Tikhonov 看似是不同的算法，它们在奇异坐标里实际上都用某种标量滤波来取代发散的倒数。基于这些方法的共同谱结构，可以分别讨论无源条件的收敛性、噪声稳定性和可利用的源阶。这既解释了此前误差公式的共同形态，也避免把较高的源阶误认为每一种正则化算法都自动具有更快的速度。

## 196.1 把所有方法写成同一个滤波形式

为了同时覆盖有限谱和趋向零的无穷谱，考虑正奇异模态的对角模型：设 $0<t_i\le T$，其中 $t_i=\sigma_i^2$、$T<\infty$。输入和输出分别以标准正交奇异方向坐标表示；允许有限或可数无限多个正模态。在无限情形取平方可和坐标向量，算子 $A$ 在相应坐标乘 $\sqrt{t_i}$。若另有左右零空间，真解选取右零空间正交的最小范数解，数据左零空间分量不进入重建。

考虑带正参数 $\alpha$ 的滤波函数 $g_\alpha(t)$，对观测数据的正模态坐标 $b_i^\delta$ 定义估计

$$
(x_\alpha^\delta)_i=\sqrt{t_i}\,g_\alpha(t_i)b_i^\delta,
\qquad r_\alpha(t)=1-tg_\alpha(t).
$$

$r_\alpha$ 称为残余函数。若数据无噪且 $b_i=\sqrt{t_i}x_i^\dagger$，则 $(x_\alpha^0-x^\dagger)_i=-r_\alpha(t_i)x_i^\dagger$。噪声在模态上的增益为 $\sqrt{t_i}|g_\alpha(t_i)|$。假设对每个 $\alpha>0$，这些增益有有限统一上界 $\Gamma_\alpha$，则估计算子在平方可和序列上有界，合法定义了带噪估计，并且

$$
\|x_\alpha^\delta-x_\alpha^0\|\le\Gamma_\alpha\delta
$$

（$\|b^\delta-b\|\le\delta$）。这是各个方法噪声界的统一来源。

## 196.2 不知道真实源阶时仍可证明收敛

设残余函数满足：存在 $C<\infty$，使所有所讨论参数 $\alpha$ 与所有正谱点 $t_i$ 上 $|r_\alpha(t_i)|\le C$；且对每个固定 $t_i>0$，$\alpha\to0$ 时 $r_\alpha(t_i)\to0$。若参数沿离散序列取值（例如 Landweber 的 $1/(\omega k)$），所有极限仅沿允许参数序列解释。

**定理（强收敛的滤波条件）。** 对任意平方可和真解 $x^\dagger$（无源阶假设），只要 $\alpha(\delta)\to0$ 且 $\Gamma_{\alpha(\delta)}\delta\to0$，则当 $\delta\downarrow0$，$\|x_{\alpha(\delta)}^\delta-x^\dagger\|\to0$，且对所有噪声范数不超过 $\delta$ 的数据统一成立。

**证明。** 先考虑无噪偏差。其平方等于 $\sum_i|r_\alpha(t_i)|^2|x_i^\dagger|^2$。若谱模态可数无限，由平方可和性，对任意 $\epsilon>0$ 可选有限的前 $n$ 项使其余偏差平方的上界 $C^2\sum_{i>n}|x_i^\dagger|^2<\epsilon^2/2$；对固定的前 $n$ 项，逐点收敛让其偏差平方和最终不超过 $\epsilon^2/2$。若模态有限，直接使用后一步即可。故无噪偏差趋0，再加入统一数据误差界 $\Gamma_\alpha\delta$ 得结论。证毕。

这里控制的是在所述对角模型中的强收敛，不需要真解属于某个源条件集合。故即使不存在已知多项式收敛速度，也能保证参数随噪声收紧时恢复固定的真实最小范数解。条件 $\alpha\to0$ 不足以替代对噪声因子的控制。例如取 $\sigma_j=1/j$、$t_j=1/j^2$ 的无穷对角模型，真解为0。令噪声 $h^{(j)}=(1/j)e_j$、$\delta_j=1/j$，采用截断 SVD 且平方阈值 $\alpha_j=1/j^2$（恰在阈值的方向保留）。则输出是 $e_j$，范数始终为1。虽然参数与噪声都趋零，噪声放大 $\delta_j/\sqrt{\alpha_j}=1$ 却不趋零，故不存在强收敛保证。

## 196.3 源阶资格及误差速度

源条件 $x^\dagger_i=t_i^\nu w_i$、$\|w\|\le M$（$\nu>0$）给无噪偏差

$$
\|x_\alpha^0-x^\dagger\|
\le M\sup_{0<t\le T}t^\nu|r_\alpha(t)|.
$$

若存在与 $\alpha$ 无关的常数 $C_\nu$，使

$$
\sup_{0<t\le T}t^\nu|r_\alpha(t)|\le C_\nu\alpha^\nu ,
$$

称该滤波满足源阶 $\nu$ 的估计（谱滤波理论中称为具有该阶的资格，qualification）。这是对整个正谱区间的要求，非针对某个特定真解的拟合结果。若还能认证 $\Gamma_\alpha\le C_0\alpha^{-1/2}$，则对给定源阶的统一误差上界为

$$
\|x_\alpha^\delta-x^\dagger\|\le M C_\nu\alpha^\nu+C_0\delta\alpha^{-1/2}.
$$

因此当 $M,\delta>0$，选 $\alpha=(\delta/M)^{2/(2\nu+1)}$（在可连续选参的情形），给出 $(C_\nu+C_0) M^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}$ 的界。对离散允许参数只要能选到与此尺度相差固定倍数的值，亦有同一指数的保证。这个选择明确依赖已知源阶和常数；无源阶的收敛定理只要求噪声放大趋零，并不许诺这个具体速率。

## 196.4 几种已知滤波方法的资格比较

在统一参数 $\alpha$ 下，前面章节的几种方法具有如下残余函数及增益上界。

- 普通 Tikhonov（第190章的 $\lambda^2=\alpha$）：$r_\alpha(t)=\alpha/(t+\alpha)$，噪声增益至多 $1/(2\sqrt\alpha)$，满足 $0<\nu\le1$ 的源阶估计。
- 固定 $k$ 次迭代 Tikhonov（第195章）：$r_\alpha(t)=(\alpha/(t+\alpha))^k$，噪声增益至多 $\sqrt{k/\alpha}$，满足 $0<\nu\le k$ 的源阶估计。
- 截断 SVD（第191章，平方阈值 $\alpha$）：$r_\alpha(t)=1$ 当 $0<t<\alpha$，其余为0；噪声增益至多 $1/\sqrt\alpha$，且任意 $\nu>0$ 都有 $t^\nu|r_\alpha(t)|\le\alpha^\nu$。
- Landweber（第193章，$\alpha=1/(k\omega)$、$k\ge1$，$0<\omega\le1/T$）：$r_\alpha(t)=(1-\omega t)^k$，噪声增益至多 $\sqrt{k\omega}=1/\sqrt\alpha$，任意 $\nu>0$ 均有 $t^\nu|r_\alpha(t)|\le(\nu/e)^\nu\alpha^\nu$。

这些结论都可由之前的标量滤波估计核对；例如对普通 Tikhonov 取 $z=t/\alpha$，$t^\nu r_\alpha(t)=\alpha^\nu z^\nu/(1+z)$ 当 $0<\nu\le1$ 有统一上界，而任一固定 $t_0>0$ 上的残余因子渐近于 $\alpha/t_0$，说明更高源阶的这一不等式不可能有参数无关常数。迭代 Tikhonov 的同类上限升到 $k$ 阶。无源条件的收敛证明对这些方法仍都适用，因为其残余函数至多为1并且在每个固定正谱点逐点趋零。

具有更高源阶资格并不自动使一个方法在各种问题中计算成本最低：截断 SVD 可能要求准确的谱分解，Landweber 要进行越来越多次矩阵向量积，迭代 Tikhonov 则需要求解多个移位线性系统。资格比较解决的是在给定信号平滑性与噪声限度时，数值重建能够获得何种统一谱误差阶，而完整计算效率还需独立的实现与误差预算。

## 习题

<div data-mb-exercise="ch196-ex01">

对普通 Tikhonov 的残余函数证明 $\nu=1/2$ 的源阶估计，求最优的连续正谱区间统一常数（允许该区间包含 $t=\alpha$），并核对其噪声放大常数。

</div>

<div data-mb-exercise="ch196-ex02">

对平方阈值为 $\alpha$ 的截断 SVD，写出 $g_\alpha(t),r_\alpha(t)$，核对任意 $\nu>0$ 的资格不等式与统一噪声增益。说明为什么整组相同谱点在阈值处必须用同一选择规则。

</div>

<div data-mb-exercise="ch196-ex03">

对 $\ell^2$ 对角模型 $\sigma_j=1/j$、真解0，令 $\delta_j=1/j$、平方阈值 $\alpha_j=\delta_j^2$、噪声沿第 $j$ 模态且范数为 $\delta_j$。直接核对截断重建的范数，并说明违反了第196.2节哪个条件。

</div>

<div data-mb-exercise="ch196-ex04">

若某滤波满足源阶 $\nu=2$ 的估计与统一噪声界 $C_0/\sqrt\alpha$，源常数 $M>0$ 已知，求平衡参数和相应误差指数。若 $\delta\downarrow0$ 且 $M$ 固定，检查该参数是否同时满足第196.2节的无源强收敛条件中的两个参数要求。

</div>

<div data-mb-exercise="ch196-ex05">

在 $\sigma_i=1/i$ 的对角模型取平方可和真解 $x_i^\dagger=1/i$，无噪声数据 $b=Ax^\dagger$，用平方阈值 $\alpha>0$ 的截断 SVD 重建。求截断偏差平方的尾和并证明无源条件的强收敛（不预先声明真解有何源阶）。若再有噪声范数 $\delta$，给一种保证强收敛的参数选择。

</div>

[本章习题解答](SOLUTIONS.md#第一百九十六章)
