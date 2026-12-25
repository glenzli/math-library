# 第一百九十四章 Landweber 差异早停的自适应误差证书

第193章用源条件得到了先验迭代预算，但其中的平滑阶 $\nu$ 与源常数 $M$ 一般未知。若已知或可靠估计数据噪声大小，可以采用差异原则：只要观测残差下降到噪声量级，就停止继续拟合。在固定步长 Landweber 方法中，这不仅是一条经验性准则，还可以在源条件下证明误差阶与先验选择相同，而停止规则本身不需要知道源条件参数。

## 194.1 观测残差及停止规则

沿用[第193章](193_landweber_spectral_filter_iterative_regularization.md)的精确模型 $b=Ax^\dagger$、带噪观测 $b^\delta=b+h$、$\|h\|_2\le\delta$，其中 $\delta>0$、$A\ne0$、$0<\omega\le1/\|A\|_2^2$。Landweber 序列由 $x_0^\delta=0$ 开始。令 $r_k^\delta=b^\delta-Ax_k^\delta$，由迭代式，

$$
r_{k+1}^\delta=(I-\omega AA^T)r_k^\delta,qquad
r_k^\delta=(I-\omega AA^T)^k b^\delta .
$$

矩阵 $I-\omega AA^T$ 的全部特征值位于 $[0,1]$，故观测残差范数单调不增。沿正奇异方向展开，非零谱方向系数随 $k\to\infty$ 衰减到0，而左零空间分量保持不变。因此对有限矩阵，

$$
\lim_{k\to\infty}\|r_k^\delta\|_2=\|P_{\ker A^T}h\|_2\le\delta .
$$

这里使用精确数据没有左零空间分量。取固定安全因子 $\tau>1$，定义停止步数

$$
k_\delta=\min\{k\ge0:\|r_k^\delta\|_2\le\tau\delta\}.
$$

极限严格小于 $\tau\delta$，所以有限停止步一定存在。若初始数据范数已经小于该门槛，则 $k_\delta=0$，直接返回0。若数据模型有未包括在 $\delta$ 内的不可拟合残差，极限可能超过阈值，有限停止保证就会被破坏。

## 194.2 停止步数的上界不需要实际知道源参数

设 $x^\dagger=(A^TA)^\nu w$、$\nu>0,\|w\|_2\le M$。记精确数据残差 $r_k^0=b-Ax_k^0$，其正奇异方向的系数为 $(1-\omega\sigma_i^2)^k\sigma_i^{2\nu+1}(v_i^T w)$。因此若记 $q=\nu+1/2>0$，则对 $k\ge1$，

$$
\|r_k^0\|_2\le M\left(\frac{q}{e k\omega}\right)^q .
$$

证明与第193.3节相同，只是数据残差相对解偏差额外多一个 $\sigma_i$ 因子，故指数从 $\nu$ 增加到 $\nu+1/2$。由于残差迭代算子的范数至多1，有

$$
\|r_k^\delta-r_k^0\|_2\le\delta .
$$

若 $M>0$，取

$$
k_* = \max\left(1,\left\lceil\frac{q}{e\omega}
\left(\frac{M}{(\tau-1)\delta}\right)^{1/q}\right\rceil\right),
$$

便有 $\|r_{k_*}^0\|_2\le(\tau-1)\delta$，从而 $\|r_{k_*}^\delta\|_2\le\tau\delta$，所以 $k_\delta\le k_* $。这是对实际差异停止步数的数学分析界，并非运行算法时要输入 $M$ 或 $\nu$。当 $M=0$，精确真解是0，$\|b^\delta\|\le\delta$，停止步为0，误差也为0。

## 194.3 从停止残差推断精确数据解偏差

若只用上节已知 $k_\delta$ 不太大，可以控制数据噪声的放大，却还无法证明没有过早停止（偏差可能过大）。因此需要一个把数据空间误差变成解空间误差的插值不等式。

**命题（谱幂插值）。** 设 $G=A^TA$，任意向量 $z$，令 $e_0=G^\nu z$、$\nu>0$，则

$$
\|e_0\|_2
\le\|Ae_0\|_2^{2\nu/(2\nu+1)}\|z\|_2^{1/(2\nu+1)}.
$$

**证明。** 设 $t_i\ge0$ 是 $G$ 的特征值，$z_i$ 为正交特征坐标，$a=2\nu/(2\nu+1)\in(0,1)$。逐坐标有

$$
t_i^{2\nu}|z_i|^2=(t_i^{2\nu+1}|z_i|^2)^a(|z_i|^2)^{1-a}.
$$

零谱点也满足恒等式。由 Hölder 不等式（共轭指数 $1/a$ 与 $1/(1-a)$）求和，

$$
\|e_0\|_2^2\le (\|Ae_0\|_2^2)^a(\|z\|_2^2)^{1-a}.
$$

两边开根即得结论。证毕。

对于精确数据偏差 $e_k^0=x_k^0-x^\dagger$，前章给 $e_k^0=-G^\nu(I-\omega G)^k w$，其中 $z=-(I-\omega G)^k w$ 满足 $\|z\|_2\le M$（$G$ 半正定且 $0\le I-\omega G\preceq I$）。在停止步 $k_\delta$，精确数据的残差不大于 $\|r_{k_\delta}^\delta\|_2+\delta\le(\tau+1)\delta$，于是

$$
\|x_{k_\delta}^0-x^\dagger\|_2
\le M^{1/(2\nu+1)}[(\tau+1)\delta]^{2\nu/(2\nu+1)} .
$$

这里甚至允许 $k_\delta=0$，不必将停止步人为调整成正整数。

## 194.4 自适应停止的总误差阶与认证边界

由第193章噪声放大界及刚得到的偏差界，停止后的总误差满足

$$
\|x_{k_\delta}^\delta-x^\dagger\|_2
\le M^{1/(2\nu+1)}[(\tau+1)\delta]^{2\nu/(2\nu+1)}
+\delta\sqrt{\omega k_*}.
$$

当 $M>0$、$\nu,\omega,\tau$ 固定而 $\delta\downarrow0$ 时，上节的 $k_*$ 至多是 $1+\frac{q}{e\omega}(M/((\tau-1)\delta))^{1/q}$，所以第二项为 $O(\delta^{1-1/(2q)})=O(\delta^{2\nu/(2\nu+1)})$；第一项也是相同的噪声阶。因此差异原则达到了前章先验早停所给的统一收敛阶，而且算法只需要数据噪声上界与安全因子。

注意有限步停止、误差阶与当前浮点结果的认证仍是不同陈述。真实噪声界必须覆盖数据模型中未拟合的扰动，实际迭代及残差计算误差也要被计入。若 $\tau=1$，有限停止可能失效：例如 $A=\operatorname{diag}(1/2,0)$、$b=(1,0)^T$、$h=(0,\delta)^T$、$\omega=1$，则 $r_k^\delta=((3/4)^k,\delta)^T$，每个有限 $k$ 的范数严格大于 $\delta$，尽管极限恰为 $\delta$。正的安全余量是存在有限停止步的简单充分条件，不应省去。

在浮点实现中，若只有残差范数的认证区间，可以在上端不超过 $\tau\delta$ 时宣布已达到差异阈值；若区间与阈值重叠，须提高计算精度或报告尚未认证。以上速率证明针对精确迭代的首次停止步；若因舍入等原因延后很多步才认证，必须对实际执行的迭代次数及误差重新预算，不能直接沿用 $k_\delta\le k_*$ 假设。

## 习题

<div data-mb-exercise="ch194-ex01">

对 $\nu=1/2$，不使用一般 Hölder 指数公式，直接用 Cauchy–Schwarz 证明第194.3节的谱幂插值不等式。

</div>

<div data-mb-exercise="ch194-ex02">

取 $A=\operatorname{diag}(1,1/2)$、$b=(1,1/2)^T$、$h=(0,0.1)^T$、$\omega=1$、$\tau=2,\delta=0.1$。求首次差异停止的具体步数、恢复向量与实际真解误差。

</div>

<div data-mb-exercise="ch194-ex03">

验证第194.4节 $\tau=1$ 的反例，并说明 $\tau>1$ 时同一例子如何重新保证有限停止。

</div>

<div data-mb-exercise="ch194-ex04">

设 $\nu=1/2,M=1,\delta=0.01,\tau=2,\omega=1/2$ 且步长假设成立，计算第194.2节停止步数的充分上界以及第194.4节的总误差上界。

</div>

<div data-mb-exercise="ch194-ex05">

若实际噪声在 $\ker A^T$ 中的范数是 $\eta>0$，但误将噪声上界设为 $\delta'$ 并取 $\tau>1$，且 $\tau\delta'<\eta$，证明差异规则不可能在任何有限步停止。说明这是否表示迭代本身的正规方程残差一定不趋零。

</div>

[本章习题解答](SOLUTIONS.md#第一百九十四章)
