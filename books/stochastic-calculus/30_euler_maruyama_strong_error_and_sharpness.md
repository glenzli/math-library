# 第三十章　随机欧拉法怎样沿同一条布朗路径逼近

模拟一条带噪声的轨迹，并不只是要在最后得到看起来差不多的直方图。若两条轨迹面对的是同一阵外界扰动，我们还可能需要知道它们每一时刻差多少。这要求数值解和真实解用同一条布朗运动驱动。欧拉法在每个小时间段把系数固定在起点，本章要算清这个省略造成的误差：漂移积分要对时间累计，布朗积分要按平方累积，得到的步长指数也因此不同。

## 30.1 从网格递推到一条可比较的随机路径

设 $W$ 为 $m$ 维标准布朗运动，$X$ 是从确定的 $x_0\in\mathbb R^d$ 出发的 Itô 方程
$$
dX_t=b(X_t)dt+\sigma(X_t)dW_t.
$$
向量用欧氏范数，矩阵用 Frobenius 范数。$b,\sigma$ 全局 Lipschitz，因而也具有线性增长；[第九章](09_lipschitz_stochastic_differential_equations.md)给出唯一强解。固定时间终点 $T$，网格 $t_k=kh$、$h=T/N$。定义 Euler–Maruyama 递推
$$
Y_{k+1}=Y_k+b(Y_k)h+\sigma(Y_k)(W_{t_{k+1}}-W_{t_k}),\qquad Y_0=x_0.
$$
对 $s\in[t_k,t_{k+1})$，令 $\eta(s)=t_k$，并以
$$
\widetilde Y_t=x_0+\int_0^t b(\widetilde Y_{\eta(s)})ds+
                       \int_0^t\sigma(\widetilde Y_{\eta(s)})dW_s
$$
作连续插值；网格上与 $Y_k$ 一致。在一个时间段内部，这条插值借用原布朗运动的细节，不是在说模拟者只靠网格增量就能重建这些中间值。它是用于对照真实强解的一条连续路径。

## 30.2 每段的位移怎样累计成全程误差

**定理 30.1（全局强半阶）。** 有与 $h$ 无关的常数 $C_T$，使
$$
\mathbb E\sup_{0\le t\le T}|X_t-\widetilde Y_t|^2\le C_T h.
$$
因此全程最大误差的均方根至多为 $C_T^{1/2}h^{1/2}$。

**证明。** 先估二阶矩。对漂移积分用时间 Cauchy–Schwarz，对随机积分用 $L^2$ 的 Doob 最大不等式和 Itô 等距，再用线性增长，得
$$
\mathbb E\sup_{u\le t}|\widetilde Y_u|^2
  \le C_T(1+|x_0|^2)+C_T\int_0^t
       \mathbb E\sup_{v\le s}|\widetilde Y_v|^2\,ds .
$$
这里每个步点值有有限二阶矩可由递推先归纳，故积分估计合法。Gronwall 给与步长无关的上界。对任意 $s$，段内位移是该段的固定漂移与固定系数布朗增量，条件二阶矩不超过常数乘 $[(s-\eta(s))^2+(s-\eta(s))](1+|\widetilde Y_{\eta(s)}|^2)$。故 $\mathbb E|\widetilde Y_s-\widetilde Y_{\eta(s)}|^2\le C_T h$。

把两条路径的积分式相减，再用同一对最大估计与 Lipschitz 条件。若 $E(t)=\mathbb E\sup_{u\le t}|X_u-\widetilde Y_u|^2$，三角不等式的平方形式给
$$
E(t)\le C_T\int_0^t E(s)\,ds
      +C_T\int_0^t\mathbb E|\widetilde Y_s-\widetilde Y_{\eta(s)}|^2ds .
$$
第二项至多 $C_T h$，再用 Gronwall 即得。若用彼此独立的两个布朗驱动，误差积分不能写成同一个驱动下系数之差，以上推理不成立。 $\square$

## 30.3 有的全局 Lipschitz 方程真的只到半阶

**命题 30.2（简单的终点锐例）。** 一维布朗运动同时驱动两个坐标，初始均为零：
$$
dX^{(1)}_t=dW_t,\qquad dX^{(2)}_t=X^{(1)}_t\,dW_t.
$$
Euler–Maruyama 第一坐标在网格上精确，但第二坐标的终点均方误差恰为 $Th/2$。

**证明。** 真实第一坐标是 $W_t$，第二坐标由 Itô 公式得 $X^{(2)}_T=(W_T^2-T)/2$。欧拉第二坐标按左端点求和，利用
$W_{t_{k+1}}^2-W_{t_k}^2=2W_{t_k}\Delta W_k+(\Delta W_k)^2$，
得误差
$$
X^{(2)}_T-Y_N^{(2)}=\frac12\sum_{k=0}^{N-1}[(\Delta W_k)^2-h].
$$
各项独立、中心化，括号方差 $2h^2$，合计方差 $N h^2/2=Th/2$。系数 $\sigma(x_1,x_2)=(1,x_1)^\top$ 全局 Lipschitz，故这个例子确实属于定理的模型类。 $\square$

这个下界只针对欧拉递推：上式的缺项完全由当前布朗增量算得，因此可以补回去。下一章研究这种修正，另给一个真正无法只看网格增量就修复的例子。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 对 $dX=dW,X_0=0$，证明同驱动的欧拉插值路径精确。若真实解和数值方案各用独立布朗运动，终点均方误差是多少？

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 一维稳定线性方程 $dX_t=-aX_tdt+\sigma dW_t$，$a>0,\sigma$ 常数。写出真实终点与欧拉终点的核，并证明它的终点均方误差是 $O(h^2)$。无需算首项常数。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 对命题 30.2 的例子，用误差的精确分布证明达到给定终点均方根容差 $\delta>0$ 需要多少步。若把均方根误差减半，步数需怎样变？

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 改用任意确定非均匀网格，各段长度为 $h_k$，最大段长 $h_*=\max h_k$。说明定理 30.1 仍可将右端写成 $C_T h_*$；在命题 30.2 的例子上给出更精确的终点均方误差，并说明总步数固定时哪种分配最好。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 一维情形中，若真实终点在固定阈值 $c$ 附近有有界的密度，证明 $\Pr(X_T>c)$ 与 $\Pr(\widetilde Y_T>c)$ 的差可用 $O(h^{1/3})$ 控制。为什么不能直接套 Lipschitz 测试函数的误差估计？

</div>
