# 第二十八章　一个量子比特弛豫后，系统和环境究竟谁保留了更多信息

一个两能级系统原来可能处在基态与激发态的叠加里，自发弛豫使它有机会失去那一份激发。只看系统，它像是无缘无故地少了一部分信息；把环境也纳入，过程却可以写成等距演化，丢掉的是看不到的那一路。这里有一个可以精确回答的问题：只给系统输出，能不能用同一种后处理重建环境的边缘态？反过来只给环境，又能不能重建系统的边缘态？在零温的振幅阻尼模型里，这两种可能性恰好在一半衰减的位置交换。

## 28.1　同一个等距变换，两边各取迹

把输入、系统输出、环境输出都取为两维，分别记 $A,B,E$。在基态 $|0\rangle$、激发态 $|1\rangle$ 的基底，以 $\gamma\in[0,1]$ 为激发损失概率，定义等距嵌入
$$
 V_\gamma|0\rangle=|0_B0_E\rangle,\qquad
 V_\gamma|1\rangle=\sqrt{1-\gamma}|1_B0_E\rangle
                     +\sqrt{\gamma}|0_B1_E\rangle .
 \tag{28.1}
$$
两个像向量单位而正交，所以 $V_\gamma^\dagger V_\gamma=\mathsf I_A$。环境只记录一个可能接到激发的模式，没有额外输入热激发。偏迹到系统 $B$ 给
$$
 \mathcal A_\gamma\!\begin{pmatrix}a&b\\c&d\end{pmatrix}
   =\begin{pmatrix}
      a+\gamma d & \sqrt{1-\gamma}\,b\\
      \sqrt{1-\gamma}\,c &(1-\gamma)d
     \end{pmatrix}.
 \tag{28.2}
$$
因此激发占据乘 $1-\gamma$，相干振幅乘 $\sqrt{1-\gamma}$。对相同等距嵌入偏迹到环境 $E$，则有
$$
 \mathcal A_\gamma^c(\rho)=\mathcal A_{1-\gamma}(\rho)
 \tag{28.3}
$$
（识别 $B,E$ 的两组基底）。直接看 (28.1) 即可核对：输入的激发留在 $E$ 的概率为 $\gamma$，而两条导致相干项的路径在未观测的 $B$ 上都必须有同一个 $|0_B\rangle$，相干因子就是 $\sqrt\gamma$。互补的边缘态不是与系统互相独立的一份新输入。

## 28.2　前后两次弛豫，用生存概率来记账

由 (28.2) 逐项比较，衰减参数 $r,s\in[0,1]$ 满足
$$
 \mathcal A_r\circ \mathcal A_s
   =\mathcal A_{1-(1-r)(1-s)}.
 \tag{28.4}
$$
更好记的是激发生存概率的乘法：两次过程的生存率是 $(1-r)(1-s)$；相干振幅同时乘两者的平方根。这是一条通道的等式，对任意输入矩阵成立，不只是对角占据的等式。特例 $r(t)=1-e^{-\kappa t}$、$\kappa>0$ 组成连续时间半群。一步衰减能模拟更大的衰减，但不能靠另一条同类通道把它反过来消除。

## 28.3　哪一路可以再衰减，哪一路不能

对给定通道 $\mathcal N:A\to B$ 和互补通道 $\mathcal N^c:A\to E$，若存在完全正、保迹的映射 $\mathcal D:B\to E$ 使 $\mathcal N^c=\mathcal D\circ\mathcal N$，称 $\mathcal N$ **可降级**（degradable）。反之，若存在 $\mathcal D':E\to B$ 使 $\mathcal N=\mathcal D'\circ\mathcal N^c$，称 $\mathcal N$ **反可降级**（antidegradable）。定义比较的是对所有输入统一适用的边缘态后处理，并不要求重建联合 $BE$ 的全部关联。

**定理 28.1（振幅阻尼的降级阈值）。** $\mathcal A_\gamma$ 可降级当且仅当 $\gamma\le1/2$，反可降级当且仅当 $\gamma\ge1/2$。两种性质只有在 $\gamma=1/2$ 同时成立。

**证明。** 若 $\gamma\le1/2$，令 $r=(1-2\gamma)/(1-\gamma)\in[0,1]$。于是 $(1-r)(1-\gamma)=\gamma$，根据 (28.4) 就有 $\mathcal A_r\circ\mathcal A_\gamma=\mathcal A_{1-\gamma}$，给出从 $B$ 到 $E$ 的后处理。若 $\gamma\ge1/2$，令 $r'=(2\gamma-1)/\gamma\in[0,1]$，同理从 $E$ 衰减到 $B$。

必要性只需输入正交基态 $|0\rangle\langle0|$、$|1\rangle\langle1|$。它们在 $B$ 的输出迹距离 $\tfrac12\|\sigma_0-\sigma_1\|_1$ 为 $1-\gamma$，在 $E$ 为 $\gamma$。完全正保迹映射不能增大迹距离；若 $B$ 能模拟 $E$，必须有 $\gamma\le1-\gamma$，若 $E$ 能模拟 $B$，必须有 $1-\gamma\le\gamma$。这也排除了用任何其他类型的通道越过该阈值。$\square$

在 $\gamma=1/2$，两边对每一个输入具有相同边缘态，却不是把任意量子态完美复制了两份：激发态在 (28.1) 中变成单激发的纠缠态，两个边缘态都不是原纯态。另一方面，$\gamma=0$ 时系统原样保留，环境固定；$\gamma=1$ 时正好相反。这两种极端和中间的阈值，为下一章的容量计算提供了检查。具体的物理应用及该通道的容量可对照 [Giovannetti 与 Fazio](https://doi.org/10.1103/PhysRevA.71.032314)。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　投影到两个环境结果。** 从 (28.1) 读出系统通道的两个 Kraus 算子，并验证完备关系以及矩阵式 (28.2)。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　两次弛豫并不把衰减率直接相加。** 取 $\gamma(t)=1-e^{-\kappa t}$，用矩阵式验证半群性质，给出激发占据及相干项随时间的指数。若 $\kappa>0$，唯一长期不动的密度算子是哪一个？

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　线性可逆不等于物理可逆。** 对 $0<\gamma<1$，证明 $\mathcal A_\gamma$ 在线性空间的意义下有逆；用一个具体的输入状态说明该逆不是正映射。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　用相位区别也能看到一半阈值。** 取输入 $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$ 和 $|-\rangle=(|0\rangle-|1\rangle)/\sqrt2$，分别求在 $B$ 和 $E$ 的输出迹距离。若 $\gamma=1/5$，从 $B$ 模拟 $E$ 的振幅阻尼参数是多少？

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　相同的边缘态不是两份相同的纯态。** 取 $\gamma=1/2$、输入 $|1\rangle$。写出 $BE$ 的纯态、两个边缘态及其 von Neumann 熵（以二为底）。比较此时两边激发测量结果的联合分布与独立抽样。

</div>

[查看习题解答](SOLUTIONS.md#第二十八章)
