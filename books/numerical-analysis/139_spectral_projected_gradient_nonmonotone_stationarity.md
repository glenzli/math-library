# 第一百三十九章 带非单调参考的谱投影梯度与可行驻点证书

第137–138章讨论无约束非单调梯度搜索。若变量受闭凸集合约束，原梯度不一定在极小点为零；需要用投影梯度替代，并保证每次试探始终可行。本章将谱梯度步长与平均参考非单调线搜索结合，证明投影映射对尺度的单调关系、全梯度映射收敛和非凸复杂度，以及一个关于投影点法锥残差的实际证书。

## 139.1 投影方向与驻点刻画

设 $C\subset\mathbb R^d$ 为非空闭凸集，$f:\mathbb R^d\to\mathbb R$ 连续可微且梯度全局 $L$-Lipschitz（$L>0$），$f_{\inf}=\inf_{x\in C}f(x)>-\infty$。从 $x\in C$ 出发，记 $g=\nabla f(x)$，给定谱尺度 $a>0$，定义投影点、方向和梯度映射：

$$
y_a=P_C(x-ag),\qquad d_a=y_a-x,\qquad
\mathcal G_a(x)=\frac{x-y_a}{a}=-d_a/a.
$$

由 Euclidean 投影的变分刻画 $x-ag-y_a\in N_C(y_a)$，取试探点 $x\in C$ 得

$$
(-d_a-ag)^T(-d_a)\le0,\qquad
\boxed{g^T d_a\le-\|d_a\|^2/a.}
$$

因此非零投影方向是真下降方向。由于 $C$ 凸，对 $\tau\in[0,1]$，线搜索候选 $x+\tau d_a$ 都在 $C$ 中。若 $d_a=0$，投影条件成为 $-ag\in N_C(x)$，等价于 $0\in\nabla f(x)+N_C(x)$，即一阶可行驻点。这对任意尺度 $a>0$ 都相同。特别边界上的驻点可能有 $\nabla f(x)\ne0$；以原梯度范数作为唯一停机条件是不合适的。

## 139.2 投影梯度映射的尺度单调性

对同一点 $x$ 和同一梯度 $g$，取两个尺度 $0<a\le b$。两个投影刻画分别对另一个投影点使用，得到

$$
\langle d_a/a+g,d_b-d_a\rangle\ge0,\qquad
\langle d_b/b+g,d_a-d_b\rangle\ge0.
$$

相加消去 $g$，得

$$
(1/a+1/b)\langle d_a,d_b\rangle
\ge\|d_a\|^2/a+\|d_b\|^2/b.
$$

若 $d_a=0$ 或 $d_b=0$，则上式直接给另一个也为0。否则，设 $A_0=\|d_a\|>0,B_0=\|d_b\|>0$，再用 Cauchy–Schwarz，清除正分母给

$$
bA_0^2+a B_0^2-(a+b)A_0B_0
=(B_0-A_0)(aB_0-bA_0)\le0 .
$$

因为 $a\le b$，两个根为 $A_0,bA_0/a$ 且按此顺序，从而

$$
\boxed{\|d_a\|\le\|d_b\|\le (b/a)\|d_a\|,\qquad
\|\mathcal G_b(x)\|\le\|\mathcal G_a(x)\|.}
$$

因此随着尺度变大，投影位移不减，而归一化后的梯度映射范数不增；这些结论不需要 $f$ 凸。特别若 $a\in[\underline a,\overline a]$、$\underline a>0$，取参考尺度1可得

$$
\|\mathcal G_1(x)\|\le C_a\|d_a\|,\qquad
C_a=\max(1,1/\underline a).
$$

当 $a\le1$ 时应用归一化范数单调性；当 $a\ge1$ 时应用位移单调性。这允许用可变谱尺度的位移估计一个固定尺度的驻点量。

## 139.3 谱尺度和可行非单调线搜索

谱尺度 $a_k$ 可按第138章的 BB1、BB2 割线公式得到，并始终裁剪到 $0<\underline a\le a_k\le\overline a$；若分母退化或非正曲率则选择区间中的安全值。给定 $x_k$，计算 $g_k=\nabla f(x_k)$、$d_k=P_C(x_k-a_kg_k)-x_k$；若 $d_k=0$ 停机。否则从线搜索分数 $\tau=1$ 开始，以因子 $\beta\in(0,1)$ 回溯，接受第一个满足

$$
f(x_k+\tau d_k)\le C_k+\sigma\tau g_k^Td_k,\qquad 0<\sigma<1
$$

的 $\tau_k$，更新 $x_{k+1}=x_k+\tau_kd_k$。这里 $a_k$ 为投影尺度，$\tau_k$ 为沿已算出方向的线段分数，不能把它们当作同一个步长去套无约束公式。平均参考沿用第138章：

$$
Q_0=1,\quad C_0=f(x_0),\quad
Q_{k+1}=1+\eta_kQ_k,\quad
C_{k+1}=\frac{\eta_kQ_kC_k+f(x_{k+1})}{Q_{k+1}},
\quad 0\le\eta_k\le\bar\eta<1.
$$

若 $C_k\ge f(x_k)$，由下降引理和 $g_k^Td_k\le-\|d_k\|^2/a_k$，凡 $0<\tau\le2(1-\sigma)/(L\overline a)$ 都满足

$$
f(x_k+\tau d_k)
\le f(x_k)+\tau g_k^Td_k+\tfrac L2\tau^2\|d_k\|^2
\le C_k+\sigma\tau g_k^Td_k.
$$

所以回溯有限终止，统一分数下界

$$
\tau_{\min}=\min(1,\,2\beta(1-\sigma)/(L\overline a)).
$$

试探分数始终不超过1，故全部候选可行。接受的函数值不超过 $C_k$，更新为两者的凸组合，因此 $f(x_{k+1})\le C_{k+1}\le C_k$。归纳得到算法始终可实施，且 $1\le Q_k\le(1-\bar\eta)^{-1}$。具体回溯次数不超过 $\max(0,\lceil\log(L\overline a/[2(1-\sigma)])/\log(1/\beta)\rceil)$。每次回溯重复评估同一个可行方向上的目标，不必重新投影。

## 139.4 逐步下降账本与全驻点量收敛

参考差和接受判据给

$$
\begin{aligned}
C_k-C_{k+1}&=(C_k-f(x_{k+1}))/Q_{k+1}\\
&\ge\sigma\tau_k(-g_k^T d_k)/Q_{k+1}
\ge \frac{\sigma\tau_{\min}(1-\bar\eta)}{\overline a}\|d_k\|^2 .
\end{aligned}
$$

令 $c_0=\sigma\tau_{\min}(1-\bar\eta)/\overline a>0$。望远镜求和，

$$
c_0\sum_{k<N}\|d_k\|^2\le f(x_0)-f_{\inf}.
$$

故 $\|d_k\|\to0$，且任意固定参考尺度1上的梯度映射同样趋零。由第2节的比较，

$$
\boxed{\min_{0\le k<N}\|\mathcal G_1(x_k)\|^2
\le \frac{C_a^2(f(x_0)-f_{\inf})}{c_0N}.}
$$

因此非凸情形也有得到固定尺度驻点量不超过 $\epsilon$ 的 $O(\epsilon^{-2})$ 迭代保证，尺度常数、回溯次数和参考记忆常数在界中均明确。若初始可行子水平集有界，所有迭代点都落在其中，由闭性紧性可取聚点；$x\mapsto\mathcal G_1(x)$ 连续（梯度连续及凸集投影非扩张），故每个聚点的固定梯度映射为零，即一阶驻点。此时不必要求唯一驻点，故也不能仅由驻点量趋零断言任意非凸实例的点列本身收敛。

## 139.5 投影点法锥残差及尺度选择

进一步，在投影点 $y_a=x+d_a$ 上已有实际法向量 $n_a=-g-d_a/a\in N_C(y_a)$。故

$$
\operatorname{dist}(0,\nabla f(y_a)+N_C(y_a))
\le\|\nabla f(y_a)+n_a\|
\le (L+1/a)\|d_a\| .
$$

这给一个可计算的上界：先算出的投影点本身具有明确法向量证书，而不需要另外求解法锥距离的极小化。注意该证书是在 $y_a$ 处而非部分步实际接受的 $x+\tau d_a$ 处；后者未必具有同一个法向量。若希望停机时在当前 $x_k$ 报告固定梯度映射量，应使用第2节的尺度比较；若输出投影点作为候选，则可以同时给上述近 KKT 证书，并可选择重新计算其目标。

例如在区间 $C=[0,1]$ 上最小化 $f(x)=x$，$x=0$ 有 $g=1\ne0$，但对任何 $a>0$，$P_C(-a)=0$，故梯度映射为零、法锥残差为零。这个最简单的边界例子表明判据识别的是约束最优性而非原导数消失。第140章将利用更强的凸性结构，把参考下降账本进一步转为原目标误差速率。

## 习题

<div data-mb-exercise="ch139-ex01">

从投影最优性证明下降方向不等式及驻点刻画，给出边界处原梯度非零的例子。

</div>

<div data-mb-exercise="ch139-ex02">

完整证明两个尺度的投影位移及归一化梯度映射单调性，推出固定尺度1的映射范数比较。

</div>

<div data-mb-exercise="ch139-ex03">

证明可行线搜索有限回溯和统一分数下界，验证平均参考更新始终有定义。

</div>

<div data-mb-exercise="ch139-ex04">

由参考差推导位移平方和界、全梯度映射收敛与非凸固定尺度复杂度，并讨论聚点。

</div>

<div data-mb-exercise="ch139-ex05">

导出投影点的实际法锥残差证书，指出何时不能将其直接应用于部分步的接受点。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十九章)
