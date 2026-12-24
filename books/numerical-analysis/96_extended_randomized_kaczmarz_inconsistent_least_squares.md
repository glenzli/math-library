# 第九十六章 不相容最小二乘的扩展随机 Kaczmarz 法

上一章的随机 Kaczmarz 法要求方程组相容。然而实际测量常包含噪声，右侧向量可能不在矩阵的值域中。这时直接向每条方程的超平面投影会持续追逐不可同时满足的行约束，从而产生非零误差平台。本章先精确分析这一平台，再构造扩展随机 Kaczmarz 法：一条独立的列投影序列先逐步识别右侧中的不可解分量，行投影则使用修正后的方程。通过耦合两个均方递推，我们证明它在秩亏和不相容情形仍能收敛至正确的最小二乘解。

## 96.1 分解右侧与选择最小二乘解

设 $A\in\mathbb R^{m\times n}$，秩 $r>0$，$b$ 为任意实向量。写其正交分解

$$
b=b_\parallel+b_\perp,\qquad
b_\parallel=P_{\operatorname{ran}A}b,\quad
b_\perp=P_{\ker A^T}b.
$$

因为 $Ax-b_\parallel\in\operatorname{ran}A$，它与 $b_\perp$ 正交，所以

$$
\|Ax-b\|^2=\|Ax-b_\parallel\|^2+\|b_\perp\|^2.
$$

最小二乘解恰满足 $Ax=b_\parallel$，其最小范数解为 $x^\dagger=A^\dagger b$。给定原初值 $x_0$，仍以

$$
x_*=A^\dagger b+P_{\ker A}x_0
$$

为比较目标：这一点是最小二乘解集中离 $x_0$ 最近的点。因为以下各种行修正均属于 $\operatorname{ran}A^T$，误差 $e_k=x_k-x_*$ 始终在行空间中。

## 96.2 朴素随机投影的不相容误差

令 $I=\{i:a_i\ne0\}$，采用上一章的行范数平方抽样 $p_i=\|a_i\|^2/\|A\|_F^2$ 和正交投影步 $\omega=1$，但直接使用原不相容右侧：

$$
x_{k+1}=x_k+\frac{b_i-a_i^Tx_k}{\|a_i\|^2}a_i.
$$

因 $Ax_*=b_\parallel$，误差精确变化为

$$
e_{k+1}=(I-Q_i)e_k+\frac{(b_\perp)_i}{\|a_i\|^2}a_i.
$$

这两项互相正交，因此

$$
\|e_{k+1}\|^2=\|e_k\|^2-\frac{|a_i^Te_k|^2}{\|a_i\|^2}
+\frac{|(b_\perp)_i|^2}{\|a_i\|^2}.
$$

条件均值为

$$
\mathbb E[\|e_{k+1}\|^2\mid x_k]
=\|e_k\|^2-\frac{\|Ae_k\|^2}{\|A\|_F^2}
+\frac{\sum_{i\in I}|(b_\perp)_i|^2}{\|A\|_F^2}.
$$

定义 $\theta=1-\sigma_r^2/\|A\|_F^2$、$\Delta^2=\sum_{i\in I}|(b_\perp)_i|^2$。由行空间的奇异值界，递推给

$$
\mathbb E\|e_k\|^2
\le\theta^k\|e_0\|^2+\frac{\Delta^2}{\sigma_r^2}(1-\theta^k).
$$

这是一个噪声平台上界。但是当 $\Delta>0$，迭代确实也不可能均方收敛到 $x_*$：如果 $\mathbb E\|e_k\|^2\to0$，则 $\mathbb E\|Ae_k\|^2\le\|A\|^2\mathbb E\|e_k\|^2\to0$，而精确条件均值式取期望后将 $\mathbb E\|e_{k+1}\|^2$ 逼向严格正常数 $\Delta^2/\|A\|_F^2$，矛盾。

这里刻意使用 $\Delta$ 而非全体 $\|b_\perp\|$。如果不相容右侧仅位于零行，行投影从不采样这些行，故 $\Delta=0$，剩余非零行仍然相容，算法可以收敛。真正阻碍朴素投影的是被采样行自身的不可解残差，而不是任意形式的全方程残差。

## 96.3 先用随机列投影追踪不可解分量

将矩阵第 $j$ 列写作 $c_j\in\mathbb R^m$，记 $J=\{j:c_j\ne0\}$。引入辅助向量 $z_0=b$，按列范数平方抽样

$$
\mathbb P(j_k=j)=\frac{\|c_j\|^2}{\|A\|_F^2}
$$

（每步给定历史仍按此概率），并更新

$$
z_{k+1}=z_k-\frac{c_j^Tz_k}{\|c_j\|^2}c_j.
$$

这是相容系统 $A^T z=0$ 的随机 Kaczmarz 投影，初值为 $b$。上一章的解选择说明其目标是 $\ker A^T$ 中离 $b$ 最近的 $b_\perp$，因为所有列方向修正属于 $\operatorname{ran}A$。其非零奇异值与 $A^T$ 完全一致，所以

$$
\mathbb E\|z_k-b_\perp\|^2\le
\theta^k\|b_\parallel\|^2,
\qquad
\theta=1-\frac{\sigma_r^2}{\|A\|_F^2}.
$$

同时 $z_k\to b_\perp$ 几乎处处。这样便可以逐步构造右侧 $b-z_k$，使其逼近平行分量 $b_\parallel$，而不必事先执行一次完整的正交分解。

## 96.4 交错行列投影的均方递推

扩展随机 Kaczmarz 的完整一步包含：

1. 先按第96.3节的列概率更新 $z_k\mapsto z_{k+1}$；
2. 给定已经更新的 $z_{k+1}$ 和所有此前历史，独立按行范数平方概率选择 $i_k$；
3. 使用修正后的对应行更新

$$
x_{k+1}=x_k+\frac{b_i-(z_{k+1})_i-a_i^Tx_k}{\|a_i\|^2}a_i.
$$

因此每次仅需一列内积和修正、一行内积和修正。令 $d_{k+1}=z_{k+1}-b_\perp$，则 $b-z_{k+1}=b_\parallel-d_{k+1}$，而误差满足

$$
e_{k+1}=(I-Q_i)e_k-
\frac{(d_{k+1})_i}{\|a_i\|^2}a_i.
$$

正交分解再次给一步核算：

$$
\|e_{k+1}\|^2=\|e_k\|^2-
\frac{|a_i^Te_k|^2}{\|a_i\|^2}+
\frac{|(d_{k+1})_i|^2}{\|a_i\|^2}.
$$

给定列更新后、行选择前的全部信息，两向量 $e_k,d_{k+1}$ 固定，独立按行范数平方概率取期望，因此

$$
\mathbb E[\|e_{k+1}\|^2\mid e_k,d_{k+1},\text{此前信息}]
\le\theta\|e_k\|^2+
\frac{\|d_{k+1}\|^2}{\|A\|_F^2}.
$$

对外层再取期望，用列误差界得

$$
R_{k+1}\le\theta R_k+
\frac{\theta^{k+1}\|b_\parallel\|^2}{\|A\|_F^2},
\qquad R_k=\mathbb E\|e_k\|^2.
$$

**定理（扩展随机 Kaczmarz）。** 若 $0<\theta<1$，则

$$
\boxed{
\mathbb E\|x_k-x_*\|^2
\le\theta^k\left(\|x_0-x_*\|^2+
\frac{k\|b_\parallel\|^2}{\|A\|_F^2}\right).
}
$$

因此 $x_k$ 均方及几乎处处趋于 $x_*$。当 $\theta=0$ 时，第一次交错更新即达到最小二乘解（概率一）。

**证明。** 对 $0<\theta<1$，展开递推，初值项是 $\theta^kR_0$；每一步列误差贡献经后续衰减后均为 $\theta^k\|b_\parallel\|^2/\|A\|_F^2$，累计 $k$ 次得到结论。右侧趋于零且关于 $k$ 可和，故同上一章的 Markov 和 Borel–Cantelli 论证给几乎处处收敛。当 $\theta=0$，列误差第一次即为零，行均方递推也立即给零，结论成立。

这条估计允许秩亏矩阵，其目标始终明确为保持初始核分量的最小二乘解。初值 $x_0=0$ 时，它就是最小范数解 $A^\dagger b$。

## 96.5 迭代诊断与简单反例

在实际最小二乘问题中，原 residual $\|Ax_k-b\|$ 通常不趋于零。由正交分解，

$$
\|Ax_k-b\|^2=\|A(x_k-x_*)\|^2+\|b_\perp\|^2.
$$

正确收敛时它趋于不可消除的最小残差 $\|b_\perp\|$，所以不能用“原 residual 趋零”作为不相容系统的停止标准。可以改用法方程 residual

$$
A^T(Ax_k-b)=A^TA(x_k-x_*).
$$

由于 $x_k-x_*\in\operatorname{ran}A^T$，得到逐路径后验距离界

$$
\|x_k-x_*\|\le\frac{\|A^T(Ax_k-b)\|}{\sigma_r^2}.
$$

也有利用列修正后右侧的联合证书

$$
\|x_k-x_*\|\le\frac{\|Ax_k-b+z_k\|+\|z_k-b_\perp\|}{\sigma_r}.
$$

这里第二项可由已知的列均方界估计，或在已有奇异值下界时用 $\|z_k-b_\perp\|\le\|A^T z_k\|/\sigma_r$ 得到后验上界，因为列误差位于值域中。

作为最简单的反例，取 $A=(1,1)^T$（一个未知数、两条方程），$b=(0,2)^T$。最小二乘解为 $x_*=1$。朴素随机行投影每次把 $x$ 直接设为0或2，概率各半，所以每次到解的平方距离恰是1，迭代不能均方收敛。扩展法只有唯一非零列，第一次列投影把 $z_0=b$ 修正为 $b_\perp=(-1,1)^T$，随后右侧变为 $(1,1)^T$，任一行都把未知数设为1。这也直接验证了秩一时 $\theta=0$ 的边界。

## 习题

<div data-mb-exercise="ch96-ex01">

证明原最小二乘问题等价于相容方程 $Ax=b_\parallel$，并证明选择 $x_*$ 保留初始核分量的性质。

</div>
<div data-mb-exercise="ch96-ex02">

严格推导朴素随机 Kaczmarz 的非相容误差恒等式、平台上界及当 $\Delta>0$ 时不可能均方收敛的结论。

</div>
<div data-mb-exercise="ch96-ex03">

证明列投影迭代的目标为 $b_\perp$，利用上一章定理导出其均方与几乎处处收敛。

</div>
<div data-mb-exercise="ch96-ex04">

对列更新后条件于当前信息，推导扩展法的行误差递推；展开递推得到 $\theta^k(R_0+k\|b_\parallel\|^2/\|A\|_F^2)$，证明几乎处处收敛。

</div>
<div data-mb-exercise="ch96-ex05">

对 $A=(1,2)^T$、$b=(1,1)^T$，求最小二乘解、$b_\parallel,b_\perp$。分别计算朴素随机行投影一次后的期望平方误差，并验证扩展法一次即得到正确解。

</div>

[本章习题解答](SOLUTIONS.md#第九十六章)
