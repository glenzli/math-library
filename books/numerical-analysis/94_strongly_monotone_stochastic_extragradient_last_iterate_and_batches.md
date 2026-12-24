# 第九十四章 强单调随机额外梯度的末次迭代收敛与采样预算

上一章在一般单调问题中通过平均预测点取得真正的期望间隙率，但在强单调情形下，解唯一，每次迭代与解之间的平方距离本身便提供可直接控制的势函数。此时可去除有界可行域要求并分析末次迭代，而不只是平均点。本章从路径估计中得到条件均方收缩，证明递减步长的均方和几乎处处收敛，再分析常数步长配合独立小批量评价时，如何将噪声平台转变为几何收敛。

## 94.1 强单调条件与解的唯一性

沿用第93章问题、两次条件无偏随机评价和 Lipschitz 常数 $L$。本章假设存在一个变分不等式解 $x_*$，且 $F$ 是 $\mu$-强单调的，即 $\mu>0$ 且

$$
\langle F(x)-F(y),x-y\rangle\ge\mu\|x-y\|^2.
$$

若 $C$ 至少有两个不同点，结合 Cauchy–Schwarz 和 Lipschitz 性得 $\mu\le L$。若 $C$ 只有一点，算法输出恒为解，以下只考虑前一种情形。

解唯一：若 $x_*,x_*'$ 都满足变分不等式，分别取另一解为比较点，两个不等式相加得 $\langle F(x_*)-F(x_*'),x_*-x_*'\rangle\le0$，故强单调性迫使两点相同。对任意 $y\in C$，

$$
\langle F(y),y-x_*\rangle
\ge\mu\|y-x_*\|^2+\langle F(x_*),y-x_*\rangle
\ge\mu\|y-x_*\|^2.
$$

该下界在预测点随机时也逐路径成立。

## 94.2 条件均方收缩

在第93章的核心路径估计中取 $u=x_*$，并设 $0<\gamma_k\le1/(4L)$。由上式及舍去校正差的负平方项，

$$
\begin{aligned}
\|x_{k+1}-x_*\|^2
\le{}&\|x_k-x_*\|^2-2\gamma_k\mu\|y_k-x_*\|^2
-\tfrac12\|x_k-y_k\|^2\\
&+4\gamma_k^2\|\delta_k-\epsilon_k\|^2
-2\gamma_k\langle\delta_k,y_k-x_*\rangle.
\end{aligned}
$$

因为

$$
\gamma_k\mu\|x_k-x_*\|^2
\le2\gamma_k\mu\|x_k-y_k\|^2
+2\gamma_k\mu\|y_k-x_*\|^2
$$

且 $2\gamma_k\mu\le1/2$，两个负平方项至少能吸收 $\gamma_k\mu\|x_k-x_*\|^2$。取对 $\mathcal F_k$ 的条件期望，$y_k-x_*$ 已知于 $\mathcal G_k$，噪声内积的条件期望为零，差平方期望至多 $2\sigma^2$。得到

$$
\boxed{
\mathbb E[\|x_{k+1}-x_*\|^2\mid\mathcal F_k]
\le(1-\mu\gamma_k)\|x_k-x_*\|^2+8\gamma_k^2\sigma^2.}
$$

该式不要求 $C$ 有界；只需要噪声在查询点处有统一条件二阶矩界。有限步二阶矩的有限性由递推或投影和 Lipschitz 增长直接给出。

若步长恒定 $\gamma$，记 $\theta=1-\mu\gamma\in(0,1)$、$R_k=\mathbb E\|x_k-x_*\|^2$，迭代上界给

$$
R_k\le\theta^kR_0+\frac{8\gamma\sigma^2}{\mu}(1-\theta^k).
$$

零噪声恢复确定性几何收缩；非零噪声有与 $\gamma$ 成正比的均方误差平台上界，并不意味着所有模型恰在这一平台处停止。

## 94.3 递减步长的末次均方率

令整数 $k_0\ge\max(8L/\mu,3)$，取

$$
\gamma_k=\frac2{\mu(k+k_0)}.
$$

它满足上节的步长限制。记 $B=32\sigma^2/\mu^2$，则期望收缩递推化为

$$
R_{k+1}\le\left(1-\frac2{k+k_0}\right)R_k+\frac{B}{(k+k_0)^2}.
$$

**定理（倒数率）。** 若 $A\ge \max(k_0R_0,B)$，则

$$
R_k\le\frac{A}{k+k_0}\qquad(k\ge0).
$$

**证明。** 初值由 $A\ge k_0R_0$ 得到。归纳假设 $R_k\le A/l$（$l=k+k_0$），代入得

$$
R_{k+1}\le\frac A l-\frac{2A-B}{l^2}
\le\frac A l-\frac A {l^2}
\le\frac A{l+1},
$$

最后一步由 $(l-1)(l+1)\le l^2$。证毕。

还可以读出初值独立更快消失的贡献：递推因子的精确乘积为

$$
\prod_{j=0}^{k-1}\left(1-\frac2{j+k_0}\right)
=\frac{(k_0-2)(k_0-1)}{(k+k_0-2)(k+k_0-1)}.
$$

因此展开递推，令 $l_j=j+k_0$，得到

$$
\begin{aligned}
R_k\le{}&
\frac{(k_0-2)(k_0-1)R_0}{(k+k_0-2)(k+k_0-1)}\\
&+\frac{B}{(k+k_0-2)(k+k_0-1)}
\sum_{j=0}^{k-1}\frac{l_j(l_j-1)}{l_j^2}.
\end{aligned}
$$

第二项的和至多 $k$，所以初值部分是倒数平方衰减，而噪声部分为倒数阶。随机均方根误差是倒数平方根阶。由 Markov 不等式，这也给固定置信度的末次迭代距离界。

## 94.4 几乎处处收敛

更一般地，若确定性步长满足

$$
0<\gamma_k\le1/(4L),\qquad
\sum_k\gamma_k=\infty,\qquad
\sum_k\gamma_k^2<\infty,
$$

则可证明 $x_k\to x_*$ 几乎处处。记 $V_k=\|x_k-x_*\|^2$，并加上确定性的剩余噪声预算

$$
W_k=V_k+8\sigma^2\sum_{j\ge k}\gamma_j^2.
$$

由条件均方递推，

$$
\mathbb E[W_{k+1}\mid\mathcal F_k]\le W_k-\mu\gamma_kV_k\le W_k.
$$

这里使用标准的非负超鞅收敛定理：每个非负可积超鞅几乎处处收敛到有限随机变量。$W_k$ 满足该定理全部假设，因为初值和噪声预算有限、条件递推保持可积。于是 $W_k$ 几乎处处有有限极限，确定性尾和趋零，$V_k$ 也有极限。

另外取期望并求和得

$$
\mu\sum_{k<N}\gamma_k\mathbb EV_k\le\mathbb EW_0.
$$

由 Tonelli 和单调收敛，随机非负和 $\sum_k\gamma_kV_k$ 的期望有限，故其几乎处处有限。如果 $V_k$ 的极限在某路径上严格正，则沿该路径 $\sum\gamma_kV_k$ 发散，与之矛盾。因此 $V_k$ 极限几乎处处为零。第94.3节的步长满足这些条件，所以不仅均方率成立，迭代点本身也几乎处处收敛。

## 94.5 常数步长与递增小批量

若在每次预测和校正分别取 $m_k$ 个新的、给定相应查询信息条件独立且无偏的评价，并取算术平均，那么噪声条件二阶矩界从 $\sigma^2$ 降为 $\sigma^2/m_k$：交叉项因条件独立和条件均值零而消失。注意校正批量仍须在预测点确定后另行抽取，不能复用预测样本宣称同样的条件无偏性。

于是常数步长 $0<\gamma\le1/(4L)$ 及 $\theta=1-\mu\gamma$ 下得到

$$
R_{k+1}\le \theta R_k+\frac{8\gamma^2\sigma^2}{m_k},
\qquad
R_k\le\theta^k R_0+8\gamma^2\sigma^2
\sum_{j<k}\frac{\theta^{k-1-j}}{m_j}.
$$

取 $q=\sqrt\theta\in(0,1)$，批量 $m_j=\lceil q^{-j}\rceil$，则 $m_j^{-1}\le q^j$，因而几何和给

$$
\sum_{j<k}\frac{\theta^{k-1-j}}{m_j}
\le\sum_{j<k}q^{2(k-1-j)+j}
=q^{k-1}\sum_{i=0}^{k-1}q^i
\le q^{k-1}/(1-q).
$$

因此

$$
R_k\le \theta^kR_0+
\frac{8\gamma^2\sigma^2}{1-q}q^{k-1}
$$

具有几何衰减。代价是实际评价次数

$$
T_k=2\sum_{j<k}m_j
\le2k+\frac{2q^{-(k-1)}}{1-q}.
$$

也就是说迭代数上的几何率来自批量随时间指数增长；它并不是固定每次查询预算下对随机误差的免费加速。这个明确的预算关系可以权衡较大的并行批量与较少的串行迭代，而不会混淆两种成本。

## 习题

<div data-mb-exercise="ch94-ex01">

从第93章路径不等式和强单调性导出条件均方收缩，解释为什么步长上界缩小为 $1/(4L)$。

</div>
<div data-mb-exercise="ch94-ex02">

解常数步长的均方递推，并给出为了使其平台上界至多 $\eta^2/2$ 的充分步长条件及使初值项不超过 $\eta^2/2$ 的迭代次数条件。

</div>
<div data-mb-exercise="ch94-ex03">

验证递减步长的倒数率归纳和精确乘积公式，进一步明确零噪声时为何该特定步长给出均方倒数平方上界。

</div>
<div data-mb-exercise="ch94-ex04">

在平方可和而步长不可和的条件下，严格构造非负超鞅并证明末次迭代几乎处处收敛。哪里使用了强单调性？

</div>
<div data-mb-exercise="ch94-ex05">

证明递增批量的条件方差缩减、几何均方界与评价预算；假如批量恒为 $m$，对应的噪声平台上界如何改变？

</div>

[本章习题解答](SOLUTIONS.md#第九十四章)
