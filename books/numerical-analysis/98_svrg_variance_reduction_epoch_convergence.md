# 第九十八章 有限和优化的 SVRG 方差缩减与周期收敛

随机坐标法通过一次只计算一部分信息来降低每步代价，仍然保持目标逐步下降。在有限和优化中，也常把总梯度替换成随机选取一个分量的梯度。但即使在总目标最优点，各分量梯度也可能很大且相互抵消，导致固定步长随机梯度留下误差平台。本章证明 SVRG 利用周期性精确梯度和随机差分，能够构造无偏且随目标误差消失的梯度估计，进而获得明确的期望几何收敛率。

## 98.1 有限和与控制变量

设
$$
F(x)=\frac1n\sum_{i=1}^n f_i(x),\qquad x\in\mathbb R^d,
$$
每个 $f_i$ 凸、可微且梯度全局 $L_i$-Lipschitz，$L_i>0$；假设 $F$ 是 $\mu$ 强凸（$\mu>0$），唯一最小点为 $x_*$，$\nabla F(x_*)=0$。这里各 $f_i$ 自身不必共享最小点。设一个周期的快照为 $y$，首先计算完整梯度 $G=\nabla F(y)$。每步根据固定条件概率 $p_i>0$ 抽取 $i$，构造
$$
v(x,y;i)=\frac{\nabla f_i(x)-\nabla f_i(y)}{np_i}+G,
\qquad x^+=x-\eta v(x,y;i).
$$
给定当前 $x,y$ 及历史，条件期望为
$$
\mathbb E_i v(x,y;i)=\nabla F(x)-\nabla F(y)+G=\nabla F(x).
$$
在 $x=y$ 时估计量恰好为确定的完整梯度，所以条件方差为零；若 $x=y=x_*$，则 $v=0$，而普通分量梯度在此处可能仍非零。快照离当前点越远，方差一般会增大，这就是周期更新快照的原因。

## 98.2 一个凸光滑梯度差不等式

对凸且梯度 $L$-Lipschitz 的可微函数 $f$，有
$$
\|\nabla f(x)-\nabla f(z)\|^2
\le 2L[f(x)-f(z)-\langle\nabla f(z),x-z\rangle].
$$
证明：令 $h(u)=f(u)-\langle\nabla f(z),u\rangle$，它同样凸且 $L$ 光滑，且 $\nabla h(z)=0$，所以 $z$ 是其全局最小点。由线段积分得到的光滑二次上界，
$$
h(x-L^{-1}\nabla h(x))\le h(x)-\frac1{2L}\|\nabla h(x)\|^2.
$$
左边不小于 $h(z)$，整理即得。证毕。这一不等式不需要 $f$ 强凸。

定义分量相对余量
$$
D_i(x)=f_i(x)-f_i(x_*)-\langle\nabla f_i(x_*),x-x_*\rangle\ge0.
$$
因 $\nabla F(x_*)=0$，有 $\frac1n\sum_i D_i(x)=F(x)-F_*=:H(x)$。设 $L_Q=\max_i L_i/(np_i)$，则
$$
\begin{aligned}
\mathbb E_i\left\|\frac{\nabla f_i(x)-\nabla f_i(x_*)}{np_i}\right\|^2
&\le\sum_i \frac{2L_i D_i(x)}{n^2p_i}\\
&\le2L_Q H(x).
\end{aligned}
$$
这个关键界将梯度差平方从逐分量曲率变成总目标误差，且没有假设所有分量在 $x_*$ 梯度为零。

## 98.3 SVRG 估计量二阶矩

记 $A_i(x)=(\nabla f_i(x)-\nabla f_i(x_*))/(np_i)$，则 $\mathbb E_i A_i(y)=\nabla F(y)-\nabla F(x_*)=G$。所以
$$
v=A_i(x)-[A_i(y)-\mathbb E_i A_i(y)].
$$
用 $\|u-w\|^2\le2\|u\|^2+2\|w\|^2$，以及 $\mathbb E\|Z-\mathbb EZ\|^2\le\mathbb E\|Z\|^2$，由上一节得
$$
\boxed{\mathbb E_i\|v\|^2\le4L_Q[H(x)+H(y)].}
$$
因此不是一个固定的噪声上界，而是当前误差和快照误差的线性组合。它控制二阶矩，也控制条件方差（因为估计量无偏，方差等于二阶矩减去 $\|\nabla F(x)\|^2$）。

给定当前 $x,y$ 并展开一步更新距离，
$$
\begin{aligned}
\mathbb E_i\|x^+-x_*\|^2
&=\|x-x_*\|^2-2\eta\langle x-x_*,\nabla F(x)\rangle+\eta^2\mathbb E_i\|v\|^2\\
&\le\|x-x_*\|^2-2\eta(1-2L_Q\eta)H(x)+4L_Q\eta^2 H(y).
\end{aligned}
$$
最后使用凸性 $H(x)\le\langle\nabla F(x),x-x_*\rangle$。该式本身允许某些步的目标或距离增加；收敛需要跨周期汇总，而不是每一步都宣称单调。

## 98.4 周期平均快照及几何期望率

**定理。** 每个周期以 $x_0=y$ 开始，固定快照 $y$，执行 $m$ 个上述更新，得到 $x_0,\ldots,x_m$，令新快照
$$
y^+=\frac1m\sum_{j=0}^{m-1}x_j .
$$
若 $0<\eta<1/(2L_Q)$，则给定周期起点 $y$，
$$
\mathbb E[H(y^+)\mid y]\le \rho H(y),\qquad
\rho=\frac1{\mu\eta m(1-2L_Q\eta)}+\frac{2L_Q\eta}{1-2L_Q\eta}.
$$
特别 $\eta=1/(10L_Q)$、$m\ge50L_Q/\mu$ 时 $\rho\le1/2$。

证明：对 98.3 一步式，依次取全周期条件期望并在 $j=0,\ldots,m-1$ 上求和，距离平方项望远镜相消，丢弃末项非负距离得
$$
2\eta(1-2L_Q\eta)\sum_{j=0}^{m-1}\mathbb E[H(x_j)\mid y]
\le \|y-x_*\|^2+4L_Q\eta^2m H(y).
$$
因为初始快照满足 $\mu\|y-x_*\|^2/2\le H(y)$，右端可由 $H(y)$ 控制。再用凸性 $H(y^+)\le m^{-1}\sum_j H(x_j)$，两边除以 $2\eta(1-2L_Q\eta)m$，得到 $\rho$。具体参数代入 $2L_Q\eta=1/5$、$\mu\eta m\ge5$，两项分别不超过 $1/4$。证毕。

选择平均而非最后迭代作为新快照，是此证明中真实使用的算法设计。若要证明最后迭代快照的同一结论，需要另行论证。若改成均匀抽取 $x_0,\dots,x_{m-1}$ 中一项作快照，只要抽取在给定整段迭代后均匀，也有相同的条件期望界，此时无需 Jensen。

对反复周期 $y_s$ 迭代条件界，
$$
\mathbb E H(y_s)\le \rho^s H(y_0)
$$
当 $0<\rho<1$ 时几何下降。强凸性给 $\mathbb E\|y_s-x_*\|^2\le2\rho^s H(y_0)/\mu$。对任意 $\epsilon>0$，Markov 界使 $\sum_s\mathbb P(H(y_s)>\epsilon)$ 有限；由 Borel–Cantelli，并对正有理 $\epsilon$ 同时应用，得到 $H(y_s)\to0$ 几乎处处，继而快照趋于 $x_*$。这证明的是快照的轨迹，而非没有额外控制的内部每一步都单调。

## 98.5 采样设计及评价成本

利用 $L_Q=\max_i L_i/(np_i)$，有 $p_i\ge L_i/(nL_Q)$，求和得 $L_Q\ge n^{-1}\sum_iL_i$。取 $p_i=L_i/\sum_jL_j$ 即达到此统一上界参数的最小值，且在所有 $L_i>0$ 时该选择唯一。均匀概率下 $L_Q=\max_iL_i$，若分量光滑常数差异大，重要性抽样可缩短上述保证的周期长度。这优化的是本章二阶矩上界参数，而非每个特定数据集的实际运行时间。

若保存快照处每个分量梯度，则周期开始 $n$ 次分量梯度评价、每次内部迭代 $1$ 次新分量梯度评价，共 $n+m$ 次，但需要额外保存全部快照梯度。若只保存总梯度，则内部每步需额外计算所抽分量在快照的梯度，共 $n+2m$ 次评价。取 $m=\lceil50L_Q/\mu\rceil$、$\rho=1/2$，当 $0<\epsilon<H(y_0)$ 时，达到 $\mathbb E H(y_s)\le\epsilon$ 只需
$$
s\ge\left\lceil\log_2\frac{H(y_0)}{\epsilon}\right\rceil .
$$
总评价成本上界因而为 $O((n+L_Q/\mu)(1+\log(H(y_0)/\epsilon)))$（有明确步长和周期常数）。若要将此变为实际停止准则，需要可认证的初始误差界或逐周期目标误差证书；未知最优值不能直接作为程序中的可计算条件。对于一个候选快照可用完整梯度以及已知 $\mu$ 下界给出 $H(y)\le\|\nabla F(y)\|^2/(2\mu)$，见第97章。

## 习题

<div data-mb-exercise="ch98-ex01">

证明加权 SVRG 估计量的条件无偏性；举两个一维凸二次分量说明普通随机梯度在总目标最小点可以非零，而快照一致时 SVRG 方差为零。

</div>
<div data-mb-exercise="ch98-ex02">

证明凸光滑梯度差不等式及加权 $A_i$ 的二阶矩界，核对分量余量相加为何等于总目标差。

</div>
<div data-mb-exercise="ch98-ex03">

严格推导 SVRG 估计量的二阶矩与一步距离平方条件递推。

</div>
<div data-mb-exercise="ch98-ex04">

证明周期平均快照的 $\rho$ 收敛因子及具体参数的半衰减率，再给出快照几乎处处收敛的证明。

</div>
<div data-mb-exercise="ch98-ex05">

证明重要性概率正比于 $L_i$ 最小化 $L_Q$，并计算两种存储方案的单周期评价成本和总评价上界。

</div>

[本章习题解答](SOLUTIONS.md#第九十八章)
