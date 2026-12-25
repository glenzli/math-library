# 第一百二十八章 异步随机块迭代的误差界、线性收敛与末次迭代

上一章通过历史势函数得到有界延迟随机块不动点算法的收敛。其残差复杂度仍是一般平均算子情形下的次线性界。若残差能控制到整个不动点集合的距离，可以获得几何收敛。本章使用略强的历史权重，在势函数的下降中同时保留陈旧残差和历史增量的耗散，将误差界真正转换成末次迭代线性率，并分析收敛到某个随机极限点的速度。

## 128.1 误差界与加权距离

沿用第127章的模型和条件抽样，$T$ 是 $\alpha$ 平均算子、$S=I-T$，$P=\max p_i,p_*=\min p_i$，$L_S=2\alpha$ 是残差的 Lipschitz 上界。设整个空间满足误差界

$$
\operatorname{dist}(x,C)\le\kappa\|Sx\|,\qquad x\in X,\qquad
C=\operatorname{Fix}T,
$$

其中 $\kappa>0$。这是一个定量正则性假设，而非从非扩张性自动得出。它允许多个不动点；规定 $\operatorname{dist}(x,C)=\inf_{z\in C}\|x-z\|$。

记 $\operatorname{dist}_M$ 为概率倒数加权范数下的距离。范数比较给

$$
\|v\|^2\le\|v\|_M^2\le p_*^{-1}\|v\|^2,
\qquad
\operatorname{dist}_M(x,C)^2\le p_*^{-1}\kappa^2\|Sx\|^2.
$$

固定点集不仅闭而且凸。证明：$T$ 非扩张；若 $u,v\in C$，令 $w=(1-t)u+tv$，$0<t<1$。非扩张性给 $\|Tw-u\|\le t\|u-v\|$、$\|Tw-v\|\le(1-t)\|u-v\|$。两边相加，再由三角不等式知必须全部取等；若 $u\ne v$，欧氏三角不等式等号条件强制 $Tw$ 位于线段上且距 $u$ 恰为 $t\|u-v\|$，即 $Tw=w$。若两点相同结论亦成立。所以在 $M$ 范数下取最近点 $\Pi_C^M(x)$ 存在、唯一且连续。存在性来自有限维闭集的距离极小化，唯一性来自严格凸平方范数；连续性可由投影变分不等式对两个投影相加得到非扩张性。

这一事实确保我们可在第 $k$ 步用 $\mathcal F_k$ 可测的最近不动点 $z_k=\Pi_C^M(x^k)$。不需要预先知道最终会收敛到哪个不动点。

## 128.2 保留历史耗散的联合势函数

第127章的距离不等式为

$$
\mathbb E[\|x^{k+1}-z\|_M^2\mid\mathcal F_k]
\le\|x^k-z\|_M^2-
\eta(\alpha^{-1}-\eta-\epsilon\tau)\|r^k\|^2+
(\eta/\epsilon)D_k ,
$$

其中 $r^k=S\hat x^k$，$D_k=\sum_{j=1}^\tau\|\Delta^{k-j}\|^2$，历史项 $H_k=\sum_{j=1}^\tau(\tau-j+1)\|\Delta^{k-j}\|^2$ 满足

$$
\mathbb E[H_{k+1}-H_k\mid\mathcal F_k]
\le\tau\eta^2P\|r^k\|^2-D_k.
$$

上章选择 $A=\eta/\epsilon$ 仅抵消历史误差。为得到线性率，取更大的历史权重

$$
\epsilon=\eta\sqrt P,\qquad A=\frac{2}{\sqrt P},\qquad
\eta<\frac1{\alpha(1+3\tau\sqrt P)},\qquad \eta>0.
$$

定义 $V_k=\operatorname{dist}_M(x^k,C)^2+A H_k$。在距离式中令 $z=z_k$，下一步到集合的距离不超过到 $z_k$ 的距离，因而与历史差结合后得

$$
\boxed{\mathbb E[V_{k+1}\mid\mathcal F_k]
\le V_k-\nu\|r^k\|^2-\beta D_k,}
$$

其中

$$
\nu=\eta[\alpha^{-1}-\eta(1+3\tau\sqrt P)]>0,\qquad
\beta=P^{-1/2}>0.
$$

可直接核对两项系数：残差系数扣除 $A\tau\eta^2P$，而历史系数为 $A-\eta/\epsilon=\beta$。若 $\tau=0$，$H_k=D_k=0$ 且剩下的 $\nu$ 就是无延迟情形的系数。这里选择 $A=2/\sqrt P$ 只是一个方便的明确构造，不是唯一选择。

## 128.3 用残差和历史控制整个势函数

由误差界与真、旧残差比较，

$$
\begin{aligned}
\operatorname{dist}_M(x^k,C)^2
&\le\frac{\kappa^2}{p_*}\|Sx^k\|^2\\
&\le\frac{2\kappa^2}{p_*}
\big(\|r^k\|^2+L_S^2\tau D_k\big).
\end{aligned}
$$

最后一步用了读数误差界的平方 $\|x^k-\hat x^k\|^2\le\tau D_k$。又因为 $D_k\le H_k\le\tau D_k$ 当 $\tau\ge1$，有

$$
V_k\le c_r\|r^k\|^2+c_D D_k,\qquad
c_r=\frac{2\kappa^2}{p_*},\quad
c_D=\frac{2\kappa^2L_S^2\tau}{p_*}+A\tau .
$$

当 $\tau=0$，直接理解为 $V_k\le c_r\|r^k\|^2$。定义

$$
\rho=
\begin{cases}
\min\{1/2,\nu/c_r,\beta/c_D\},&\tau\ge1,\\
\min\{1/2,\nu/c_r\},&\tau=0.
\end{cases}
$$

由各常数正性，$0<\rho\le1/2$。所以 $\nu\|r^k\|^2+\beta D_k\ge\rho V_k$，第2节变为

$$
\mathbb E[V_{k+1}\mid\mathcal F_k]\le(1-\rho)V_k.
$$

从零初始历史出发，对期望递推，

$$
\boxed{\mathbb E\operatorname{dist}_M(x^k,C)^2\le
\mathbb E V_k\le(1-\rho)^k\operatorname{dist}_M(x^0,C)^2.}
$$

这是末次迭代的几何期望平方距离界，不需要从过去随机选择一个输出。若初值已在 $C$ 且历史为零，后续更新全部为零；否则要使期望平方距离至多 $\delta>0$，充分取

$$
k\ge\max\{0,\rho^{-1}\log(V_0/\delta)\},
$$

由 $(1-\rho)^k\le e^{-\rho k}$。总共执行 $k$ 次块更新，但实际评估残差块的工作量还取决于算子的稀疏和存储结构。

## 128.4 从集合距离到随机极限点

第127章已经证明，在本章更严格的步长范围内 $x^k$ 几乎处处收敛到随机不动点 $x^\infty$。如果 $C$ 不是单点，集合距离小并不直接意味着离这个特定点近；需另控沿路径的移动总量。

利用 $Sz=0$ 对所有 $z\in C$，Lipschitz 性给 $\|S\hat x^k\|\le L_S\operatorname{dist}(\hat x^k,C)$。由距离的三角不等式，

$$
\|r^k\|^2
\le2L_S^2\big(\operatorname{dist}(x^k,C)^2+\tau D_k\big)
\le2L_S^2(1+\tau/A)V_k.
$$

这里当 $\tau=0$ 时第二项取零；当 $\tau\ge1$ 时 $D_k\le H_k\le V_k/A$。由块增量的条件平方估计，

$$
\mathbb E\|\Delta^k\|^2\le K_0(1-\rho)^k V_0,\qquad
K_0=2\eta^2 P L_S^2(1+\tau/A).
$$

令 $\vartheta=\sqrt{1-\rho}\in(0,1)$。对任意整数 $m>k$，随机变量的 $L^2$ 范数满足 Minkowski 不等式，因此

$$
\big(\mathbb E\|x^m-x^k\|^2\big)^{1/2}
\le\sum_{j=k}^{m-1}\big(\mathbb E\|\Delta^j\|^2\big)^{1/2}
\le\frac{\sqrt{K_0 V_0}}{1-\vartheta}\vartheta^k.
$$

在 $m\to\infty$ 时由几乎处处收敛及 Fatou 得

$$
\mathbb E\|x^\infty-x^k\|^2
\le\frac{K_0V_0}{(1-\vartheta)^2}(1-\rho)^k.
$$

这才是距实际随机极限的末次平方误差界。它不宣称极限是预先指定的不动点或最近点。

进一步，对于任意 $\zeta\in(1-\rho,1)$，Markov 不等式给 $\mathbb P(\|x^\infty-x^k\|^2>\zeta^k)\le C((1-\rho)/\zeta)^k$。右边可求和；Borel–Cantelli 只需这一可和性，不需事件独立，说明几乎每条路径从某个随机时刻起满足 $\|x^\infty-x^k\|^2\le\zeta^k$。这给出了精确区分期望规律和路径规律的结论。

## 128.5 可验证的线性算子误差界及一个实例

设 $T(x)=Bx+b$ 为有限维仿射平均算子，固定点非空。令 $R=I-B$，选定一个固定点 $z$，所以 $S(x)=R(x-z)$，$C=z+\ker R$。将 $x-z$ 正交分解成 $v\in\ker R$ 和 $w\in(\ker R)^\perp$，可知 $\operatorname{dist}(x,C)=\|w\|$。若 $R\ne0$，由奇异值分解，

$$
\|Sx\|=\|Rw\|\ge\sigma_{\min}^+(R)\|w\|,
$$

其中 $\sigma_{\min}^+$ 是最小非零奇异值。因此可取 $\kappa=1/\sigma_{\min}^+(R)$；若 $R=0$ 且不动点非空，则 $b=0,C=X$，误差界对任意 $\kappa>0$ 成立。

举例：对一致线性方程 $Ax=b$，其中 $A\ne0$，取 $T(x)=x-\mu A^\mathsf T(Ax-b)$，$0<\mu<2/\|A\|^2$。令 $\alpha=\mu\|A\|^2/2$，则 $T=(1-\alpha)I+\alpha N$，$N$ 的线性部分为 $I-2A^\mathsf TA/\|A\|^2$，所有本征值均在 $[-1,1]$，所以 $N$ 非扩张，且固定点为方程解集。这里利用一致性：正规方程残差零等价于 $Ax=b$，因为 $Ax-b$ 属于 $\operatorname{ran}A$ 而 $A^\mathsf T(Ax-b)=0$ 又使其与该值域正交。

于是误差界常数为 $\kappa=1/(\mu(\sigma_{\min}^+(A))^2)$。例如 $A=(1,1)$、$b=1$、$\mu=1/2$，有 $\alpha=1/2$、$\kappa=1$、$C=\{x_1+x_2=1\}$。取两标量块等概率，延迟上界 $\tau=1$，步长 $\eta=1/2$ 满足 $2/(1+3/\sqrt2)>1/2$，可用本章线性率。每步仅一个分量沿陈旧读数的正规方程残差更新，极限属于整条解直线；误差界不要求矩阵满列秩，正是这类非唯一解场景中有用的地方。

## 习题

<div data-mb-exercise="ch128-ex01">

证明非扩张算子的不动点集凸，并证明 $M$ 度量最近点投影连续。说明条件历史下为何可选当前最近不动点。

</div>

<div data-mb-exercise="ch128-ex02">

选择本章加强的历史权重，推导联合势函数下降的两个正耗散系数。对于 $\alpha=1/2,B=4$ 均匀抽样、$\tau=2,\eta=1/4$，分别求 $A,\nu,\beta$。

</div>

<div data-mb-exercise="ch128-ex03">

由全局误差界推导 $\rho$ 与末次期望平方距离的线性率；讨论无延迟时的公式及迭代次数界。

</div>

<div data-mb-exercise="ch128-ex04">

不假定不动点唯一，利用实际增量的 $L^2$ 可和性证明到随机极限点的平方误差界，并得到几乎处处的最终几何速度。

</div>

<div data-mb-exercise="ch128-ex05">

对仿射固定点问题证明误差界。继而对一致最小二乘梯度固定点计算平均参数、误差界系数，并对文末两块实例计算具体的 $\rho$。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十八章)
