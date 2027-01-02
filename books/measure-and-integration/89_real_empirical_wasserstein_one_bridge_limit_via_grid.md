# 第八十九章　实直线上经验 Wasserstein-1 距离的布朗桥积分极限

本章研究实直线上经验 Wasserstein-1 距离的极限分布。在有限区间上，将经验分布函数中心化并乘以样本量的平方根，其绝对值积分依分布收敛于布朗桥经总体分布函数复合后的绝对值积分。证明利用有限维中心极限定理以及积分阶梯近似的统一均方误差界，不依赖完整经验过程的函数空间极限定理。

## 89.1 经验分布函数与积分距离

设 $X_1,X_2,\ldots$ 为服从实直线上的概率测度 $\mu$ 的独立同分布随机变量，其分布函数为 $F$。记

$$
\mu_n=\frac1n\sum_{i=1}^n\delta_{X_i},\qquad
F_n(x)=\frac1n\sum_{i=1}^n\mathbf1_{\{X_i\le x\}},\qquad
G_n(x)=\sqrt n(F_n(x)-F(x)).
$$

假定 $\int |x|\mu(dx)<\infty$，于是每个经验测度几乎必然有有限一阶矩。由第45、81章的一维最优单调耦合，

$$
W_1(\mu_n,\mu)=\int_{\mathbb R}|F_n(x)-F(x)|\,dx.
$$

该等式亦可由分位数耦合直接证明：对两个实数 $u,v$，距离 $|u-v|$ 等于 $\int_{\mathbb R}|\mathbf1_{\{u\le x\}}-\mathbf1_{\{v\le x\}}|dx$；在共同均匀随机变量确定的分位数耦合下，两个示性函数对应的事件分别是以零为起点、长度为 $F_n(x),F(x)$ 的区间，因而两事件对称差的概率恰为 $|F_n(x)-F(x)|$，应用 Tonelli 即得。

经验过程（由可测示性函数构成）及连续版本的布朗桥与总体分布函数的复合过程均对随机样本与空间坐标联合可测，因而下列非负积分定义可测随机变量。定义统计量 $V_n=\sqrt n W_1(\mu_n,\mu)=\int_{\mathbb R}|G_n(x)|dx$。先考察有限区间 $[a,b]$ 上的局部统计量 $V_n[a,b]=\int_a^b|G_n(x)|dx$。

## 89.2 有限维高斯极限

设 $B(t)$ 是标准布朗桥，即具有连续样本路径、零均值及协方差

$$
\mathbb E[B(s)B(t)]=\min(s,t)-st,\qquad 0\le s,t\le1
$$

的高斯过程。可取 $B(t)=M(t)-tM(1)$，其中 $M$ 为标准布朗运动。记 $G(x)=B(F(x))$。对于任意固定 $x_1,\ldots,x_m$，$G_n(x_j)$ 是独立有界随机向量中心化和的相应分量，并按样本量平方根归一化。单个观测向量的协方差为

$$
\operatorname{Cov}(\mathbf1_{\{X\le x_i\}},\mathbf1_{\{X\le x_j\}})
=F(\min(x_i,x_j))-F(x_i)F(x_j).
$$

该式为 $(G(x_i),G(x_j))$ 的协方差。由有限维中心极限定理（独立同分布向量有界，允许奇异协方差，包括退化零分量），向量 $(G_n(x_1),\ldots,G_n(x_m))$ 依分布收敛于 $(G(x_1),\ldots,G(x_m))$。该结论在原子处同样成立，不要求 $F$ 连续。

## 89.3 积分阶梯近似的统一均方误差界

取分割 $a=x_0<x_1<\cdots<x_m=b$，网格最大宽度 $\delta=\max_j(x_{j+1}-x_j)$。定义左端点阶梯积分

$$
V_n^\delta=\sum_{j=0}^{m-1}(x_{j+1}-x_j)|G_n(x_j)|.
$$

对 $x_j\le x<x_{j+1}$，经验过程在两点的增量是对应于区间事件 $\{x_j<X_i\le x\}$ 的示性函数中心化后归一化的和。其方差至多 $F(x)-F(x_j)\le F(x_{j+1})-F(x_j)$。由 $\big||u|-|v|\big|\le|u-v|$ 和 Minkowski 积分不等式，

$$
\begin{aligned}
\|V_n[a,b]-V_n^\delta\|_{L^2}
&\le\sum_j (x_{j+1}-x_j)\sqrt{F(x_{j+1})-F(x_j)}\\
&\le\sqrt{(b-a)\sum_j(x_{j+1}-x_j)(F(x_{j+1})-F(x_j))}\\
&\le\sqrt{(b-a)\delta}.
\end{aligned}
$$

第二个不等式为 Cauchy–Schwarz，最后利用分布函数单调性及总增量不超过一。对 $G=B\circ F$ 亦有相同的估计，因为当 $s\le t$ 时 $\mathbb E|B(t)-B(s)|^2=(t-s)(1-(t-s))\le t-s$。记 $V[a,b]=\int_a^b|B(F(x))|dx$、$V^\delta$ 为相应阶梯积分，则 $\|V[a,b]-V^\delta\|_2\le\sqrt{(b-a)\delta}$。

该积分误差界对样本量一致，且只使用分布函数的单调性，不要求连续。因此可以通过有限维中心极限定理和阶梯积分近似证明局部积分的分布收敛。

## 89.4 有限区间上的分布收敛与紧支撑情形

对固定网格，由第89.2节和连续映射定理，$V_n^\delta$ 依分布收敛至 $V^\delta$。对任意有界 Lipschitz 测试函数 $\psi:\mathbb R\to\mathbb R$，记 Lipschitz 常数为 $L$，则

$$
\begin{aligned}
|\mathbb E\psi(V_n[a,b])-\mathbb E\psi(V[a,b])|
\le{}&2L\sqrt{(b-a)\delta}
+|\mathbb E\psi(V_n^\delta)-\mathbb E\psi(V^\delta)|.
\end{aligned}
$$

固定网格先令 $n\to\infty$，再沿最大宽度趋零的一列有限分割令 $\delta\to0$，由有界 Lipschitz 测试刻画弱收敛，

$$
\boxed{\int_a^b|\sqrt n(F_n(x)-F(x))|dx
\ \Longrightarrow\ \int_a^b|B(F(x))|dx.}
$$

若 $\mu$ 支撑于 $[a,b]$，那么几乎必然所有样本均在该区间内，区间外分布函数差为零；同样 $F$ 在区间外为零或一，布朗桥在参数区间的两个端点为零。因此

$$
\sqrt n W_1(\mu_n,\mu)\ \Longrightarrow\ \int_{\mathbb R}|B(F(x))|dx .
$$

例如 $\mu$ 为 $[0,1]$ 上均匀分布，极限为 $\int_0^1|B(t)|dt$。若 $\mu$ 仅在两个点 $u<v$ 上有质量 $p,1-p$，$0<p<1$，极限就是 $(v-u)|B(p)|$，为有显式尺度的半正态随机变量。因此，即使经验分布过程有高斯型有限维极限，Wasserstein 距离作为绝对偏差积分，其极限分布一般并非正态分布。下一章处理非紧支撑的积分尾部及矩极限。

## 89.5 习题

<div data-mb-exercise="ch89-ex01">

从分位数耦合的定义出发，证明一维 $W_1$ 等于两个分布函数差的绝对积分，说明为什么允许原子。

</div>
<div data-mb-exercise="ch89-ex02">

对两个点 $u<v$，计算 $G_n(v)-G_n(u)$ 的方差。对布朗桥计算对应的 $G(v)-G(u)$ 方差，并验证两式相同。

</div>
<div data-mb-exercise="ch89-ex03">

设 $[a,b]$ 长度为3，以 $m$ 个等宽子区间分割。给出有限样本和高斯极限的积分阶梯近似误差 $L^2$ 上界。若要各自不超过 $0.01$，由此误差上界所保证的最小 $m$ 是多少？

</div>
<div data-mb-exercise="ch89-ex04">

设总体分布集中于两个点 $0,2$，概率分别为 $1/4,3/4$。用二项分布直接计算缩放后的 Wasserstein-1 距离的极限分布，核对布朗桥表达式。

</div>
<div data-mb-exercise="ch89-ex05">

设总体支撑在三个点 $-1,0,2$，概率分别为 $1/3,1/3,1/3$。把桥积分写为两个相关正态变量绝对值的加权和，并给出其协方差矩阵。

</div>

[本章习题解答](SOLUTIONS.md#第八十九章)
