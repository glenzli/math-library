# 第九十三章　经验分布函数自助法的条件 L¹ 布朗桥极限

本章研究经验分布函数自助法（Bootstrap）的条件过程极限。在有限尾积分条件下，中心化的自助经验分布函数在 $L^1(\mathbb R)$ 中具有条件布朗桥极限。该过程极限亦可用于构造原经验过程与自助过程的独立副本联合极限，但非光滑统计量的自助法一致性仍需另外证明。

## 93.1 条件重抽样与有限维条件极限

设 $X_1,\ldots,X_n$ 独立同分布于实直线上的概率分布 $\mu$，其分布函数为 $F$，假设

$$
J(F)=\int_{\mathbb R}\sqrt{F(x)(1-F(x))}\,dx<\infty.
$$

该尾积分条件蕴含一阶绝对矩有限：在充分靠左的尾部区域 $F\le1/2$ 时 $F\le\sqrt{F(1-F)}$，在右尾 $F\ge1/2$ 时 $1-F\le\sqrt{F(1-F)}$；两侧尾概率的积分均有限，故由尾积分公式有 $\mathbb E|X_1|<\infty$。仍记 $F_n$ 为原样本的经验分布函数。给定原始数据 $\mathcal D_n=(X_1,\ldots,X_n)$，从分布函数为 $F_n$ 的经验测度独立有放回地抽取 $m=m_n$ 个自助样本，$m_n\to\infty$，不要求 $m_n/n$ 的极限。记经验分布函数为 $F^*_{n,m}$。定义原经验过程与自助过程

$$
U_n=\sqrt n(F_n-F),\qquad V_{n,m}=\sqrt m(F_{n,m}^*-F_n).
$$

用 $\mathbb E_*,\mathbb P_*$ 表示给定 $\mathcal D_n$ 后的条件期望与概率。给定该数据时，$V_{n,m}$ 为以固定分布函数 $F_n$ 为总体的中心化经验过程。对任意 $x,y\in\mathbb R$，

$$
\mathbb E_*V_{n,m}(x)=0,\qquad
\mathbb E_*[V_{n,m}(x)V_{n,m}(y)]
=F_n(\min(x,y))-F_n(x)F_n(y).
$$

若 $x\le y$，增量 $V_{n,m}(y)-V_{n,m}(x)$ 是区间 $(x,y]$ 的计数偏差除以样本量平方根，故其条件方差为 $d_n(1-d_n)$，其中 $d_n=F_n(y)-F_n(x)$。

取有限固定点 $x_1,\ldots,x_k$。把原数据取为同一独立同分布无限样本序列的前 $n$ 项。由强大数定律，对该序列有 $F_n(x_j)\to F(x_j)$ 同时几乎必然成立。因此固定满足上述收敛的原样本序列后，有限维自助经验向量条件分布收敛到中心高斯向量，协方差为 $F(\min(x_i,x_j))-F(x_i)F(x_j)$。证明时取任意 $a\in\mathbb R^k$，把相应线性组合写成 $m$ 个条件独立同分布、均值为零的随机变量之和经平方根尺度归一化，每项绝对值有仅依赖 $a$ 的一致上界。对单项特征函数在 $m^{-1/2}$ 处展开至二阶，误差为 $O_a(m^{-3/2})$，其 $m$ 次幂趋于以相应方差极限为方差的中心正态特征函数。由 Cramér–Wold 与特征函数连续性定理，得到所述有限维条件极限。该结论包括协方差矩阵奇异的退化情形。

## 93.2 有限区间上的统一条件网格误差界

给定有限区间 $[a,b]$，分割 $a=x_0<x_1<\cdots<x_k=b$，记最大网格宽度 $\delta$。定义将函数在 $(x_i,x_{i+1}]$ 上替换为其在 $x_i$ 处的函数值、在 $[a,b]$ 外定义为零的阶梯近似 $V^\delta_{n,m}$。分割端点不影响 $L^1$ 范数。由条件增量方差与 Cauchy–Schwarz，

$$
\begin{aligned}
\mathbb E_*\int_a^b|V_{n,m}(x)-V^\delta_{n,m}(x)|dx
&\le\sum_{i=0}^{k-1}(x_{i+1}-x_i)\sqrt{F_n(x_{i+1})-F_n(x_i)}\\
&\le\sqrt{(b-a)\delta}.
\end{aligned}
$$

最后一步利用 $\sum_i(F_n(x_{i+1})-F_n(x_i))\le1$，应用以区间长度为权的 Cauchy–Schwarz 不等式。该界对原样本、重抽样样本量和经验分布一致成立，不要求总体连续。

令 $B$ 是标准布朗桥，$U(x)=B(F(x))$。它的增量二阶矩满足同样界：若 $x\le y$，则 $\mathbb E|U(y)-U(x)|^2=(F(y)-F(x))(1-(F(y)-F(x)))$。因此其阶梯近似 $U^\delta$ 在 $[a,b]$ 上的期望 $L^1$ 误差也不超过 $\sqrt{(b-a)\delta}$。对固定网格，第93.1节的有限维条件极限经连续线性阶梯映射得到 $V^\delta_{n,m}$ 的条件分布收敛到 $U^\delta$。

## 93.3 条件尾积分估计与条件弱收敛

由点态二阶矩公式及 Cauchy–Schwarz 不等式可得

$$
\mathbb E_*\int_{\mathbb R\setminus[a,b]}|V_{n,m}(x)|dx
\le\int_{\mathbb R\setminus[a,b]}\sqrt{F_n(x)(1-F_n(x))}\,dx.
$$

对原始数据取期望，利用 Cauchy–Schwarz 和经验计数二项分布，有

$$
\mathbb E\sqrt{F_n(x)(1-F_n(x))}
\le\sqrt{\mathbb E[F_n(x)(1-F_n(x))]}
=\sqrt{(1-1/n)F(x)(1-F(x))}.
$$

由 Tonelli 定理，条件尾误差上界的期望不超过 $J(F)$ 的相应尾积分，该积分随区间扩大至实直线而趋于零。$U$ 的期望尾误差也受同一尾积分控制。特别地，$U$ 是 $L^1(\mathbb R)$ 上良定义的随机元素：其范数期望有限，且截断过程由连续布朗桥路径经固定的连续映射（按 $F$ 复合，再限制于有界区间，映射的 $L^1$ 范数差受区间长度乘一致范数差控制）得到，故为可测 $L^1$ 随机元素、截断随区间扩大在 $L^1$ 几乎处处收敛。经验过程同样可测；两个样本值确定的示性阶梯函数的 $L^1$ 距离恰等于两样本值的绝对差，取原点处的示性阶梯函数作参照，每个样本阶梯函数与它的差属于 $L^1$，且随样本值在 $L^1$ 中连续。由一阶矩有限，总体分布函数与该参照之差也属于 $L^1$；有限和与减去固定中心保留可测性。给定重抽样的各样本编号，自助过程同样由有限个样本阶梯差的和构成，故条件分布是可测的随机概率测度。

设对 $L^1(\mathbb R)$ 上的 Borel 概率测度 $Q_1,Q_2$，有界 Lipschitz 距离为

$$
d_{\rm BL}(Q_1,Q_2)=
\sup_{\|h\|_\infty\le1,\ \operatorname{Lip}(h)\le1}
\left|\int h\,dQ_1-\int h\,dQ_2\right|.
$$

在可分度量空间上，该距离刻画概率弱收敛。以下条件分布均指给定原始数据的随机概率测度；由于 $L^1(\mathbb R)$ 可分且完备，有界 Lipschitz 距离可测（重抽样条件分布也可直接表示为有限个样本编号组合的概率混合）。

**定理（条件 $L^1$ 经验桥极限）。** 若 $J(F)<\infty$，且 $n\to\infty$、$m_n\to\infty$，则

$$
d_{\rm BL}\big(\mathcal L_*(V_{n,m_n}),\mathcal L(U)\big)
\longrightarrow0\quad\text{依概率}.
$$

**证明。** 先固定区间和网格。由有限维条件极限以及阶梯映射的连续性，$d_{\rm BL}(\mathcal L_*(V^\delta_{n,m}),\mathcal L(U^\delta))\to0$ 几乎处处。对所有允许的测试函数，经验过程的条件期望差及极限过程的无条件期望差之绝对值均不超过相应 $L^1$ 近似误差的期望，因此由三角不等式，

$$
\begin{aligned}
d_{\rm BL}(\mathcal L_*(V_{n,m}),\mathcal L(U))
\le{}&d_{\rm BL}(\mathcal L_*(V^\delta_{n,m}),\mathcal L(U^\delta))
+2\sqrt{(b-a)\delta}\\
&+\int_{\mathbb R\setminus[a,b]}\sqrt{F_n(1-F_n)}\,dx
+\int_{\mathbb R\setminus[a,b]}\sqrt{F(1-F)}\,dx .
\end{aligned}
$$

给定任意正误差阈值及正概率容差，先取充分大的有限区间，控制最后一项，并借助 Markov 不等式控制随机尾项超过给定阈值的概率；再固定区间取充分小的网格宽度以控制第二项；最后令 $n\to\infty$，固定网格项消失。即得依概率的条件分布极限。

此处使用的是随机尾项的期望上界，并没有证明条件分布几乎处处收敛，该结论也不是对所有给定原样本均成立的确定性收敛结论。自助样本量 $m_n$ 可以小于或大于 $n$，只需趋于无穷即可得到上述过程极限。

## 93.4 独立副本联合极限与二阶矩上界

原过程 $U_n$ 也在 $L^1$ 中依分布趋于 $U$：证明利用第89章的有限维中心极限定理，使用第93.2节以 $F$ 代替 $F_n$ 的统一网格误差与 $J(F)$ 尾界，然后对有界 Lipschitz 函数应用相同的三角不等式估计。

设 $U'$ 是与 $U$ 独立的同分布副本，则

$$
(U_n,V_{n,m_n})\ \Longrightarrow\ (U,U')\quad(L^1\times L^1).
$$

确实，对乘积空间上任意绝对值上界与 Lipschitz 常数均至多一的测试函数 $H(u,v)$（采用距离 $\|u-u'\|_1+\|v-v'\|_1$），固定第一坐标后仍是允许的第二坐标测试函数，且 $U_n$ 对原始数据可测。故

$$
\left|\mathbb E H(U_n,V_{n,m})-
\mathbb E\int H(U_n,v)d\mathcal L(U)(v)\right|
\le\mathbb E\,d_{\rm BL}(\mathcal L_*(V_{n,m}),\mathcal L(U))\to0.
$$

右端的随机距离不超过二，依概率趋零故期望也趋零。再由第一坐标的边际弱收敛，因为 $u\mapsto\int H(u,v)d\mathcal L(U)(v)$ 是同样的有界 Lipschitz 测试函数，即得独立副本联合极限。

此外，Minkowski 积分不等式给 $\|\|U_n\|_1\|_{L^2(\mathbb P)}\le J(F)$。对自助过程也有下列二阶矩上界：

$$
\big(\mathbb E\|V_{n,m}\|_1^2\big)^{1/2}
\le\int_\mathbb R \big(\mathbb E\mathbb E_*|V_{n,m}(x)|^2\big)^{1/2}dx
=\sqrt{1-1/n}\,J(F).
$$

下一章将利用这些过程极限和矩上界，研究普通自助法的一致性判据及非光滑方向统计量的修正自助法。

## 93.5 习题

<div data-mb-exercise="ch93-ex01">

给定原数据时，逐项计算自助经验过程的均值和协方差，再推出 $x\le y$ 的增量方差公式。

</div>
<div data-mb-exercise="ch93-ex02">

详细核对网格误差的 Cauchy–Schwarz 步骤，说明为什么统一界不依赖经验分布中的跳跃点数目。

</div>
<div data-mb-exercise="ch93-ex03">

计算 $\mathbb E[F_n(x)(1-F_n(x))]$，由此证明正文的自助法二阶矩上界以及条件尾误差依概率可控。

</div>
<div data-mb-exercise="ch93-ex04">

给定原数据的有限网格分布函数值收敛到总体取值，使用有界三阶余项写出条件特征函数的展开，证明任意固定线性组合的条件正态极限（包括零方差情形）。

</div>
<div data-mb-exercise="ch93-ex05">

根据条件有界 Lipschitz 极限证明独立副本联合极限。解释为什么仅有自助过程的无条件边际极限与原过程边际极限，一般不能推出独立联合极限。

</div>

[本章习题解答](SOLUTIONS.md#第九十三章)
