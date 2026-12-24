# 第九十三章 经验分布 Bootstrap 的条件 L¹ 桥极限

第89至92章利用固定网格和尾积分条件建立了经验 Wasserstein-1 的若干分布极限。若总体分布未知，能否通过从经验分布重新抽样得到可信的随机误差模拟？本章从条件经验过程开始回答这一问题：在实线尾条件下，Bootstrap 的中心化分布函数在 $L^1(\mathbb R)$ 中具有条件 Brownian 桥极限。这一过程层面的结论比只计算某个固定积分更强，但它还不能直接保证非光滑统计量的 Bootstrap 有效。

## 93.1 条件抽样与有限维极限

设 $X_1,\ldots,X_n$ 独立同分布于实概率分布 $\mu$，其分布函数为 $F$，假设

$$
J(F)=\int_{\mathbb R}\sqrt{F(x)(1-F(x))}\,dx<\infty.
$$

沿用 $F_n$ 为经验分布函数。给定原始数据 $\mathcal D_n=(X_1,\ldots,X_n)$，从 $F_n$ 独立有放回抽取 $m=m_n$ 个 Bootstrap 样本，$m_n\to\infty$，但暂不要求 $m_n/n$ 的极限。记经验分布函数为 $F^*_{n,m}$。定义原经验过程与 Bootstrap 过程

$$
U_n=\sqrt n(F_n-F),\qquad V_{n,m}=\sqrt m(F_{n,m}^*-F_n).
$$

用 $\mathbb E_*,\mathbb P_*$ 表示给定 $\mathcal D_n$ 后的条件期望与概率。条件于该数据，$V_{n,m}$ 就是以固定分布函数 $F_n$ 为总体的中心化经验过程。对任意 $x,y\in\mathbb R$，

$$
\mathbb E_*V_{n,m}(x)=0,\qquad
\mathbb E_*[V_{n,m}(x)V_{n,m}(y)]
=F_n(\min(x,y))-F_n(x)F_n(y).
$$

若 $x\le y$，差 $V_{n,m}(y)-V_{n,m}(x)$ 是标准化的区间 $(x,y]$ 计数误差，故其条件方差为 $d_n(1-d_n)$，其中 $d_n=F_n(y)-F_n(x)$。

取有限固定点 $x_1,\ldots,x_k$。由大数定律，原样本轨道上 $F_n(x_j)\to F(x_j)$ 同时几乎处处成立。因此给定这样的轨道，有限维 Bootstrap 向量条件分布收敛到中心 Gaussian 向量，协方差为 $F(\min(x_i,x_j))-F(x_i)F(x_j)$。具体证明可取任意 $a\in\mathbb R^k$，把相应线性组合写成 $m$ 个独立同分布条件中心化变量的标准化和，每项绝对值有仅依赖 $a$ 的统一界。对单项特征函数在 $m^{-1/2}$ 处展开至二阶，误差为 $O_a(m^{-3/2})$，其 $m$ 次幂趋于方差极限的正态特征函数。由 Cramér–Wold 与特征函数连续性定理，得到所述有限维条件极限。即使某些协方差方向退化为零，也同样成立。

## 93.2 有限区间网格的条件控制

给定有限区间 $[a,b]$，分割 $a=x_0<x_1<\cdots<x_k=b$，记最大网格宽度 $\delta$。定义将函数在 $(x_i,x_{i+1}]$ 上替换为 $x_i$ 处读数、在 $[a,b]$ 外置零的阶梯近似 $V^\delta_{n,m}$。边界单点不影响 $L^1$ 范数。由条件增量方差与 Cauchy–Schwarz，

$$
\begin{aligned}
\mathbb E_*\int_a^b|V_{n,m}(x)-V^\delta_{n,m}(x)|dx
&\le\sum_{i=0}^{k-1}(x_{i+1}-x_i)\sqrt{F_n(x_{i+1})-F_n(x_i)}\\
&\le\sqrt{(b-a)\delta}.
\end{aligned}
$$

最后一步因为 $\sum_i(F_n(x_{i+1})-F_n(x_i))\le1$，用带区间长度的 Cauchy–Schwarz 即可。值得强调，此界对全部原样本、Bootstrap 样本量和经验分布都统一成立，不要求总体连续。

令 $B$ 是标准 Brownian 桥，$U(x)=B(F(x))$。它的增量二阶矩满足同样界：若 $x\le y$，则 $\mathbb E|U(y)-U(x)|^2=(F(y)-F(x))(1-(F(y)-F(x)))$。因此其阶梯近似 $U^\delta$ 在 $[a,b]$ 上的期望 $L^1$ 误差也不超过 $\sqrt{(b-a)\delta}$。固定网格下，第93.1节的有限维条件极限通过连续线性阶梯映射，给出 $V^\delta_{n,m}$ 的条件分布收敛到 $U^\delta$。

## 93.3 尾部控制与全局条件分布

点态二阶矩公式给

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

由 Tonelli，所以条件尾误差右端的期望不超过 $J(F)$ 的相应尾积分，令区间扩大到实线便任意小。$U$ 的期望尾误差也受同一尾积分控制。特别地，$U$ 在 $L^1(\mathbb R)$ 中有良定义随机元素：其范数期望有限，且截断过程为可测 $L^1$ 随机元素、截断随区间扩大在 $L^1$ 几乎处处收敛。经验过程同样可测；单个经验阶跃关于样本值的 $L^1$ 差恰等于两样本值的绝对差，再用有限和及固定中心即可。

设对 $L^1(\mathbb R)$ 上的概率 $Q_1,Q_2$，有界 Lipschitz 距离为

$$
d_{\rm BL}(Q_1,Q_2)=
\sup_{\|h\|_\infty\le1,\ \operatorname{Lip}(h)\le1}
\left|\int h\,dQ_1-\int h\,dQ_2\right|.
$$

在可分度量空间上，该距离刻画概率弱收敛。以下条件分布是给定原始数据的随机概率。

**定理（条件 $L^1$ 经验桥极限）。** 若 $J(F)<\infty$，且 $m_n\to\infty$，则

$$
d_{\rm BL}\big(\mathcal L_*(V_{n,m_n}),\mathcal L(U)\big)
\longrightarrow0\quad\text{依概率}.
$$

**证明。** 先固定区间和网格。由有限维条件极限以及阶梯映射的连续性，$d_{\rm BL}(\mathcal L_*(V^\delta_{n,m}),\mathcal L(U^\delta))\to0$ 几乎处处。对所有允许的测试函数，原过程和阶梯过程的期望差绝对值均受其 $L^1$ 误差期望控制，因此由三角不等式，

$$
\begin{aligned}
d_{\rm BL}(\mathcal L_*(V_{n,m}),\mathcal L(U))
\le{}&d_{\rm BL}(\mathcal L_*(V^\delta_{n,m}),\mathcal L(U^\delta))
+2\sqrt{(b-a)\delta}\\
&+\int_{\mathbb R\setminus[a,b]}\sqrt{F_n(1-F_n)}\,dx
+\int_{\mathbb R\setminus[a,b]}\sqrt{F(1-F)}\,dx .
\end{aligned}
$$

给定任意误差阈值与概率容差，先扩大区间，使最后一项足够小并由 Markov 不等式使随机尾项超出阈值的概率任意小；再在固定区间缩小网格，使第二项小；最后令 $n\to\infty$，固定网格项消失。这便证明依概率的条件分布极限。

这里仅有尾项的期望主控，并没有证明条件分布几乎处处收敛，也不把依概率结论误写成对所有原样本的确定性结论。bootstrap 样本量 $m_n$ 可以小于或大于 $n$，只要它趋无穷即可满足过程层面的极限。

## 93.4 独立副本联合极限及矩预算

原过程 $U_n$ 也在 $L^1$ 中依分布趋于 $U$：证明沿用第89章的有限维中心极限定理，使用第93.2节以 $F$ 代替 $F_n$ 的统一网格误差与 $J(F)$ 尾界，然后对有界 Lipschitz 函数作上述三角逼近。

设 $U'$ 是与 $U$ 独立的同分布副本，则

$$
(U_n,V_{n,m_n})\ \Longrightarrow\ (U,U')\quad(L^1\times L^1).
$$

确实，对乘积空间上任意模和 Lipschitz 常数至多一的测试函数 $H(u,v)$（采用距离 $\|u-u'\|_1+\|v-v'\|_1$），固定第一坐标后仍是允许的第二坐标测试函数。故

$$
\left|\mathbb E H(U_n,V_{n,m})-
\mathbb E\int H(U_n,v)d\mathcal L(U)(v)\right|
\le\mathbb E\,d_{\rm BL}(\mathcal L_*(V_{n,m}),\mathcal L(U))\to0.
$$

右侧距离有界于2，依概率趋零故期望也趋零。再由第一坐标边际收敛，因为 $u\mapsto\int H(u,v)d\mathcal L(U)(v)$ 是同样的有界 Lipschitz 测试函数，即得独立副本联合极限。

此外，Minkowski 积分不等式给 $\|\|U_n\|_1\|_{L^2(\mathbb P)}\le J(F)$。对 Bootstrap 过程也有精确量级的二阶预算：

$$
\big(\mathbb E\|V_{n,m}\|_1^2\big)^{1/2}
\le\int_\mathbb R \big(\mathbb E\mathbb E_*|V_{n,m}(x)|^2\big)^{1/2}dx
=\sqrt{1-1/n}\,J(F).
$$

这些结论下一章用于区分普通 Bootstrap 和非光滑方向统计量的改良 Bootstrap，并控制它们的实际随机误差。

## 习题

<div data-mb-exercise="ch93-ex01">

条件于数据，逐项计算 Bootstrap 经验过程的均值和协方差，再推出 $x\le y$ 的增量方差公式。

</div>
<div data-mb-exercise="ch93-ex02">

详细核对网格误差的 Cauchy–Schwarz 步骤，说明为什么统一界不依赖经验分布中的跳点个数。

</div>
<div data-mb-exercise="ch93-ex03">

计算 $\mathbb E[F_n(x)(1-F_n(x))]$，由此证明正文的 Bootstrap 二阶矩预算以及条件尾误差依概率可控。

</div>
<div data-mb-exercise="ch93-ex04">

给定原数据的有限网格分布函数值收敛到总体取值，使用有界三阶余项写出条件特征函数的展开，证明任意固定线性组合的条件正态极限（包括零方差情形）。

</div>
<div data-mb-exercise="ch93-ex05">

根据条件有界 Lipschitz 极限证明独立副本联合极限。解释为什么仅有 Bootstrap 过程的无条件边际极限与原过程边际极限，不能一般推出独立联合极限。

</div>

[本章习题解答](SOLUTIONS.md#第九十三章)
