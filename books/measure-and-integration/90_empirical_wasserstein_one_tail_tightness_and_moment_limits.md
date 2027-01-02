# 第九十章　经验 Wasserstein-1 距离的紧性判据与矩收敛

本章在有限一阶矩假设下讨论无界支撑总体的经验 Wasserstein-1 距离。建立一个关于分布函数的可积性条件，并证明该条件等价于乘以样本量平方根的经验距离族紧。在该条件下，进一步证明期望和二阶矩收敛并计算若干具体分布的极限常数。

## 90.1 尾积分条件与分布收敛的充分性

沿用第89章 $F,F_n,G_n,V_n=\sqrt n W_1(\mu_n,\mu)$，假设 $\mu$ 有有限一阶矩。定义下列可取无穷值的 Lebesgue 积分

$$
J(F)=\int_{\mathbb R}\sqrt{F(x)(1-F(x))}\,dx.
$$

对每个 $x$，中心化经验过程 $G_n(x)$ 的方差精确等于 $F(x)(1-F(x))$，同时，布朗桥 $B(F(x))$ 的方差也等于此值。因此对任意 Borel 集 $A\subset\mathbb R$，

$$
\left\|\int_A|G_n(x)|dx\right\|_2\le\int_A\sqrt{F(x)(1-F(x))}\,dx.
$$

依据同样的 Minkowski 积分不等式，布朗桥积分亦满足该上界（对经验过程及布朗桥，均可先在有界区间截断，再对非负积分及其平方应用单调收敛定理）。若 $J(F)<\infty$，尾部区域 $A=\mathbb R\setminus[-R,R]$ 的上界随 $R\to\infty$ 趋零，且对 $n$ 一致。特别地，全空间上的桥积分 $V=\int_{\mathbb R}|B(F(x))|dx$ 属于 $L^2$，$\|V_n\|_2,\|V\|_2\le J(F)$。

结合第89章有限区间的分布收敛、上述尾积分的一致趋零性质，对任意有界 Lipschitz 测试函数以 Lipschitz 常数乘尾部 $L^2$ 范数控制截断误差（先截断、再令样本量趋无穷、最后令 $R\to\infty$），可得

$$
\boxed{\sqrt n W_1(\mu_n,\mu)\ \Longrightarrow\ \int_{\mathbb R}|B(F(x))|dx}
\quad(J(F)<\infty).
$$

这一充分条件与分布函数是否连续无关。

## 90.2 期望收敛与尾积分条件的必要性

对于任意固定 $x$，一维中心极限定理给 $G_n(x)\Rightarrow N(0,F(x)(1-F(x)))$。其二阶矩有统一界，所以绝对值族均匀可积，进而

$$
\mathbb E|G_n(x)|\longrightarrow \sqrt{\frac2\pi}\sqrt{F(x)(1-F(x))}.
$$

特别地，当 $F(x)$ 等于零或一时，两侧均为零。若 $J(F)<\infty$，借助 $\mathbb E|G_n(x)|\le\sqrt{F(x)(1-F(x))}$，由 Tonelli 定理及支配收敛定理得到

$$
\lim_{n\to\infty}\sqrt n\,\mathbb E W_1(\mu_n,\mu)
=\mathbb EV=\sqrt{\frac2\pi}J(F).
$$

若 $J(F)=\infty$，则对非负函数 $\mathbb E|G_n(x)|$ 使用 Fatou 引理，得 $\liminf_n \mathbb EV_n=\infty$，即期望趋于无穷。故 $\sup_n\sqrt n\,\mathbb EW_1<\infty$ 当且仅当 $J(F)<\infty$（每个 $\mathbb EW_1$ 仍有限，因为由三角不等式经原点点质量耦合可得期望至多 $2\int|x|d\mu(x)$）。期望趋于无穷本身不蕴含分布族不紧，后者还需下节证明。

## 90.3 紧性的必要条件

假设 $J(F)=\infty$。令 $J_R=\int_{-R}^R\sqrt{F(1-F)}dx$，$V_R=\int_{-R}^R|B(F(x))|dx$。根据前述计算

$$
\mathbb EV_R=\sqrt{2/\pi}\,J_R,\qquad
\mathbb EV_R^2\le J_R^2.
$$

对于任意非负随机变量 $Y\in L^2$、$\mathbb EY>0$，应用 Cauchy–Schwarz 不等式可得

$$
\mathbb EY\le\tfrac12\mathbb EY+
\|Y\|_2\,\mathbb P(Y>\tfrac12\mathbb EY)^{1/2},
$$

因此 $\mathbb P(Y>\mathbb EY/2)\ge(\mathbb EY)^2/(4\mathbb EY^2)$。应用到 $Y=V_R$（取 $J_R>0$），得到

$$
\mathbb P\big(V_R>\tfrac12\sqrt{2/\pi}J_R\big)\ge1/(2\pi).
$$

对任意固定阈值 $K>0$，由于 $J_R\to\infty$，可先选取 $R$ 使该半均值严格大于 $K$，则 $\mathbb P(V_R>K)\ge1/(2\pi)$。由第89章局部收敛与 Portmanteau 定理在开集 $(K,\infty)$ 上的不等式，

$$
\liminf_{n\to\infty}\mathbb P(V_n>K)
\ge\liminf_n\mathbb P(V_n[-R,R]>K)
\ge\mathbb P(V_R>K)\ge\frac1{2\pi}.
$$

由于该正下界与 $K$ 无关，$(V_n)$ 不紧。反之，$J(F)<\infty$ 时，统一二阶矩上界通过 Markov 不等式蕴含紧性。所以 $J(F)<\infty$ 与紧性等价。此处的必要性只给足以排除紧性的尾概率下界，并未声称 $V_n\to\infty$ 依概率成立。

## 90.4 二阶矩收敛及例子

在 $J(F)<\infty$ 情形，要得到二阶矩极限，不能仅依据分布收敛及二阶矩有界，还需控制尾部积分。固定区间 $[a,b]$。对固定 $x$，写 $G_n(x)=n^{-1/2}\sum_{i=1}^nY_i$，其中 $Y_i=\mathbf1_{\{X_i\le x\}}-F(x)$ 独立、零均值且绝对值至多一。展开四阶矩可得

$$
\mathbb E G_n(x)^4
=n^{-1}\mathbb EY_1^4+3(1-1/n)(\mathbb EY_1^2)^2\le4 .
$$

由 Minkowski，$\|V_n[a,b]\|_4\le4^{1/4}(b-a)$。因此由上述四阶矩一致有界性可知，局部统计量的平方构成均匀可积族，结合第89章的分布收敛，其二阶矩收敛至桥积分的二阶矩。再取 $[a,b]=[-R,R]$ 并逐步扩大区间，利用第90.1节的统一 $L^2$ 尾界及 $|\|V_n\|_2-\|V_n[-R,R]\|_2|\le\|V_n-V_n[-R,R]\|_2$，得到

$$
\mathbb EV_n^2\longrightarrow\mathbb EV^2,\qquad
\operatorname{Var}V_n\longrightarrow\operatorname{Var}V.
$$

例如，若 $\mu$ 为 $[0,1]$ 上均匀分布，$J(F)=\int_0^1\sqrt{x(1-x)}dx=\pi/8$，所以 $\sqrt n\,\mathbb E W_1\to\sqrt{2\pi}/8$。若总体为参数 $\alpha>0$ 的 Pareto 分布，$F(x)=0$ 当 $x<1$，$F(x)=1-x^{-\alpha}$ 当 $x\ge1$，有限一阶矩等价于 $\alpha>1$。当 $x$ 充分大时 $\sqrt{F(x)(1-F(x))}\asymp x^{-\alpha/2}$，故样本量平方根缩放后紧性的条件恰为 $\alpha>2$；$1<\alpha\le2$ 时虽然 Wasserstein-1 距离有限，按样本量平方根缩放后的距离族却不紧。更一般地，对任意 $\epsilon>0$，有限 $2+\epsilon$ 阶矩通过 Markov 尾界蕴含 $J(F)<\infty$，而有限二阶矩本身未必足够。

## 90.5 习题

<div data-mb-exercise="ch90-ex01">

证明若总体有有限 $2+\epsilon$ 阶绝对矩（$\epsilon>0$），则 $J(F)<\infty$。分别处理正、负两侧尾部。

</div>
<div data-mb-exercise="ch90-ex02">

计算 $[0,1]$ 均匀分布的 $J(F)$（可用三角代换），并求 $\sqrt n\,\mathbb EW_1$ 的精确极限常数。

</div>
<div data-mb-exercise="ch90-ex03">

对总体仅在 $0,2$ 两点有质量 $1/4,3/4$ 的例子，求 $J(F)$、极限期望及极限二阶矩。

</div>
<div data-mb-exercise="ch90-ex04">

构造一个集中于非负半轴的总体分布，尾概率在充分大的 $x$ 上等于 $x^{-2}(\log x)^{-2}$，证明它有有限二阶矩而 $J(F)$ 发散。说明该反例的样本量平方根缩放后的结论。

</div>
<div data-mb-exercise="ch90-ex05">

不使用任何高斯集中不等式，证明第90.3节的尾概率统一正下界，并解释为何它只能直接说明统计量分布族不紧，而非依概率趋于无穷。

</div>

[本章习题解答](SOLUTIONS.md#第九十章)
