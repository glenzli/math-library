# 第九十一章　经验 Wasserstein-1 距离对固定目标的方向极限

第89、90章考察总体与其经验测度之间的 Wasserstein-1 距离，此时总体距离为零，极限是 Gaussian 桥的绝对值积分。若比较的是另一个固定目标分布，总体距离可能已经非零。此时必须对距离中心化，而极限在两个分布函数不同处为线性的 Gaussian 项，在它们相等处仍为绝对值项。本章利用绝对值函数的单侧方向展开与经验网格误差证明这一混合型极限。

## 91.1 距离中心化与点态方向展开

设实概率测度 $\mu,\nu$ 具有有限一阶矩，分布函数分别为 $F,G$。从 $\mu$ 独立抽样得到 $\mu_n$、经验分布函数 $F_n$。记

$$
D(x)=F(x)-G(x),\qquad
U_n(x)=\sqrt n(F_n(x)-F(x)),\qquad t_n=n^{-1/2}.
$$

假设第90章尾条件 $J(F)=\int_\mathbb R\sqrt{F(1-F)}dx<\infty$（固定目标 $\nu$ 不需要相应条件，因为它没有抽样误差）。一维运输公式给

$$
Z_n=\sqrt n(W_1(\mu_n,\nu)-W_1(\mu,\nu))
=\int_\mathbb R \psi_{t_n}(D(x),U_n(x))dx,
$$

其中 $\psi_t(a,u)=(|a+t u|-|a|)/t$ 对 $t>0$ 定义。令单侧方向函数

$$
\psi_0(a,u)=\begin{cases}
\operatorname{sgn}(a)u,&a\ne0,\\
|u|,&a=0 .
\end{cases}
$$

它和 $\psi_t(a,\cdot)$ 都是关于 $u$ 的 $1$-Lipschitz 映射，且绝对值不超过 $|u|$。若 $a=0$，两者恰好相同；若 $a\ne0$ 且 $t|u|<|a|$，$a+t u$ 与 $a$ 同号，也有精确相等。故

$$
|\psi_t(a,u)-\psi_0(a,u)|
\le2|u|\mathbf1_{\{0<|a|\le t|u|\}}.
$$

这里是 $t\downarrow0$ 的单侧方向导数：在零点不能用普通线性微分替代。

## 91.2 方向展开的整体误差

由第89章，$\mathbb E|U_n(x)|^2=F(x)(1-F(x))$，并由第90章四阶矩计算 $\sup_{n,x}\mathbb E|U_n(x)|^4\le4$。记

$$
e_n(x)=\psi_{t_n}(D(x),U_n(x))-\psi_0(D(x),U_n(x)).
$$

对固定 $x$，如果 $D(x)=0$，误差为零；否则由上一节，

$$
\mathbb E|e_n(x)|^2\le4\mathbb E[|U_n(x)|^2
 \mathbf1_{\{|U_n(x)|\ge |D(x)|/t_n\}}]
\le \frac{4t_n^2}{|D(x)|^2}\mathbb E|U_n(x)|^4\to0.
$$

另一方面，不论 $D(x)$ 的值如何，$\|e_n(x)\|_{L^2}\le2\sqrt{F(x)(1-F(x))}$。由 $J(F)<\infty$ 及支配收敛，Minkowski 积分不等式给

$$
\left\|Z_n-\int_\mathbb R\psi_0(D(x),U_n(x))dx\right\|_{L^2}
\le \int_\mathbb R\|e_n(x)\|_{L^2}dx\longrightarrow0.
$$

这允许 $D(x)$ 的非零值任意接近零，不要求分布函数之间有一致分离，也不要求其相等点集具有规则边界。

## 91.3 方向函数积分的桥极限

令 $B$ 为标准 Brownian 桥，$U(x)=B(F(x))$。定义

$$
Z=\int_{\{D\ne0\}}\operatorname{sgn}(D(x))U(x)dx+
\int_{\{D=0\}}|U(x)|dx.
$$

该随机积分绝对可积且在 $L^2$ 中，因为 $\int_\mathbb R\|U(x)\|_2dx=J(F)<\infty$。为证明收敛，先固定有限区间 $[a,b]$，用第89章的网格 $a=x_0<\cdots<x_m=b$ 替换 $U_n(x)$ 为各小区间上的 $U_n(x_j)$。方向函数的 $1$-Lipschitz 性保证 $L^2$ 积分误差不超过 $\sqrt{(b-a)\delta}$，Gaussian 桥的误差具有同一界。这里不需要同时离散化 $D(x)$：在网格上仍保留精确的相等与不等集合。

对固定网格，近似积分可写成有界系数的连续函数

$$
\sum_j\left(A_j U_n(x_j)+C_j|U_n(x_j)|\right),\qquad
A_j=\int_{[x_j,x_{j+1})\cap\{D\ne0\}}\operatorname{sgn}(D(x))dx,\quad
C_j=|[x_j,x_{j+1})\cap\{D=0\}|,
$$

其中最后的竖线表示 Lebesgue 长度。第89章有限维中心极限定理因此给近似积分的分布收敛。先令 $n\to\infty$，再将网格加细，由有界 Lipschitz 测试即可获得区间上的方向积分极限。最后，区间外的方向积分的 $L^2$ 范数都由 $J(F)$ 的尾积分控制，令区间增至全实轴得到整体收敛。结合第91.2节误差趋零，

$$
\boxed{Z_n\ \Longrightarrow\ Z.}
$$

## 91.4 正态情形、非线性情形及期望

在 $\{D=0\}$ 上若 $\int_{\{D=0\}}\sqrt{F(1-F)}dx=0$，则绝对值项几乎处处为零（其期望为零）。剩下的线性积分是中心 Gaussian 随机变量：可通过截断及网格线性组合在 $L^2$ 中逼近，每个组合是 Gaussian，其方差收敛，故极限也 Gaussian，允许方差零。利用协方差核及 Fubini，方差为

$$
\operatorname{Var}Z=\int_{\mathbb R^2}
h(x)h(y)\,[F(\min(x,y))-F(x)F(y)]dx\,dy,
$$

其中 $h(x)=\operatorname{sgn}(D(x))\mathbf1_{\{D\ne0\}}$。绝对可积性由协方差 Cauchy–Schwarz 上界 $\sqrt{F(x)(1-F(x))F(y)(1-F(y))}$ 和 $J(F)<\infty$ 保证。

一般情况下，仅有 $D$ 不处处为零不足以得到正态极限；如果相等集合上的桥有正平均绝对波动，必须保留非线性项。尤其 $F=G$ 时退化为第90章的非负桥积分。由 $|Z_n|\le\int|U_n|$ 和第90章的 $L^2$ 上界，$(Z_n)$ 一阶均匀可积。其极限期望可写成

$$
\lim_{n\to\infty}\mathbb EZ_n
=\mathbb EZ=\sqrt{\frac2\pi}\int_{\{D=0\}}\sqrt{F(x)(1-F(x))}\,dx.
$$

线性部分均值为零。一般非零的中心化偏差来自分布函数相等的区域，而非来自对距离做传统光滑 Taylor 展开。下一章将推导双样本比较。

## 习题

<div data-mb-exercise="ch91-ex01">

证明 $\psi_t(a,u)$ 与 $\psi_0(a,u)$ 关于 $u$ 的 Lipschitz 常数均至多一，并证明第91.1节的点态方向误差界。

</div>
<div data-mb-exercise="ch91-ex02">

详细证明第91.2节的 $L^2$ 整体方向展开误差趋零，说明为何不需要假设 $|F-G|$ 在不相等集合有正常数下界。

</div>
<div data-mb-exercise="ch91-ex03">

设 $\mu=p\delta_0+(1-p)\delta_1$、$\nu=q\delta_0+(1-q)\delta_1$，$0<p,q<1$。用二项中心极限定理计算 $Z_n$ 的极限，并分别核对 $p=q$ 与 $p\ne q$。

</div>
<div data-mb-exercise="ch91-ex04">

设 $\mu$ 为 $[0,1]$ 均匀分布而目标 $\nu=\delta_0$。证明极限为中心正态，且方差为 $1/12$，可通过样本均值或桥积分两种方式验证。

</div>
<div data-mb-exercise="ch91-ex05">

设三个点 $0,1,2$ 上 $\mu$ 的概率为 $(1/3,1/3,1/3)$，$\nu$ 为 $(1/3,1/2,1/6)$。写出 $Z$ 的线性和绝对值项，求其期望，并解释为何不能只作普通线性化。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
