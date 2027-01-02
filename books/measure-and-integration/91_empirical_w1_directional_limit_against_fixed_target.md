# 第九十一章　经验 Wasserstein-1 距离对固定目标的方向极限

本章研究经验测度与固定目标测度之间的 Wasserstein-1 距离的中心化极限。由于绝对值函数在零点仅有单侧方向导数，极限在两个总体分布函数不相等的区域为高斯过程的线性积分，而在相等区域包含高斯过程绝对值的积分。证明以方向展开误差的均方控制及有限维网格近似为基础。

## 91.1 距离中心化与绝对值函数的方向导数

设实直线上的概率测度 $\mu,\nu$ 具有有限一阶矩，分布函数分别为 $F,G$。由来自 $\mu$ 的 $n\ge1$ 个独立同分布样本构造 $\mu_n$、经验分布函数 $F_n$。记

$$
D(x)=F(x)-G(x),\qquad
U_n(x)=\sqrt n(F_n(x)-F(x)),\qquad t_n=n^{-1/2}.
$$

假设第90章的尾积分条件 $J(F)=\int_\mathbb R\sqrt{F(1-F)}dx<\infty$（固定目标 $\nu$ 无抽样误差，故不要求其满足相应尾积分条件）。由一维运输距离的分布函数公式可得

$$
Z_n=\sqrt n(W_1(\mu_n,\nu)-W_1(\mu,\nu))
=\int_\mathbb R \psi_{t_n}(D(x),U_n(x))dx,
$$

其中 $\psi_t(a,u)=(|a+t u|-|a|)/t$ 在 $t>0$ 时定义。定义单侧方向导数

$$
\psi_0(a,u)=\begin{cases}
\operatorname{sgn}(a)u,&a\ne0,\\
|u|,&a=0 .
\end{cases}
$$

上述方向函数与 $\psi_t(a,\cdot)$ 都是关于 $u$ 的 $1$-Lipschitz 映射，且两者的绝对值不超过 $|u|$。若 $a=0$，两个函数相等（此处始终取 $t>0$）；若 $a\ne0$ 且 $t|u|<|a|$，$a+t u$ 与 $a$ 同号，两函数值亦相等。故

$$
|\psi_t(a,u)-\psi_0(a,u)|
\le2|u|\mathbf1_{\{0<|a|\le t|u|\}}.
$$

该方向导数对应于 $t\downarrow0$ 的单侧极限；在零点它不是线性函数。

## 91.2 方向展开误差的整体均方控制

由第89章，$\mathbb E|U_n(x)|^2=F(x)(1-F(x))$，由第90章的四阶矩估计又有 $\sup_{n,x}\mathbb E|U_n(x)|^4\le4$。记

$$
e_n(x)=\psi_{t_n}(D(x),U_n(x))-\psi_0(D(x),U_n(x)).
$$

对固定 $x$，如果 $D(x)=0$，误差为零；否则由上一节，

$$
\mathbb E|e_n(x)|^2\le4\mathbb E[|U_n(x)|^2
 \mathbf1_{\{|U_n(x)|\ge |D(x)|/t_n\}}]
\le \frac{4t_n^2}{|D(x)|^2}\mathbb E|U_n(x)|^4\to0.
$$

另一方面，对任意 $D(x)$，$\|e_n(x)\|_{L^2}\le2\sqrt{F(x)(1-F(x))}$。该可积函数对所有 $n$ 给出 $L^2$ 范数的统一主控；由 $J(F)<\infty$、支配收敛定理及 Minkowski 积分不等式，得到

$$
\left\|Z_n-\int_\mathbb R\psi_0(D(x),U_n(x))dx\right\|_{L^2}
\le \int_\mathbb R\|e_n(x)\|_{L^2}dx\longrightarrow0.
$$

该证明允许 $D(x)$ 的非零值任意接近零，也不要求相等集合的边界具有额外正则性。

## 91.3 方向导数积分的极限分布

令 $B$ 为标准布朗桥，$U(x)=B(F(x))$。定义

$$
Z=\int_{\{D\ne0\}}\operatorname{sgn}(D(x))U(x)dx+
\int_{\{D=0\}}|U(x)|dx.
$$

取连续版本的布朗桥与 Borel 分布函数复合，所得过程联合可测；由 Tonelli 和 Minkowski 可知，该随机积分几乎必然绝对收敛，且属于 $L^2$，因为 $\int_\mathbb R\|U(x)\|_2dx=J(F)<\infty$。为证明收敛，先固定有限区间 $[a,b]$，取第89章所用的网格 $a=x_0<\cdots<x_m=b$，记其最大网格宽度为 $\delta$，将 $U_n(x)$ 在各小区间上替换为左端点值 $U_n(x_j)$。方向函数的 $1$-Lipschitz 性保证 $L^2$ 积分误差不超过 $\sqrt{(b-a)\delta}$，布朗桥复合过程的误差具有相同上界。该过程不需离散化 $D(x)$：各网格单元上仍按分布函数的实际相等集和不等集积分。

对固定网格，近似积分为有限维过程向量的下列连续函数（系数仅由总体分布函数决定，绝对值有界于相应区间长度）

$$
\sum_j\left(A_j U_n(x_j)+C_j|U_n(x_j)|\right),\qquad
A_j=\int_{[x_j,x_{j+1})\cap\{D\ne0\}}\operatorname{sgn}(D(x))dx,\quad
C_j=|[x_j,x_{j+1})\cap\{D=0\}|,
$$

其中最后的竖线表示 Lebesgue 长度。由第89章的有限维中心极限定理及连续映射定理可得近似积分的分布收敛。先令 $n\to\infty$，再令网格宽度趋于零，利用有界 Lipschitz 测试函数得到区间上的方向积分极限。最后，区间外的方向积分的 $L^2$ 范数都由 $J(F)$ 的尾积分控制，令区间逐渐扩展至全实直线，得到整体收敛。结合第91.2节误差在 $L^2$ 中趋零、从而依概率趋零及 Slutsky 定理，

$$
\boxed{Z_n\ \Longrightarrow\ Z.}
$$

## 91.4 高斯极限的充分条件与极限期望

若 $\int_{\{D=0\}}\sqrt{F(1-F)}dx=0$，则绝对值项几乎必然为零（该非负随机变量的期望为零）。剩下的线性积分是中心高斯随机变量：可通过截断及网格线性组合在 $L^2$ 中逼近，每个组合为中心高斯随机变量，其方差收敛，故极限仍为高斯随机变量，允许方差为零。利用协方差核及 Fubini，方差为

$$
\operatorname{Var}Z=\int_{\mathbb R^2}
h(x)h(y)\,[F(\min(x,y))-F(x)F(y)]dx\,dy,
$$

其中 $h(x)=\operatorname{sgn}(D(x))\mathbf1_{\{D\ne0\}}$。绝对可积性由协方差 Cauchy–Schwarz 上界 $\sqrt{F(x)(1-F(x))F(y)(1-F(y))}$ 和 $J(F)<\infty$ 保证。

一般情况下，仅有 $D$ 不处处为零不足以保证正态极限；如果相等集合上的桥复合过程绝对值的期望积分为正，必须保留非线性项。尤其 $F=G$ 时化为第90章的非负桥积分。由 $|Z_n|\le\int|U_n|$ 和第90章的 $L^2$ 上界，$(Z_n)$ 构成均匀可积族；结合分布收敛可推出期望收敛。其极限期望可写成

$$
\lim_{n\to\infty}\mathbb EZ_n
=\mathbb EZ=\sqrt{\frac2\pi}\int_{\{D=0\}}\sqrt{F(x)(1-F(x))}\,dx.
$$

线性随机积分的期望为零，极限期望由分布函数相等区域上的绝对值随机积分决定；该项不能通过普通线性微分得到。

## 91.5 习题

<div data-mb-exercise="ch91-ex01">

证明 $\psi_t(a,u)$ 与 $\psi_0(a,u)$ 关于 $u$ 的 Lipschitz 常数均至多一，并证明第91.1节的点态方向误差界。

</div>
<div data-mb-exercise="ch91-ex02">

详细证明第91.2节的 $L^2$ 方向展开误差的全空间积分趋于零，说明为何不需要假设 $|F-G|$ 在不相等集合存在一致正下界。

</div>
<div data-mb-exercise="ch91-ex03">

设 $\mu=p\delta_0+(1-p)\delta_1$、$\nu=q\delta_0+(1-q)\delta_1$，$0<p,q<1$。用二项中心极限定理计算 $Z_n$ 的极限，并分别核对 $p=q$ 与 $p\ne q$。

</div>
<div data-mb-exercise="ch91-ex04">

设 $\mu$ 为 $[0,1]$ 均匀分布而目标 $\nu=\delta_0$。证明极限为中心正态，且方差为 $1/12$，可通过样本均值或桥积分两种方式验证。

</div>
<div data-mb-exercise="ch91-ex05">

设三个点 $0,1,2$ 上 $\mu$ 的概率为 $(1/3,1/3,1/3)$，$\nu$ 为 $(1/3,1/2,1/6)$。写出 $Z$ 的线性积分与绝对值积分，求其期望，并解释为何不能只作普通线性展开。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
