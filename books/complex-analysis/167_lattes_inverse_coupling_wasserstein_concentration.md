# 第一百六十七章 Lattès 逆像的距离配对、Wasserstein 收缩与轨道统计集中

在上一章的平坦商度量下，可以对不同目标的同源逆像建立对应关系，使配对距离按固定倍率收缩。本章由此证明逆像概率核在 Wasserstein 距离下的收缩性质及 Lipschitz 函数的衰减估计，并利用条件鞅方法建立有限轨道观测的集中不等式。

## 167.1 逆像概率核的精确配对

设 $X=\mathbb P^1$ 带第166章商度量 $d_Q$，记其直径 $D_Q<\infty$。取 $c\Lambda\subset\Lambda$、$N=|c|^2>1$，令 $\rho=1/|c|\in(0,1)$。对 $x\in X$ 定义计重逆像概率

$$
P^k_x=\frac1{N^k}\sum_{R_c^{\circ k}(z)=x}e_{R_c^{\circ k}}(z)\,\delta_z
$$

（$P^0_x=\delta_x$）。根据第164–165章提升关系，取任意环面提升 $z_0$ 的复平面代表 $\zeta$ 满足 $\pi(z_0)=x$，则 $P^k_x$ 正是以下 $N^k$ 个点的等权分布（可能有重复，重复即是重数）：

$$
\pi\left(\left[\frac{\zeta+\lambda}{c^k}\right]_\Lambda\right),
\qquad \lambda\in\Lambda/(c^k\Lambda).
$$

取格商的一组代表元。给定另一目标 $y$，依据商距离的定义选择其符号代表并调整两个复平面提升 $\zeta,\eta$，使 $|\zeta-\eta|=d_Q(x,y)$。用同一组格代表 $\lambda$ 配对两组逆像：

$$
\left(\pi\left[\frac{\zeta+\lambda}{c^k}\right],
\pi\left[\frac{\eta+\lambda}{c^k}\right]\right).
$$

每对逆像的商距离不超过 $\rho^k d_Q(x,y)$，因为其复平面提升差为 $(\zeta-\eta)/c^k$，而环面及符号商的距离不超过该长度。令每对的质量为 $1/N^k$，得到概率耦合 $\gamma_{k,x,y}$。即使某些球面逆像重合，边缘质量仍按索引累加，符合计重定义。

设 $W_p$ 为紧度量空间 $X$ 上以 $d_Q$ 为成本距离的 Wasserstein 距离（$1\le p<\infty$），其 $p$ 次方定义为所有边缘给定概率耦合上的 $\int d_Q^p$ 的下确界。上述显式耦合立即给

$$
\boxed{W_p(P^k_x,P^k_y)\le\rho^k d_Q(x,y).}
$$

该耦合中每对逆像的距离均满足上述界，故亦可得到 $W_\infty$ 的点初值估计。这里不需要在整个球面上选取单值全纯逆支，配对由环面提升和格代表实现。

## 167.2 任意初始概率的运输收缩

记 $P^*\nu$ 为一步逆像核对初始概率 $\nu$ 的推前，即
$\int f\,d(P^*\nu)=\int Pf\,d\nu$，其中 $Pf(x)=\int f\,dP_x^1$ 是第165章的转移算子。定义 Feller 性（连续函数经 $P$ 仍连续）已由环面提升证明，因此该概率核的迭代为 $(P^*)^k\nu$，可由积分点逆像核或等价的转移对偶获得。

对有限支撑的两个概率 $\nu,\widetilde\nu$，取其任意耦合 $\gamma$。对于每个原始点对 $(x,y)$，用第1节的配对耦合替换，再按原有耦合权重求和，所得耦合边缘为 $(P^*)^k\nu$ 与 $(P^*)^k\widetilde\nu$，且运输成本至多 $\rho^{kp}\int d_Q(x,y)^p d\gamma$。对 $\gamma$ 取下确界即得收缩。

对一般 Borel 概率，避免额外假定所选格提升随 $(x,y)$ 可测的方法是有限逼近。任取耦合 $\gamma$，由紧空间有限 $1/m$-网取 Borel 距离量化映射 $q_m:X\to X_m$，使 $d_Q(q_m(x),x)\le1/m$。将 $\gamma$ 量化到有限 $(q_m(x),q_m(y))$，按前段构造逆像耦合 $\gamma'_m$。它们的边缘分别为 $(P^*)^k(q_m)_*\nu$ 及 $(P^*)^k(q_m)_*\widetilde\nu$，由 Feller 性及量化误差趋零，它们弱收敛于真正的逆像概率。由紧空间上概率的弱相对紧性（紧度量空间的概率紧性定理），耦合 $\gamma'_m$ 有进一步弱极限，边缘为目标概率。由于 $d_Q^p$ 在紧空间连续有界，其积分随该子列收敛；原量化耦合成本也趋向 $\int d_Q^p\,d\gamma$。故极限耦合成本仍至多 $\rho^{kp}\int d_Q^p\,d\gamma$。对任意原耦合取下确界得

$$
\boxed{W_p((P^*)^k\nu,(P^*)^k\widetilde\nu)
\le\rho^k W_p(\nu,\widetilde\nu).}
$$

作为特例，已知 $\mu$ 为平衡概率，故任意 $\nu$ 的逆像分布以 $W_p$ 速率收敛：

$$
W_p((P^*)^k\nu,\mu)\le D_Q\rho^k.
$$

因此逆像概率在 Wasserstein 距离下统一指数收敛到平衡概率。

Feller 性还保证 $x\mapsto P_x^1(B)$ 对每个 Borel 集 $B$ 可测：对开集 $O$，以连续函数 $x\mapsto\min\{1,n d_Q(x,X\setminus O)\}$ 单调逼近其指示函数（全空间单独处理），再由单调类定理推广到 Borel 集。因此第4节可用通常的有限步核乘积构造 Markov 路径，不必额外假设格代表的可测选取。

## 167.3 Lipschitz 测试的统一缩小

若实函数 $f$ 在 $d_Q$ 下 Lipschitz，记常数 $L_f$。直接利用第1节同一耦合及逐对距离界，

$$
|P^k f(x)-P^k f(y)|\le L_f\rho^k d_Q(x,y).
$$

因此 $\operatorname{Lip}(P^k f)\le \rho^k L_f$，且以 $\mu$ 积分另一变量，使用 $\int P^k f\,d\mu=\int f\,d\mu$，得

$$
\|P^k f-\mu(f)\|_\infty\le D_Q L_f\rho^k,\qquad
\mu(f)=\int f\,d\mu .
$$

若 $f$ 关于通常的球面距离为 Lipschitz 函数，由第166章 $d_{\mathrm{sph}}\le C d_Q$ 可知它关于 $d_Q$ 亦为 Lipschitz 函数，且 Lipschitz 常数至多扩大 $C$ 倍。因此下一节的统计界同样适用于这类球面观测函数。

## 167.4 逆向 Markov 路径的有限样本集中

取一条长度 $m$ 的逆像随机路径 $Y_1,\ldots,Y_m$，初始概率任意，后续由核 $P_y^1$ 选取下一点。记 $S_m=\sum_{j=1}^m f(Y_j)$、$f$ 实 Lipschitz、$L_f>0$。令

$$
b=\frac{D_Q L_f}{1-\rho}.
$$

可以建立如下集中不等式：

$$
\boxed{\mathbb P(|S_m-\mathbb E S_m|\ge t)
\le2\exp\left(-\frac{2t^2}{m b^2}\right),\qquad t>0.}
$$

令 $\mathcal F_j=\sigma(Y_1,\ldots,Y_j)$（$\mathcal F_0$ 平凡），$M_j=\mathbb E[S_m\mid\mathcal F_j]$。利用 Markov 性可写

$$
M_j=\sum_{i<j}f(Y_i)+G_j(Y_j),\quad
G_j=\sum_{\ell=0}^{m-j}P^\ell f .
$$

由第3节 Lipschitz 界，$\operatorname{Lip}(G_j)\le L_f/(1-\rho)$，故 $G_j$ 的总体值域宽度不超过 $b$。对 $j=1$，$M_1-M_0=G_1(Y_1)-\mathbb E G_1(Y_1)$ 的条件值域宽度不超过 $b$；对 $j>1$，差 $M_j-M_{j-1}=G_j(Y_j)-P G_j(Y_{j-1})$ 在给定 $\mathcal F_{j-1}$ 后也是一个条件均值零且值域宽度至多 $b$ 的变量。

为说明所需的指数估计，对任意实均值零变量 $Z$，若它落在长度 $b$ 的区间上，置 $h(s)=\log\mathbb E e^{sZ}$。其二阶导数是指数倾斜概率下的方差，因支持区间不变，方差至多 $b^2/4$（以区间中点估计平方偏差）。又 $h(0)=h'(0)=0$，故 $h(s)\le s^2 b^2/8$ 对所有实 $s$ 成立。对上述条件分布逐步应用此估计及条件期望塔式性质，

$$
\mathbb E e^{s(S_m-\mathbb E S_m)}
=\mathbb E e^{s(M_m-M_0)}
\le e^{m s^2 b^2/8}.
$$

应用指数 Markov 不等式，取 $s=4t/(m b^2)$ 得上尾界 $e^{-2t^2/(m b^2)}$，对相反数作同样估计，再相加即得两侧界。对于常函数 $L_f=0$，和式为确定量，应直接处理而不使用含有 $b=0$ 的分母的公式。

初始概率任意时，均值也满足统一偏差

$$
|\mathbb E S_m-m\mu(f)|
\le D_Q L_f\sum_{j=1}^m\rho^{j-1}\le b,
$$

因为 $\mathbb E[f(Y_j)]$ 是初始分布对 $P^{j-1}f$ 的积分。若初始概率为 $\mu$，由平衡性每个边缘均为 $\mu$，故均值精确等于 $m\mu(f)$。

条件指数矩估计中的区间可明确选取：若 $G_j$ 的最小值、最大值分别为 $a_j,b_j$，增量在给定过去后属于 $[a_j-C_j,b_j-C_j]$，其中 $C_j$ 是该步的条件均值（第一步为无条件均值）。其端点可依赖于过去，但区间长度 $b_j-a_j\le b$ 为统一确定界；对每个条件分布应用相同的二阶导数论证即可。

## 167.5 从随机逆路径回到正向确定性轨道

固定正整数 $m$、实 Lipschitz 观测 $f$，并取 $\varepsilon>0$。若 $L_f=0$，轨道平均与均值之差恒为零，集中结论直接成立；以下 $L_f>0$，故 $b>0$。考虑初值 $Z$ 随机分布为 $\mu$，其后确定性迭代 $R_c(Z),\ldots,R_c^{m-1}(Z)$。从 $\mu$ 起始的逆向 Markov 路径 $Y_1,\ldots,Y_m$，每个 $Y_j$ 边缘均为 $\mu$，且转移核支撑于真实逆像，故 $R_c(Y_{j+1})=Y_j$ 几乎必然对全部有限指标成立。因此

$$
(Y_m,Y_{m-1},\ldots,Y_1)
=(Y_m,R_c(Y_m),\ldots,R_c^{m-1}(Y_m))
$$

几乎必然成立，且 $Y_m\sim\mu$。因此反序路径与随机初点的正向确定性轨道具有相同的联合分布。求和与时序无关，故由第4节得

$$
\boxed{\mu\!\left\{z:\left|
\frac1m\sum_{j=0}^{m-1} f(R_c^{\circ j}(z))-\mu(f)
\right|\ge\varepsilon\right\}
\le2\exp\left(-\frac{2m\varepsilon^2}{b^2}\right).}
$$

上述概率关于平衡测度给定的随机初点计算。由于一般正向不变概率未必平衡（第165章的固定点 Dirac 测度即为反例），该结论不能替换为任意不变概率下的集中估计，亦不表示每个初点的确定性轨道均满足同样的偏差界。

## 习题

<div data-mb-exercise="ch167-ex01">

通过相同格代表构造两个任意目标点的计重逆像耦合，证明点逆像概率的统一距离收缩。

</div>

<div data-mb-exercise="ch167-ex02">

从有限混合耦合和紧空间有限量化逼近推导任意初始概率的 $W_p$ 收缩及向 $\mu$ 的定量收敛。

</div>

<div data-mb-exercise="ch167-ex03">

证明逆像转移的 Lipschitz 常数缩小和逆路径统计均值的统一偏差。

</div>

<div data-mb-exercise="ch167-ex04">

构造逆向 Markov 路径和式的 Doob 鞅，验证条件增量值域宽度，推导指数矩和两侧集中不等式。

</div>

<div data-mb-exercise="ch167-ex05">

证明以 $\mu$ 选初点的正向确定性轨道分布恰是平衡逆路径的反序，推出轨道平均集中，并解释它不适用于任意点或任意不变概率。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十七章)
