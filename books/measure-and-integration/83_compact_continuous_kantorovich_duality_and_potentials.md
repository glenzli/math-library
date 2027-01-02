# 第八十三章　紧度量空间上连续成本的 Kantorovich 对偶

本章证明紧度量空间上连续实值成本的 Kantorovich 对偶定理。先由共同网格离散化及双势延拓消除对偶间隙，再利用成本函数的一致连续性估计势函数族的连续模，并用 Arzelà–Ascoli 定理证明对偶最优解存在。最后给出由互补松弛条件刻画最优耦合的判据。

## 83.1 原问题、对偶问题及有限近似

设 $X,Y$ 为非空紧度量空间，$\mu,\nu$ 分别为其 Borel 概率测度，$c:X\times Y\to\mathbb R$ 连续，记 $M=\|c\|_\infty$。用 $\Pi(\mu,\nu)$ 表示具有指定边缘的 Borel 概率测度集合。原问题为

$$
P=\min_{\gamma\in\Pi(\mu,\nu)}\int c\,d\gamma.
$$

原问题的最小值可达到：乘积测度给出非空性，紧空间上的概率测度集合弱紧，边缘映射关于弱拓扑连续，且成本积分也是连续函数。相应对偶问题定义为

$$
D=\sup\left\{\int_X\phi\,d\mu+\int_Y\psi\,d\nu:\phi\in C(X),\psi\in C(Y),\ \phi(x)+\psi(y)\le c(x,y)\right\}.
$$

对任意可行对偶势及任意耦合，积分逐点不等式，即得 $D\le P$。

选各自互异的有限 $\delta$-网 $\{x_i\},\{y_j\}$，按编号最小的满足距离约束的网点构造 Borel 映射 $p_\delta,q_\delta$，使每个点到对应网点的距离不超过 $\delta$。令 $\mu_i=\mu(p_\delta^{-1}(x_i))$，$\nu_j=\nu(q_\delta^{-1}(y_j))$。离散成本 $c_{ij}=c(x_i,y_j)$，运输值为

$$
P_\delta=\min_{\substack{g_{ij}\ge0\\\sum_jg_{ij}=\mu_i,\ \sum_ig_{ij}=\nu_j}}\sum_{ij}c_{ij}g_{ij}.
$$

记 $\omega_X(\delta)$ 为固定第二变量、第一变量距离至多 $\delta$ 时的成本差绝对值的上确界；$\omega_Y$ 类似。两者均趋于零。取原耦合在网格映射下的推前测度，成本差的绝对值至多 $\omega_X+\omega_Y$。反向，给定离散耦合 $g$，对正质量的网格单元取归一化限制 $\mu_i^*,\nu_j^*$，构造耦合 $\sum_{(i,j):g_{ij}>0}g_{ij}\mu_i^*\otimes\nu_j^*$；零质量行列的系数均为零，不需定义其条件测度。所得耦合的边缘为 $\mu,\nu$，同样的成本误差界成立。因此

$$
|P_\delta-P|\le\omega_X(\delta)+\omega_Y(\delta).
$$

## 83.2 双势延拓与对偶最优值的达到

由第75.2节的有限运输强对偶及其最优值达到的结论，取一组 $\alpha_i,\beta_j$，满足 $\alpha_i+\beta_j\le c_{ij}$ 且 $\sum_i\alpha_i\mu_i+\sum_j\beta_j\nu_j=P_\delta$。定义

$$
\phi_\delta(x)=\min_j[c(x,y_j)-\beta_j],\qquad
\psi_\delta(y)=\min_{x\in X}[c(x,y)-\phi_\delta(x)].
$$

两次最小值均存在，而且 $\phi_\delta,\psi_\delta$ 分别具有统一模 $\omega_X,\omega_Y$：对两个不同参数所有候选函数值的差均受同一上界控制，故最小值之差的绝对值亦不超过该上界。由第一式得 $\phi_\delta(x_i)\ge\alpha_i$，且对所有 $x$ 有 $\phi_\delta(x)\le c(x,y_j)-\beta_j$，故由第二式得 $\psi_\delta(y_j)\ge\beta_j$。延拓势函数在整个乘积空间上满足可行性约束。因此

$$
\int\phi_\delta\,d\mu+\int\psi_\delta\,d\nu\ge P_\delta-\omega_X(\delta)-\omega_Y(\delta).
$$

令 $\delta\downarrow0$ 即 $D=P$。由两次最小值运算定义的延拓函数满足整个乘积空间上的逐点约束。

固定 $x_0\in X$。将 $\phi_\delta$ 减去 $\phi_\delta(x_0)$，将 $\psi_\delta$ 加上同一常数；可行性、目标值以及第二个最小值关系均保持不变。归一化后，第一势在任意两点的值之差的绝对值至多 $2M$，且在 $x_0$ 处为零，故 $|\phi_\delta|\le 2M$；由归一化后仍成立的第二个最小值公式即得 $|\psi_\delta|\le 3M$。由 Arzelà–Ascoli 定理，沿 $\delta_n\downarrow0$ 选取使两个势函数同时一致收敛的子列。极限 $\phi,\psi$ 连续，逐点约束在极限下仍成立，目标值等于 $P$。故对偶上确界可达到。特别地，成本不必非负且概率测度不必满支撑。

## 83.3 互补松弛与接触集

固定最优对偶势对 $(\phi,\psi)$，令接触集

$$
E=\{(x,y):c(x,y)=\phi(x)+\psi(y)\}.
$$

它是闭集。任意 $\gamma\in\Pi(\mu,\nu)$ 的成本与最优值之差为

$$
\int_{X\times Y}[c-\phi-\psi]\,d\gamma.
$$

被积函数非负连续。因此 $\gamma$ 最优当且仅当 $\gamma(E)=1$，也等价于其支撑包含在 $E$ 中：若支撑点处间隙为正，则一个开邻域内间隙有正下界且该邻域具有正测度，积分不可能为零；反之紧度量空间的概率测度集中于其拓扑支撑。

例如 $X=Y$ 且 $c=d$ 为度量，$\mu=\nu$。取 $\phi=\psi=0$，对角耦合达到零，它是唯一零成本耦合，因为接触集恰为对角线。该论证不要求测度无原子。一般成本则可能有许多最优耦合；下一章研究由成本函数和耦合支撑刻画最优性的方法。

## 83.4 习题

<div data-mb-exercise="ch83-ex01">

设 $c(x,y)=a(x)+b(y)$，其中 $a,b$ 连续。证明任何耦合最优，直接构造最优对偶势并确定接触集。

</div>

<div data-mb-exercise="ch83-ex02">

取 $X=Y=[0,1]$，成本 $|x-y|^2$。证明上述两个模函数可分别取 $2\delta$，并写出离散原问题误差及双对偶势延拓后的目标值误差的上界。

</div>

<div data-mb-exercise="ch83-ex03">

设 $X=Y=\{0,1\}$，成本 $|x-y|$，$\mu(\{1\})=a,\nu(\{1\})=b$。求最优值并给出实现对偶最优值的连续势函数，包括 $a=b$ 的情况。

</div>

<div data-mb-exercise="ch83-ex04">

证明若最优耦合在整个 $X\times Y$ 上满支撑，则成本必是两个单变量连续函数之和。给出反向结论，并说明反向何时能保证存在满支撑最优耦合。

</div>

<div data-mb-exercise="ch83-ex05">

定义 $\phi^c(y)=\min_x[c(x,y)-\phi(x)]$ 及 $\psi^{\bar c}(x)=\min_y[c(x,y)-\psi(y)]$。证明对任意可行势，依次用 $\phi^c$ 替换 $\psi$、再用 $(\phi^c)^{\bar c}$ 替换 $\phi$ 不降低对偶目标，并证明两次替换后双方互为上述变换。

</div>

[本章习题解答](SOLUTIONS.md#第八十三章)
