# 第八十三章　紧度量空间上连续成本的 Kantorovich 对偶

有限运输问题可以用线性规划的对偶变量给出最优性的证书。连续测度之间的运输也具有这种结构，但首先必须证明，有限网格上的最优势可以传递到原空间，而且取极限时不会失去可行性。本章在紧度量空间和连续成本下给出一个完整的构造：离散化负责证明无对偶间隙，成本的统一连续性负责控制势函数的振荡，紧性负责实现对偶最优值。这些步骤也明确说明了为何不能不加额外论证就把结论推广到任意无界成本。

## 83.1 原问题、对偶问题及有限近似

设 $X,Y$ 为非空紧度量空间，$\mu,\nu$ 分别为其 Borel 概率测度，$c:X\times Y\to\mathbb R$ 连续，记 $M=\|c\|_\infty$。用 $\Pi(\mu,\nu)$ 表示具有指定边缘的 Borel 概率测度集合。原问题为

$$
P=\min_{\gamma\in\Pi(\mu,\nu)}\int c\,d\gamma.
$$

这个最小值存在：乘积测度给出非空性，紧空间上的概率测度集合弱紧，取边缘对弱拓扑连续，且成本积分也是连续函数。相应对偶问题定义为

$$
D=\sup\left\{\int_X\phi\,d\mu+\int_Y\psi\,d\nu:\phi\in C(X),\psi\in C(Y),\ \phi(x)+\psi(y)\le c(x,y)\right\}.
$$

对任意可行势和耦合积分点态不等式，即得 $D\le P$。

选有限 $\delta$-网 $\{x_i\},\{y_j\}$，用最小编号的邻近网点构造 Borel 映射 $p_\delta,q_\delta$，使距离至对应网点不超过 $\delta$。令 $\mu_i=\mu(p_\delta^{-1}(x_i))$，$\nu_j=\nu(q_\delta^{-1}(y_j))$。离散成本 $c_{ij}=c(x_i,y_j)$，运输值为

$$
P_\delta=\min_{\substack{g_{ij}\ge0\\\sum_jg_{ij}=\mu_i,\ \sum_ig_{ij}=\nu_j}}\sum_{ij}c_{ij}g_{ij}.
$$

记 $\omega_X(\delta)$ 为固定第二变量、第一变量距离至多 $\delta$ 时的最大成本差；$\omega_Y$ 类似。两者均趋于零。把连续耦合推前到网格，成本改变量至多 $\omega_X+\omega_Y$。反向，给定离散耦合 $g$，对正质量的网格胞腔取归一化限制 $\mu_i^*,\nu_j^*$，构造耦合 $\sum_{ij}g_{ij}\mu_i^*\otimes\nu_j^*$；零质量行列的系数均为零，不需定义其条件测度。边缘恢复为 $\mu,\nu$，同样的成本误差界成立。因此

$$
|P_\delta-P|\le\omega_X(\delta)+\omega_Y(\delta).
$$

## 83.2 势函数延拓及最大值实现

有限线性规划强对偶给出一组 $\alpha_i,\beta_j$，满足 $\alpha_i+\beta_j\le c_{ij}$ 且 $\sum_i\alpha_i\mu_i+\sum_j\beta_j\nu_j=P_\delta$。定义

$$
\phi_\delta(x)=\min_j[c(x,y_j)-\beta_j],\qquad
\psi_\delta(y)=\min_{x\in X}[c(x,y)-\phi_\delta(x)].
$$

两次取最小值均有定义，而且 $\phi_\delta,\psi_\delta$ 分别具有统一模 $\omega_X,\omega_Y$：两个参数下所有候选函数值的差均受同一上界控制，故其最小值之差亦如此。第一式给 $\phi_\delta(x_i)\ge\alpha_i$，且对所有 $x$ 有 $\phi_\delta(x)\le c(x,y_j)-\beta_j$，故第二式给 $\psi_\delta(y_j)\ge\beta_j$。延拓势全局可行。因此

$$
\int\phi_\delta\,d\mu+\int\psi_\delta\,d\nu\ge P_\delta-\omega_X(\delta)-\omega_Y(\delta).
$$

令 $\delta\downarrow0$ 即 $D=P$。这不是把离散势在任意位置插值：延拓的两次最小运算保证了全局点态约束。

固定 $x_0\in X$。将 $\phi_\delta$ 减去 $\phi_\delta(x_0)$，将 $\psi_\delta$ 加上同一常数；可行性、目标值以及第二个最小值关系都保持。归一化后 $|\phi_\delta|\le 2M$，$|\psi_\delta|\le 3M$。由 Arzelà–Ascoli 定理，从 $\delta_n\downarrow0$ 抽取两势同时一致收敛的子列。极限 $\phi,\psi$ 连续，点态约束保留，目标值等于 $P$。故对偶上确界是最大值。特别地，成本不必非负且概率测度不必满支撑。

## 83.3 互补松弛与证书

固定最优势对 $(\phi,\psi)$，令接触集

$$
E=\{(x,y):c(x,y)=\phi(x)+\psi(y)\}.
$$

它是闭集。任意 $\gamma\in\Pi(\mu,\nu)$ 的成本与最优值之差正好为

$$
\int_{X\times Y}[c-\phi-\psi]\,d\gamma.
$$

被积函数非负连续。因此 $\gamma$ 最优当且仅当 $\gamma(E)=1$，也等价于其支撑包含在 $E$ 中：若支撑点处间隙为正，则一个开邻域内间隙有正下界且测度正，积分不可能为零；反之紧度量空间的概率测度由其支撑承载。

例如 $X=Y$ 且 $c=d$ 为度量，$\mu=\nu$。取 $\phi=\psi=0$，对角耦合达到零，它是唯一零成本耦合，因为接触集恰为对角线。这个证明没有要求测度非原子。一般成本则可能有许多最优耦合；下一章研究只从成本和支撑判别最优性的方法。

## 习题

<div data-mb-exercise="ch83-ex01">

设 $c(x,y)=a(x)+b(y)$，其中 $a,b$ 连续。证明任何耦合最优，直接构造最优势并确定接触集。

</div>

<div data-mb-exercise="ch83-ex02">

取 $X=Y=[0,1]$，成本 $|x-y|^2$。证明上述两个模函数可分别取 $2\delta$，并写出离散原问题误差及双势延拓误差的上界。

</div>

<div data-mb-exercise="ch83-ex03">

设 $X=Y=\{0,1\}$，成本 $|x-y|$，$\mu(\{1\})=a,\nu(\{1\})=b$。求最优值并给出连续对偶势证书，包括 $a=b$ 的情况。

</div>

<div data-mb-exercise="ch83-ex04">

证明若最优耦合在整个 $X\times Y$ 上满支撑，则成本必是两个单变量连续函数之和。给出反向结论。

</div>

<div data-mb-exercise="ch83-ex05">

定义 $\phi^c(y)=\min_x[c(x,y)-\phi(x)]$ 及 $\psi^{\bar c}(x)=\min_y[c(x,y)-\psi(y)]$。证明对任意可行势，依次用 $\phi^c$ 替换 $\psi$、再用 $(\phi^c)^{\bar c}$ 替换 $\phi$ 不降低对偶目标，并证明两次替换后双方互为上述变换。

</div>

[本章习题解答](SOLUTIONS.md#第八十三章)
