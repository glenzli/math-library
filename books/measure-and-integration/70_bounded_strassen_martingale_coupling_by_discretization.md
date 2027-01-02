# 第七十章　有界实分布的 Strassen 鞅耦合定理

有界实分布的鞅耦合可由有限支撑分布的鞅耦合逼近。为保持凸序，对较小分布按分割区间取条件期望，对较大分布采用随机端点舍入。由有限分布情形的 Strassen 定理获得近似鞅耦合，再借助紧集上概率测度的弱序列紧性，证明极限联合分布满足规定的条件期望约束。

## 70.1 较小变量的条件均值离散化

设 $\mu,\nu$ 是某个共同紧区间 $[A,B]$ 上的两个概率分布，$A<B$，且 $\mu\preceq_{\rm cx}\nu$。令 $X\sim\mu$、$Y\sim\nu$，可以先定义在不同的概率空间上。给定一个分割

$$
A=t_0<t_1<\cdots<t_N=B,\qquad h=\max_i(t_{i+1}-t_i).
$$

将区间分割为 $[t_i,t_{i+1})$（最后一个包含右端点）。令 $\mathcal G$ 是由 $X$ 所在分割单元的原像生成的有限 $\sigma$ 代数，取 $X_h=\mathbb E[X\mid\mathcal G]$。对概率为正的分割单元，$X_h$ 取相应单元上的条件期望值，仍位于对应闭区间内。因此

$$
|X_h-X|\le h\ \text{几乎处处},\qquad
\mathbb E X_h=\mathbb E X.
$$

$X_h$ 只取有限多个值，并且由第68章的条件均值性质（或凸函数的条件 Jensen），$X_h\preceq_{\rm cx}X$。在零概率分割单元上无须计算条件均值，可任选相应闭区间内的常数；这不影响分布及上述几乎处处结论。

## 70.2 较大变量的随机端点离散化

对 $y\in[t_i,t_{i+1}]$，定义一个取两端点的概率分布，使

$$
\mathbb P(Y_h=t_i\mid Y=y)=\frac{t_{i+1}-y}{t_{i+1}-t_i},
\qquad
\mathbb P(Y_h=t_{i+1}\mid Y=y)=\frac{y-t_i}{t_{i+1}-t_i}.
$$

分割点归属按前述半开区间约定确定；无论将分割点归入相邻的哪一个单元，在分割点上都会取该分割点本身，故所得条件分布相同。此条件概率可通过一个独立的均匀随机变量实现（将原概率空间与单位区间的均匀概率空间取乘积即可）。权重非负、和为一，而且端点的加权平均等于 $y$，从而

$$
\mathbb E[Y_h\mid Y]=Y,\qquad |Y_h-Y|\le h\ \text{几乎处处}.
$$

由条件 Jensen，$Y\preceq_{\rm cx}Y_h$，且 $Y_h$ 只取网格端点的有限多个值。因此两个有限近似变量的分布满足

$$
X_h\preceq_{\rm cx}X\preceq_{\rm cx}Y\preceq_{\rm cx}Y_h.
$$

凸序的传递性由定义直接得到。根据上一章的有限定理，存在 $X_h,Y_h$ 对应分布的鞅耦合。注意该耦合一般并非原先构造 $X_h,Y_h$ 时的原联合分布：最初的离散化仅用于保证近似边缘的凸序关系，之后由有限定理另行构造满足鞅条件的联合分布。

## 70.3 联合测度的弱极限与鞅条件

选取一列网格，其最大间距 $h_k\to0$。由前两节得到两组有限边缘 $\mu_k,\nu_k$ 及相应的鞅耦合 $\gamma_k$，所有 $\gamma_k$ 支撑于紧矩形 $K=[A,B]^2$。下面证明该序列存在弱收敛子列。

紧度量空间上的概率测度族弱序列紧：$C(K)$ 在一致范数下可分（对这个矩形，例如由多项式一致逼近及有理系数近似得到可数稠密集合）；依次选取各稠密测试函数积分收敛的子列，作对角抽取，得到所有稠密测试函数积分均收敛的子列，再推广到任意连续函数。这是因为两个测试函数的积分差的绝对值不超过两者之差的一致范数。积分极限定义了 $C(K)$ 上正线性泛函，常量一的取值为一。由 Riesz–Markov 表示定理，存在概率测度 $\gamma$ 表示这个泛函。因此沿所得子列 $\gamma_k$ 弱收敛至 $\gamma$。

由 $|X_{h_k}-X|\le h_k$，对每个连续函数 $\psi$，$\mathbb E\psi(X_{h_k})\to\mathbb E\psi(X)$，因为 $\psi$ 在紧区间上一致连续，所以 $\mu_k\Rightarrow\mu$。同理由随机端点舍入的误差界得到 $\nu_k\Rightarrow\nu$。对联合空间中的测试函数 $\psi(x)$ 或 $\psi(y)$ 使用弱收敛，可得 $\gamma$ 的两个边缘为 $\mu,\nu$。

对于每个连续实函数 $\varphi:[A,B]\to\mathbb R$，有限鞅耦合满足

$$
\int_K\varphi(x)(y-x)\,d\gamma_k(x,y)=0.
$$

由于被积函数在 $K$ 上连续且有界，取弱收敛极限得

$$
\int_K\varphi(x)(y-x)\,d\gamma(x,y)=0.
$$

为将连续测试函数的积分等式推广到所有 Borel 事件，定义有限符号测度

$$
\lambda(E)=\int_{E\times[A,B]}(y-x)\,d\gamma(x,y).
$$

它的总变差有限（因 $|y-x|\le B-A$），且对所有连续 $\varphi$ 有 $\int\varphi\,d\lambda=0$。由紧区间上有限符号测度的 Riesz–Markov 唯一性，$\lambda=0$。因此对每个 Borel 集 $E\subset[A,B]$ 都有

$$
\int_{\{x\in E\}} y\,d\gamma(x,y)=\int_{\{x\in E\}}x\,d\gamma(x,y).
$$

在联合概率空间 $(K,\gamma)$ 上取坐标随机变量，这正是条件期望 $\mathbb E[Y\mid X]=X$ 的定义。因此 $\gamma$ 是所要求的鞅耦合。

## 70.4 有界实分布的 Strassen 定理

上一节证明了 $\mu\preceq_{\rm cx}\nu$ 推出鞅耦合存在。反向蕴含由条件 Jensen 不等式得到：若 $X,Y$ 在同一个概率空间上具有边缘 $\mu,\nu$ 且 $\mathbb E[Y\mid X]=X$，则条件 Jensen 给 $\mathbb E\varphi(X)\le\mathbb E\varphi(Y)$ 对每个实值凸函数成立（因为变量有界，所有相关积分有限）。因此对具有共同有界支撑的实概率分布（总可选包含其支撑的非退化紧区间），

$$
\mu\preceq_{\rm cx}\nu
\quad\Longleftrightarrow\quad
\exists\gamma\text{ 具有边缘 }\mu,\nu\text{ 且 }\mathbb E[Y\mid X]=X.
$$

这是实直线上有界分布的 Strassen 鞅耦合定理。证明通过保序离散化得到有限耦合，再通过概率测度的弱序列紧性获得极限。推广到无界支撑时，还需估计一阶绝对矩的尾部积分，才能将鞅约束传递至弱极限。

## 70.5 显式耦合与二阶矩差

若 $X$ 均匀分布于 $[-1,1]$，而 $Y$ 只取 $\pm1$ 且各概率 $1/2$，则可以直接构造耦合：给定 $X=x$，令

$$
\mathbb P(Y=1\mid X=x)=(1+x)/2,\quad
\mathbb P(Y=-1\mid X=x)=(1-x)/2.
$$

条件均值为 $x$，并且 $\mathbb EY=\mathbb EX=0$，故 $Y$ 在两端点分布等概率，满足规定的第二边缘。该构造具体说明了有界随机变量与同均值端点分布之间的凸序关系。

另外对于任何有界鞅耦合，$\mathbb E[XY]=\mathbb E[X\mathbb E(Y\mid X)]=\mathbb E X^2$，因此

$$
\mathbb E(Y-X)^2=\mathbb E Y^2-\mathbb E X^2.
$$

同均值下，平方位移的期望就是方差差。如果两分布具有相同的二阶矩且满足凸序，则由上述 Strassen 定理存在鞅耦合，右边为零，从而 $X=Y$ 几乎处处，两个分布相同。即凸序与二阶矩相等共同蕴含两分布相等。

## 70.6 习题

<div data-mb-exercise="ch70-ex01">

令 $X$ 均匀分布于 $[0,1]$，取四等分网格。求条件均值离散化的所有取值与概率，并说明为何其分布在凸序下不超过原均匀分布。

</div>

<div data-mb-exercise="ch70-ex02">

对 $Y$ 均匀分布于 $[0,1]$，使用相同四等分网格按端点随机舍入。求 $Y_h$ 在五个网格点的概率，并验证它的均值及凸序关系。

</div>

<div data-mb-exercise="ch70-ex03">

严格证明上述两种离散化所得有限分布之间具有所需凸序，并说明为何其边缘分布弱收敛至原分布。说明一般的最近网格近似不能保证这一性质。

</div>

<div data-mb-exercise="ch70-ex04">

设 $\gamma_k$ 是同一个紧矩形上的一列鞅耦合，分别具有弱收敛边缘且 $\gamma_k\Rightarrow\gamma$。证明 $\gamma$ 的边缘为原边缘极限，并利用由连续测试函数确定的符号测度证明其仍为鞅耦合。

</div>

<div data-mb-exercise="ch70-ex05">

对有界实随机变量的任意鞅耦合证明 $\mathbb E(Y-X)^2=\operatorname{Var}(Y)-\operatorname{Var}(X)$，并由此证明具有凸序关系的两个分布在二阶矩相等时必相同。

</div>

[本章习题解答](SOLUTIONS.md#第七十章)
