# 第八十五章　经验测度的 Wasserstein 相合性与有限量化

本章研究 Polish 空间上经验测度的 Wasserstein 相合性。在相应阶数的距离矩有限的条件下，证明经验测度几乎必然按 Wasserstein 距离收敛于总体测度，并证明期望运输成本趋于零。证明以有限值量化为基础，利用矩条件控制量化误差，并利用强大数定律控制有限分割的经验频率。

## 85.1 有限值量化与经验测度的耦合

令 $(S,d)$ 为非空 Polish 空间，取基点 $x_0\in S$，固定 $1\le p<\infty$，$\mu$ 为其上满足 $\int d(x,x_0)^p d\mu(x)<\infty$ 的 Borel 概率测度。给定独立同分布的随机变量 $X_1,X_2,\ldots\sim\mu$，对每个整数 $n\ge1$ 定义经验测度

$$
\mu_n=\frac1n\sum_{i=1}^n\delta_{X_i}.
$$

每个样本点的基点距离有限，且经验测度由有限个点质量组成，故 $\mu_n\in\mathcal P_p(S)$。函数 $(X_1,\ldots,X_n)\mapsto W_p(\mu_n,\mu)$ 为 Borel 可测函数。按相同下标耦合两个样本序列，可得

$$
W_p\left(\frac1n\sum_i\delta_{x_i},\frac1n\sum_i\delta_{y_i}\right)^p
\le\frac1n\sum_i d(x_i,y_i)^p,
$$

利用距离的反向三角不等式即知上述距离函数连续。

取包含基点 $x_0$ 的可数稠密序列 $(z_j)_{j\ge1}$，约定 $z_1=x_0$（有限空间中可在列完所有点后重复基点）。令 $q_m(x)$ 为 $z_1,\ldots,z_m$ 中与 $x$ 距离最小的点（距离相等时取最小编号），按所选点的编号定义分割单元。即使稠密序列有重复点，也只有最早编号可能对应非空分割单元，其余重复编号对应空集。比较有限个连续距离函数即可表示各分割单元，故该映射为 Borel 可测。又

$$
d(x,q_m(x))\downarrow0,\qquad d(x,q_m(x))\le d(x,x_0).
$$

因此 $a_m^p:=\int d(x,q_m(x))^p d\mu(x)\to0$。定义有限量化测度 $\mu^{(m)}=(q_m)_\#\mu$ 以及经验量化测度 $\mu_n^{(m)}=(q_m)_\#\mu_n$。由图耦合，

$$
W_p(\mu_n,\mu_n^{(m)})^p\le\frac1n\sum_{i=1}^n d(X_i,q_m(X_i))^p,\qquad
W_p(\mu,\mu^{(m)})\le a_m.
$$

由于量化距离的 $p$ 次方由基点距离的 $p$ 次方支配，第一式右端的样本均值可积。

## 85.2 几乎必然相合性

对于固定 $m$，经验量化测度和目标量化测度集中于同一有限集 $\{z_1,\ldots,z_m\}$。以各不交分割单元的经验质量与总体质量构成向量 $u_n,u$，对各分割单元的示性函数应用强大数定律，可得 $u_{n,j}\to u_j$ 几乎必然。若该有限集的直径为 $D_m$，在每个原子处匹配其公共质量；若剩余质量为正，将剩余两测度的乘积除以共同剩余质量，得

$$
W_p(\mu_n^{(m)},\mu^{(m)})^p\le
\frac{D_m^p}{2}\sum_{j=1}^m|u_{n,j}-u_j|\to0.
$$

这里两测度各自的剩余质量为绝对差总和的一半；若剩余质量为零，无需再构造剩余质量的耦合。

同时，对可积的随机量化误差应用强大数定律，得
$\limsup_n W_p(\mu_n,\mu_n^{(m)})\le a_m$ 几乎必然。由于 $m$ 仅取可数多个值，可选取一个公共的概率一事件，使以上两种收敛对所有 $m$ 成立。在此事件上由 Wasserstein 三角不等式，

$$
\limsup_n W_p(\mu_n,\mu)\le2a_m,\qquad m\ge1.
$$

令 $m\to\infty$，得到

$$
W_p(\mu_n,\mu)\longrightarrow0\quad\text{几乎处处}.
$$

上述结论为 Wasserstein 距离下的几乎必然收敛，因而也蕴含经验测度的弱收敛及相应的 $p$ 阶距离矩收敛。

## 85.3 期望运输成本的收敛

对相同的距离分解应用随机变量的 $L^p$ 三角不等式，

$$
\left(\mathbb E W_p(\mu_n,\mu)^p\right)^{1/p}
\le2a_m+
\left(\mathbb E W_p(\mu_n^{(m)},\mu^{(m)})^p\right)^{1/p}.
$$

对于固定 $m$，由前节的几乎必然收敛及 $W_p(\mu_n^{(m)},\mu^{(m)})^p\le D_m^p$，应用支配收敛定理知最后一项趋零。再令 $m\to\infty$ 得

$$
\mathbb E W_p(\mu_n,\mu)^p\longrightarrow0.
$$

这里无须更高阶矩；上式只要求有限 $p$ 阶矩，而非有限 $2p$ 阶矩。由 Markov 不等式及 Jensen 不等式（对概率空间上的距离随机变量）可分别得到依概率收敛及 $\mathbb E W_p(\mu_n,\mu)\to0$。

## 85.4 有限量化的定量误差上界

设有限量化的分割单元的总体质量为 $u_j$，经验频率 $u_{n,j}$。由于经验频率是独立同分布的 Bernoulli 示性变量的均值，其方差为 $u_j(1-u_j)/n$。由 Cauchy–Schwarz，

$$
\mathbb E\sum_j|u_{n,j}-u_j|\le
\frac1{\sqrt n}\sum_j\sqrt{u_j(1-u_j)}
\le\sqrt{m/n}.
$$

并且绝对差总和恒不超过二，因此

$$
\left(\mathbb EW_p(\mu_n,\mu)^p\right)^{1/p}
\le2a_m+D_m
\left(\frac12\min\{2,\sqrt{m/n}\}\right)^{1/p}.
$$

这表明随量化精度提高，$a_m$ 减小，而待估计的分割单元数可能增加；同时 $D_m$ 在无界空间中可能随 $m$ 增大。该式给出单层量化的误差上界；下一章通过嵌套网格改进有界欧氏空间中的维数依赖速率。

## 85.5 习题

<div data-mb-exercise="ch85-ex01">

对于两个长度相同的样本序列，验证按相同下标构造的测度具有指定边缘，并证明固定目标测度时经验 Wasserstein 距离对样本坐标连续。

</div>

<div data-mb-exercise="ch85-ex02">

给定共同有限支撑的两概率测度，证明其耦合成本至多直径的 $p$ 次方乘质量向量的绝对差之和的一半，包括零剩余质量的情况。

</div>

<div data-mb-exercise="ch85-ex03">

给定一般 Polish 空间上的概率测度 $\mu$，证明有限值映射 $q_m$ 的距离误差可由有限 $p$ 阶矩控制并趋于零。说明证明在何处使用可分性。

</div>

<div data-mb-exercise="ch85-ex04">

设 $S=\{0,1\}$、通常距离，$\mu(\{1\})=q$。求经验测度到总体测度的 $W_p^p$ 的精确表达式以及其期望上界。说明该上界对任意 $p\ge1$ 形式相同的原因。

</div>

<div data-mb-exercise="ch85-ex05">

在 $S=[0,1]^d$ 上采用各边 $M$ 等分的网格中心量化。根据有限量化的误差上界选取 $M$，证明 $\mathbb E W_p(\mu_n,\mu)^p=O_{d,p}(n^{-p/(2p+d)})$。下一章将通过多尺度网格改进这一上界。

</div>

[本章习题解答](SOLUTIONS.md#第八十五章)
