# 第八十五章 经验测度的 Wasserstein 相合性与有限量化

在概率分布未知而只能取得独立样本时，经验测度是最直接的分布估计。先前章节已经建立了 Polish 空间上的 Wasserstein 距离及相应收敛判据。本章证明只要具有所需的有限矩，经验测度就几乎处处、并且在相应的平均运输代价意义下收敛到真实分布。我们使用有限量化将一般空间问题化成两部分：量化误差可以通过矩条件做得任意小，而有限个胞腔的经验频率由大数定律控制。这个方法无需在无限空间中预先挑选一个可数的充分复杂的测试函数类。

## 85.1 有限值量化与经验耦合

令 $(S,d)$ 为 Polish 空间，固定 $p\ge1$，$\mu$ 为其上满足 $\int d(x,x_0)^p d\mu(x)<\infty$ 的 Borel 概率测度。给定独立同分布的随机变量 $X_1,X_2,\ldots\sim\mu$，定义经验测度

$$
\mu_n=\frac1n\sum_{i=1}^n\delta_{X_i}.
$$

每个样本有限，因此 $\mu_n\in\mathcal P_p(S)$。函数 $(X_1,\ldots,X_n)\mapsto W_p(\mu_n,\mu)$ 是可测的；事实上配对相同下标的样本给出

$$
W_p\left(\frac1n\sum_i\delta_{x_i},\frac1n\sum_i\delta_{y_i}\right)^p
\le\frac1n\sum_i d(x_i,y_i)^p,
$$

再由三角不等式即得该距离函数连续。

取包含基点 $x_0$ 的可数稠密序列 $(z_j)_{j\ge1}$，约定 $z_1=x_0$。令 $q_m(x)$ 为 $z_1,\ldots,z_m$ 中距离 $x$ 最小的一个（相同时取最小编号）。它是 Borel 映射，因为比较有限个连续距离函数即可写出每个胞腔。又

$$
d(x,q_m(x))\downarrow0,\qquad d(x,q_m(x))\le d(x,x_0).
$$

因此 $a_m^p:=\int d(x,q_m(x))^p d\mu(x)\to0$。定义有限量化测度 $\mu^{(m)}=(q_m)_\#\mu$ 以及经验量化测度 $\mu_n^{(m)}=(q_m)_\#\mu_n$。由图耦合，

$$
W_p(\mu_n,\mu_n^{(m)})^p\le\frac1n\sum_{i=1}^n d(X_i,q_m(X_i))^p,\qquad
W_p(\mu,\mu^{(m)})\le a_m.
$$

其中右侧的随机平均量可积，这就是有限 $p$ 阶矩条件的直接作用。

## 85.2 几乎处处的收敛

对于固定 $m$，经验量化测度和目标量化测度位于同一有限集 $\{z_1,\ldots,z_m\}$。记其质量向量为 $u_n,u$，由强大数定律对有限个胞腔的指标函数有 $u_{n,j}\to u_j$ 几乎处处。若该有限集的直径为 $D_m$，给两质量向量在原子处先配对其相同质量，再任意配对剩余部分，得

$$
W_p(\mu_n^{(m)},\mu^{(m)})^p\le
\frac{D_m^p}{2}\sum_{j=1}^m|u_{n,j}-u_j|\to0.
$$

这里每边的未匹配质量恰为绝对差总和的一半；若剩余质量为零，无需构造剩余的配对。

同时，对量化误差的可积随机变量使用强大数定律，得
$\limsup_n W_p(\mu_n,\mu_n^{(m)})\le a_m$ 几乎处处。因为 $m$ 可数，可以选一个共同的概率一事件，使以上两种收敛对所有 $m$ 成立。在此事件上由 Wasserstein 三角不等式，

$$
\limsup_n W_p(\mu_n,\mu)\le2a_m,\qquad m\ge1.
$$

令 $m\to\infty$，得到

$$
W_p(\mu_n,\mu)\longrightarrow0\quad\text{几乎处处}.
$$

这说明经验测度的收敛不仅是弱收敛，而且同时控制了 $p$ 阶运输成本。

## 85.3 期望运输代价收敛

使用相同三角分解，改用随机变量的 $L^p$ 三角不等式，

$$
\left(\mathbb E W_p(\mu_n,\mu)^p\right)^{1/p}
\le2a_m+
\left(\mathbb E W_p(\mu_n^{(m)},\mu^{(m)})^p\right)^{1/p}.
$$

对于固定 $m$，最后一项趋零：几乎处处收敛已证，且 $W_p(\mu_n^{(m)},\mu^{(m)})^p\le D_m^p$，可用支配收敛。因此再令 $m\to\infty$ 得

$$
\mathbb E W_p(\mu_n,\mu)^p\longrightarrow0.
$$

这里无须更高阶矩；上式的正则性要求恰好是支撑空间上的有限 $p$ 阶矩，而非有限 $2p$ 阶矩。由 Markov 和 Jensen，可分别获得依概率收敛及 $\mathbb E W_p(\mu_n,\mu)\to0$。

## 85.4 有限量化给出的定量初始界

设有限量化的胞腔质量为 $u_j$，经验频率 $u_{n,j}$。其方差为 $u_j(1-u_j)/n$。由 Cauchy–Schwarz，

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

这表明量化越精细，$a_m$ 往往越小，但需要估计的胞腔质量更多；同时 $D_m$ 在无界空间中可能随 $m$ 增大。它给出可操作的初始误差估计。下一章利用嵌套网格而非单一网格，大幅改进有界欧氏空间中的维数依赖速率。

## 85.5 习题

<div data-mb-exercise="ch85-ex01">

对于两个长度相同的样本序列，严格验证按相同下标配对所定义的耦合，并证明固定目标测度下经验 Wasserstein 距离是样本的连续函数。

</div>

<div data-mb-exercise="ch85-ex02">

给定共同有限支撑的两概率测度，证明其耦合成本至多直径的 $p$ 次方乘质量向量的半个绝对差总和，包括零剩余质量的情况。

</div>

<div data-mb-exercise="ch85-ex03">

给定一般 Polish 空间的概率 $\mu$，证明有限值映射 $q_m$ 的距离误差可由有限 $p$ 阶矩控制并趋于零。说明证明为什么需要可分性。

</div>

<div data-mb-exercise="ch85-ex04">

设 $S=\{0,1\}$、通常距离，$\mu(\{1\})=q$。求经验测度的 $W_p^p$ 的精确表达以及其期望上界。说明该上界对任意 $p\ge1$ 形式相同的原因。

</div>

<div data-mb-exercise="ch85-ex05">

在 $S=[0,1]^d$ 上采用各边 $M$ 等分的网格中心量化。用正文的有限量化定量界选择 $M$，证明 $\mathbb E W_p(\mu_n,\mu)^p=O_{d,p}(n^{-p/(2p+d)})$。这一单层网格界将在下一章进一步改进。

</div>

[本章习题解答](SOLUTIONS.md#第八十五章)
