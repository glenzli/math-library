# 第四章　正态样本的均值和散布为什么独立

用两台仪器同时量同一批标本，可以分别报告两种读数的平均值，也可以报告它们一起偏高或一起偏低的程度。多测一次，两份报告都会变。一个容易被忽略的问题是：如果这批标本碰巧让平均值偏高，散布是否也更可能偏大？一般样本没有固定答案；而在同分布的独立正态样本中，均值和样本协方差完全独立。

这个结论不是把散布矩阵的每个元素单独算一遍得到的。把注意力从“第几个测量坐标”移到“第几次观测”，在观测方向上转一组正交坐标，就会看见：一条轴收走了均值，另外的轴留下了散布。

## 4.1 均值占去一个观测方向

**定义 4.1（正态随机样本及无偏尺度的协方差）。** 设 $p\ge1,n\ge2$ 为整数，$X_1,\ldots,X_n$ 是相互独立、同分布为 $\mathcal N_p(\mu,\Sigma)$ 的实随机列向量，$\mu\in\mathbb R^p$，$\Sigma$ 是实对称半正定矩阵。高斯分布按定义 2.3 理解，允许退化。记
$$
\bar X=\frac1n\sum_{i=1}^n X_i,\qquad
S=\frac1{n-1}\sum_{i=1}^n(X_i-\bar X)(X_i-\bar X)^\top .
\tag{4.1}
$$
这里沿用第一章的 $n-1$ 分母。对同一批数据，本章的 $S$ 等于第三章用分母 $n$ 得到的矩阵乘 $n/(n-1)$。这个因子不改变主轴，却会改变后面的分布换算。

**定理 4.2（观测方向上的正交对比）。** 在定义 4.1 的条件下，令 $q_0=n^{-1/2}(1,\ldots,1)^\top$，把它扩充成 $\mathbb R^n$ 的标准正交基 $q_0,q_1,\ldots,q_{n-1}$。记 $q_r(i)$ 为 $q_r$ 的第 $i$ 个分量，定义
$$
Y_r=\sum_{i=1}^n q_r(i)(X_i-\mu),\qquad 0\le r<n.
$$
则这些 $Y_r$ 相互独立，并都服从 $\mathcal N_p(0,\Sigma)$。此外，
$$
Y_0=\sqrt n(\bar X-\mu),\qquad
(n-1)S=\sum_{r=1}^{n-1}Y_rY_r^\top .
\tag{4.2}
$$
所以 $\bar X\sim\mathcal N_p(\mu,\Sigma/n)$，且 $\bar X$ 与 $S$ 独立。

**证明。** 任取 $u_0,\ldots,u_{n-1}\in\mathbb R^p$，$\sum_r u_r^\top Y_r$ 可写为 $\sum_i (\sum_r q_r(i)u_r)^\top(X_i-\mu)$。它是相互独立的一维正态变量之和，仍为正态（特征函数相乘即可得到）；因此拼接的 $Y_r$ 联合高斯。利用独立的 $X_i$ 与正交关系，
$$
\operatorname{Cov}(Y_r,Y_s)=\sum_{i=1}^n q_r(i)q_s(i)\Sigma
=\begin{cases}\Sigma,&r=s,\\0,&r\ne s.\end{cases}
$$
由引理 2.4，每个块与其余块的拼接向量独立，逐块分解即可得到相互独立，且由各块的均值与协方差得到分布。

$Y_0$ 的等式来自 $q_0$ 的定义。令 $B$ 为以 $X_i-\mu$ 为第 $i$ 列的 $p\times n$ 矩阵，令 $P=I_n-q_0q_0^\top$。因为 $Bq_0q_0^\top$ 的每一列都是 $\bar X-\mu$，$BP$ 的第 $i$ 列就是 $X_i-\bar X$。正交投影 $P$ 满足 $P^\top=P=P^2$，且 $P=\sum_{r=1}^{n-1}q_rq_r^\top$，所以
$$
(n-1)S=BP(BP)^\top=BPB^\top
=\sum_{r=1}^{n-1}(Bq_r)(Bq_r)^\top .
$$
这是式（4.2）的第二个等式。$S$ 只用到 $Y_1,\dots,Y_{n-1}$，均值只用到 $Y_0$ 和常量，故二者独立。

这里没有把 $X_i-\bar X$ 当成独立观测。它们的和严格为零；独立的是经过正交变换后留下的 $n-1$ 个新向量。对非正态观测，同样能分解平方和，但零交叉协方差一般不再保证独立，习题 4.5 给了最小的反例。

## 4.2 散布矩阵的分布与秩

**定义 4.3（卡方及 Wishart 分布）。** 对正整数 $m$，令 $\chi_m^2$ 表示 $m$ 个相互独立标准正态变量的平方和的分布；令 $\chi_0^2$ 为零处的点质量。对整数 $m\ge0$ 以及实对称半正定的 $p\times p$ 矩阵 $\Sigma$，若 $G_1,\ldots,G_m$ 是相互独立的 $\mathcal N_p(0,\Sigma)$ 向量，则
$$
W=\sum_{r=1}^m G_rG_r^\top
$$
的分布称为 $W_p(m,\Sigma)$ Wishart 分布，$m$ 称为自由度。空和是零矩阵。这里用随机矩阵构造定义分布，并不假设它有矩阵密度或可逆。

**命题 4.4（方向、秩和期望）。** 若 $W\sim W_p(m,\Sigma)$，则 $\mathbb E W=m\Sigma$，且几乎处处
$$
\operatorname{rank} W=\min(m,\operatorname{rank}\Sigma).
\tag{4.3}
$$
对任一确定向量 $v\in\mathbb R^p$，若 $v^\top\Sigma v>0$，则 $v^\top Wv/(v^\top\Sigma v)\sim\chi_m^2$；若 $v^\top\Sigma v=0$，则 $v^\top Wv=0$ 几乎处处。特别地，在定理 4.2 的条件下，
$$
(n-1)S\sim W_p(n-1,\Sigma),\qquad \mathbb E S=\Sigma .
\tag{4.4}
$$

**证明。** 每个 $G_r$ 均值为零，所以 $\mathbb E(G_rG_r^\top)=\Sigma$。对方向 $v$，$v^\top Wv=\sum_r(v^\top G_r)^2$，每项的标量正态变量方差为 $v^\top\Sigma v$，且相互独立。这个方差为正时标准化即可；为零时每一项都为零。

为证明秩，令 $d=\operatorname{rank}\Sigma$。若 $m=0$ 或 $d=0$，$W$ 恒为零。否则从第三章所用的对称谱定理取正特征值的方向，得 $\Sigma=AA^\top$，其中 $A\in\mathbb R^{p\times d}$ 满列秩。各 $G_r$ 联合分布与 $AZ_r$ 相同，其中 $Z_r$ 是相互独立的 $\mathcal N_d(0,I_d)$ 向量，这由均值、协方差和引理 2.4 得到。直到第 $\min(m,d)$ 列为止，每次新列几乎必然不落入先前列的张成空间：固定先前列后，若其张成空间为真子空间，取一个与之垂直的确定单位向量，新向量在该方向上的标准正态投影恰为零的概率为零。先前列与新列独立，把这个固定子空间的概率对先前列积分即得所需断言。于是 $[Z_1\ \cdots\ Z_m]$ 几乎处处秩为 $\min(m,d)$，左乘单射 $A$ 不改变秩。对任一实矩阵 $D$，$\ker(DD^\top)=\ker(D^\top)$，因为 $x^\top DD^\top x=\|D^\top x\|^2$，故 $DD^\top$ 与 $D$ 同秩。应用于 $D=[AZ_1\ \cdots\ AZ_m]$，得到式（4.3）。最后，式（4.2）正是 Wishart 的构造，因而给出式（4.4）。

即使总体的所有方向都有正方差，测三次也最多只留下两个独立的散布方向。此时样本协方差的零特征值不是算法把小数舍成了零，而是由样本量决定的。

## 4.3 矩阵元素也有抽样协方差

**命题 4.5（Wishart 的二阶元素矩）。** 设 $W\sim W_p(m,\Sigma)$。对任意 $a,b,c,d\in\{1,\ldots,p\}$，有
$$
\operatorname{Cov}(W_{ab},W_{cd})
=m\bigl(\Sigma_{ac}\Sigma_{bd}+\Sigma_{ad}\Sigma_{bc}\bigr).
\tag{4.5}
$$

**证明。** 一维标准正态的四阶矩为 $3$：若 $\phi$ 为其密度，$\phi'(x)=-x\phi(x)$，所以 $\int x^4\phi(x)\,dx=-\int x^3\phi'(x)\,dx=3\int x^2\phi(x)\,dx=3$，端项在无穷远处为零。奇阶矩由对称性为零。对相互独立的标准正态分量 $\xi_j$，积 $\mathbb E[\xi_j\xi_k\xi_\ell\xi_s]$ 只有每个下标出现偶数次时非零：两个不同下标各出现两次时为 $1$，四个下标相同则为 $3$。这个计数正好等于下标在四个位置中作三种配对时，位置内下标相等的配对数。

任给一个 $G\sim\mathcal N_p(0,\Sigma)$，由对称谱定理可写成与 $A\xi$ 同分布，其中 $AA^\top=\Sigma$，$\xi$ 的分量相互独立且标准正态。将 $G_aG_bG_cG_d$ 用这个表示展开，三种配对分别给出 $\Sigma_{ab}\Sigma_{cd}$、$\Sigma_{ac}\Sigma_{bd}$、$\Sigma_{ad}\Sigma_{bc}$。减去 $\mathbb E(G_aG_b)\mathbb E(G_cG_d)=\Sigma_{ab}\Sigma_{cd}$ 即得单个外积的协方差。独立的 $m$ 个外积的协方差直接相加，得到式（4.5）；$m=0$ 时两边都为零。

**例题 4.6（同一批测量里两个方差怎样一起动）。** 设 $n=6$、$p=2$，总体协方差为
$$
\Sigma=\begin{pmatrix}4&2\\2&3\end{pmatrix}.
$$
它正定，故按式（4.3），$S$ 几乎处处可逆。均值的协方差为 $\Sigma/6$，而 $5S\sim W_2(5,\Sigma)$。对两读数的差方向 $v=(1,-1)^\top$，有 $v^\top\Sigma v=4+3-2\cdot2=3$，所以 $5v^\top S v/3\sim\chi_5^2$。矩阵中交叉项的方差、以及两个样本方差的协方差，由式（4.5）分别为
$$
\operatorname{Var}(S_{12})=\frac{4\cdot3+2^2}{5}=\frac{16}{5},
\qquad
\operatorname{Cov}(S_{11},S_{22})=\frac{2\cdot2^2}{5}=\frac85 .
$$
两样本方差会一起起伏，而平均向量仍独立于整张协方差矩阵。这是两个不同层次的独立性问题。

下一章利用这份独立性做一次校准：若要检验的是一个均值向量，但总体散布并不知道，就把随机矩阵 $S$ 放到分母。此时消耗的自由度还会与测量维数有关，不能只按一维的 $n-1$ 照搬。

## 习题

<div data-mb-exercise="ch04-ex01">

**练习 4.1（三个观测的两条对比轴）。** 取 $n=3,p=1$，依次以 $(1,1,1)^\top/\sqrt3$、$(1,-1,0)^\top/\sqrt2$、$(1,1,-2)^\top/\sqrt6$ 为三条轴。对实测数据 $(1,3,8)$，求 $\bar x$、$S$、两条对比的读数平方和。若原样本来自 $\mathcal N_1(\mu,\sigma^2)$ 且 $\sigma^2>0$，给出 $2S/\sigma^2$ 的分布及它与均值的关系。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（元素的方差和方向的方差）。** 令 $n=5$，$\Sigma=\begin{pmatrix}9&-3\\-3&4\end{pmatrix}$。求 $\mathbb ES_{12}$、$\operatorname{Var}(S_{12})$ 和 $\operatorname{Cov}(S_{11},S_{12})$。再令 $v=(1,1)^\top$，求标准化后的 $v^\top Sv$ 的卡方分布与 $v^\top Sv$ 的方差。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（更多测量坐标不等于更多自由方向）。** 单个观测由相互独立的标准正态 $G,H$ 组成 $X=(G,\,2G+H,\,3H,\,G-H)^\top$。找出两个独立、与每个观测都正交的确定向量，求 $\operatorname{rank}\Sigma$，并分别判断 $n=2$ 与 $n\ge3$ 时 $S$ 的秩和可逆性。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（两组各先减去自己的均值）。** 取相互独立的两组正态样本，组大小 $n_1,n_2\ge2$，总体均值可不同，总体协方差都是 $\Sigma$。分别记组均值、组协方差为 $\bar X_g,S_g$（$g=1,2$）。令
$$
S_{\rm in}=\frac{(n_1-1)S_1+(n_2-1)S_2}{n_1+n_2-2}.
$$
求分子的分布，说明 $S_{\rm in}$ 是否独立于两组均值组成的向量。再写出把两组全部观测围绕共同样本均值中心化所得到的总散布矩阵，用组内散布和两个组均值表示。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（正交的恒等式仍在，独立性却没了）。** 令 $X_1,X_2$ 独立，且各以概率 $1/2$ 取 $-1,1$。写出 $(\bar X,S)$ 的联合分布，验证 $\mathbb ES=\operatorname{Var}(X_1)$、$\operatorname{Cov}(\bar X,S)=0$，再证明 $\bar X,S$ 不独立。

</div>
