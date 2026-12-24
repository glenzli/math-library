# 第二十章　少数速度接近独立高斯，为什么经验矩的涨落却不同

第19章说明，均匀能量球面上任意固定数目的坐标随维数增加趋于独立标准高斯，经验分布的一些统计量也会集中。可是若把全部速度都当作独立高斯变量来计算经验矩的涨落，就会漏掉能量严格固定的约束：最直接的例子是经验平方本来恒等于一，而独立高斯的经验平方仍有中心极限涨落。本章利用同一组独立高斯样本的范数重新归一化，精确找出这种约束从一般多项式观测的涨落中删去了哪一个统计方向。

## 20.1 能量球面的经验观测

仍取 $G_1,G_2,\ldots$ 为独立标准正态变量，令
$$
 Q_N=\frac1N\sum_{i=1}^NG_i^2,\qquad
 V_i=G_i/\sqrt{Q_N}\quad(1\le i\le N).
$$
由第19章的高斯方向表示，$V=(V_1,\ldots,V_N)$ 在半径 $\sqrt N$ 的球面上均匀分布，且经验平方 $N^{-1}\sum_iV_i^2=1$ 恒成立。这里归一化单位使每个坐标平均能量为一，其他正能量尺度可通过统一伸缩坐标处理。

给定一个固定实系数多项式 $\varphi$（其次数不随 $N$ 变化），考虑
$$
 A_N(\varphi)=\frac1N\sum_i\varphi(V_i),
 \qquad m_\varphi=\mathbb E\varphi(G),
$$
其中 $G$ 表示一个标准正态变量。定义
$$
 k_\varphi=\mathbb E[G\varphi'(G)].
$$
本章使用概率论中的大数律、普通独立同分布中心极限定理和 Slutsky 定理。记 $X_N=O_p(b_N)$ 表示 $X_N/b_N$ 在概率意义下有界，$o_p(1)$ 表示趋于零（依概率）；所用变量均为有限阶高斯多项式，具有一切有限阶矩。

## 20.2 自归一化的中心极限修正

**定理 20.1（能量约束下经验多项式的中心极限）。** 当 $N\to\infty$，
$$
 \sqrt N(A_N(\varphi)-m_\varphi)
 \ \xrightarrow{\ \mathrm d\ }\ \mathcal N(0,\Sigma_\varphi),
 \tag{20.1}
$$
其中
$$
 \Sigma_\varphi
 =\operatorname{Var}\left(\varphi(G)-\tfrac12 k_\varphi(G^2-1)\right)
 =\operatorname{Var}\varphi(G)-\frac{k_\varphi^2}{2}.
 \tag{20.2}
$$
方差为零时，极限分布理解为零点的确定分布。

**证明。** 将多项式写为 $\varphi(x)=\sum_{j=0}^d c_j x^j$。引入经验高斯矩 $M_{j,N}=N^{-1}\sum_iG_i^j$，因此
$$
 A_N(\varphi)=\sum_{j=0}^d c_j Q_N^{-j/2}M_{j,N}.
$$
由大数律，每个 $M_{j,N}$ 趋于有限的 $\mathbb E G^j$；由中心极限定理或二阶矩估计，$M_{j,N}-\mathbb E G^j=O_p(N^{-1/2})$，且 $Q_N-1=O_p(N^{-1/2})$。在事件 $|Q_N-1|\le1/2$ 上，对每个固定 $j$ 用标量 Taylor 公式，
$$
 Q_N^{-j/2}=1-\frac j2(Q_N-1)+O((Q_N-1)^2).
$$
该事件概率趋一，Taylor 余项乘有限个 $M_{j,N}=O_p(1)$ 后给 $O_p(N^{-1})$。代入上式得
$$
 \begin{aligned}
 A_N(\varphi)
 &=\frac1N\sum_i\varphi(G_i)
   -\frac12(Q_N-1)\frac1N\sum_iG_i\varphi'(G_i)
   +O_p(N^{-1})\\
 &=\frac1N\sum_i\varphi(G_i)
   -\frac12k_\varphi(Q_N-1)+O_p(N^{-1}).
 \end{aligned}
$$
第二步用 $N^{-1}\sum_i G_i\varphi'(G_i)-k_\varphi=O_p(N^{-1/2})$，再与 $Q_N-1$ 相乘，故误差是 $O_p(N^{-1})$。于是
$$
 \sqrt N(A_N(\varphi)-m_\varphi)=
 \frac1{\sqrt N}\sum_{i=1}^N
 \Big[\varphi(G_i)-m_\varphi-\tfrac12k_\varphi(G_i^2-1)\Big]+o_p(1).
 \tag{20.3}
$$
右边括号中的变量独立同分布、均值零且具有有限二阶矩。应用普通中心极限定理与 Slutsky 定理，得到 (20.1) 及 (20.2) 的第一个方差公式。

为了简化这个方差，由标准正态密度 $\gamma(x)=(2\pi)^{-1/2}e^{-x^2/2}$ 的导数关系 $\gamma'=-x\gamma$，分部积分给
$$
 k_\varphi=\int x\varphi'(x)\gamma(x)dx
 =\int (x^2-1)\varphi(x)\gamma(x)dx.
$$
在这里多项式乘高斯密度趋零，保证无边界项。因此 $k_\varphi=\operatorname{Cov}(\varphi(G),G^2-1)$，又 $\operatorname{Var}(G^2-1)=3-1=2$，展开第一个方差式便得到第二个。其非负性也可由 Cauchy–Schwarz 得到。

从 $L^2$ 的角度看，减去的 $\tfrac12k_\varphi(G^2-1)$ 正是中心化观测 $\varphi(G)-m_\varphi$ 在唯一能量方向 $G^2-1$ 上的正交投影。固定总平方和将这一方向的经验涨落精确消去，不影响与它正交的观测方向的一阶中心极限方差。

**推论 20.2（有限组观测的联合中心极限）。** 对固定的多项式组 $\varphi_1,\ldots,\varphi_r$，对应中心化经验矩向量乘 $\sqrt N$ 后趋于中心多元正态，其协方差矩阵元素为
$$
 \Sigma_{ij}=\operatorname{Cov}(\varphi_i(G),\varphi_j(G))
 -\tfrac12 k_{\varphi_i} k_{\varphi_j}.
 \tag{20.4}
$$

**证明。** 对任意固定实系数 $c_1,\ldots,c_r$，线性组合仍为一个固定多项式，定理20.1 适用于该组合。展开 (20.2) 的方差即给相应的二次型 $\sum_{i,j}c_ic_j\Sigma_{ij}$。该矩阵非负，因为它同时是减去正交投影后的变量组的协方差矩阵；由 Cramér–Wold 定理得到联合收敛。

## 20.3 四阶统计量的精确有限维核对

取 $\varphi(x)=x^4$，标准正态的四阶、六阶、八阶矩分别是 $3,15,105$，可由高斯分部积分递推得到。于是
$$
 m_\varphi=3,\quad
 k_\varphi=\mathbb E(4G^4)=12,\quad
 \Sigma_\varphi=(105-9)-12^2/2=24.
$$
这比独立标准高斯样本的经验四阶矩的中心极限方差96小得多。第19章的精确球面矩公式也能给一个不依赖本章极限推导的核对。记 $A_N=N^{-1}\sum_iV_i^4$，则
$$
 \begin{aligned}
 \mathbb E V_1^4&=\frac{3N}{N+2},\\
 \mathbb E V_1^8&=\frac{105N^3}{(N+2)(N+4)(N+6)},\\
 \mathbb E V_1^4V_2^4&=\frac{9N^3}{(N+2)(N+4)(N+6)}.
 \end{aligned}
$$
利用交换对称，把 $A_N^2$ 展开成 $N$ 个同指标项与 $N(N-1)$ 个不同指标项，由此可算
$$
 N\operatorname{Var}(A_N)
 =\frac{24N^3(N-1)}{(N+2)^2(N+4)(N+6)}
 \longrightarrow24.
$$
且 $\sqrt N(\mathbb E A_N-3)=-6\sqrt N/(N+2)\to0$，因此以高斯极限均值三为中心没有额外的一阶偏差。这个有限维方差核对与定理20.1 一致，但方差收敛本身并不能替代 (20.3) 的中心极限证明。

若选择 $\varphi(x)=x^2$，则 $k_\varphi=2$、独立高斯平方的方差为二，式 (20.2) 得零。这与能量球上的经验平方恒等于一完全相符。下一章将进一步加入总速度和固定的约束，观察另一条独立的一阶涨落方向如何被删掉。

## 20.4 习题

<div data-mb-exercise="ch20-ex01">

**20.1** 对 $\varphi(x)=x$ 与 $\varphi(x)=x^2$，分别求 $m_\varphi,k_\varphi,\Sigma_\varphi$，解释两种结果的差别。

</div>

<div data-mb-exercise="ch20-ex02">

**20.2** 对 $\varphi(x)=x^3$，求其能量球经验矩的中心极限分布，并与独立标准高斯样本的经验三阶矩作比较。

</div>

<div data-mb-exercise="ch20-ex03">

**20.3** 写出 $\varphi(x)=x^4$ 的中心化修正变量，并用高斯偶次矩直接计算它的方差。核对结果等于24。

</div>

<div data-mb-exercise="ch20-ex04">

**20.4** 对观测组 $\varphi_1(x)=x,\varphi_2(x)=x^3$，求式 (20.4) 的二阶协方差矩阵。为什么该组的能量投影不改变任何矩阵元素？

</div>

<div data-mb-exercise="ch20-ex05">

**20.5** 令 $\varphi(x)=x^2-1+cx^4$，其中 $c\in\mathbb R$ 固定。求其极限均值和中心极限方差，并说明为什么添加的 $x^2-1$ 不改变任何有限 $N$ 下的经验观测值。

</div>

[查看习题解答](SOLUTIONS.md#第二十章)
