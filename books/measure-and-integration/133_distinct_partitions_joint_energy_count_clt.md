# 第一百三十三章　互异正整数分拆的部件数与能量联合中心极限定理

第132章通过能量的局部极限定理获得互异正整数分拆数的精确相对渐近。本章研究 Gibbs 分布下部件数与能量的联合波动，计算极限协方差矩阵，并证明二维联合中心极限定理。部件数与能量相关；固定整数能量后的条件分布需要进一步证明二维局部极限定理，将在下一章讨论。

## 133.1 Gibbs 分布与能量、部件数的联合分布

给定 $t>0$，取相互独立的 Bernoulli 随机变量 $\xi_j$（$j\ge1$），成功概率为

$$
p_j=\frac1{1+e^{tj}}.
$$

令

$$
K_t=\sum_{j\ge1}\xi_j,\qquad X_t=\sum_{j\ge1}j\xi_j .
$$

因为 $\sum_j p_j<\infty$，由 Borel–Cantelli 引理可知几乎必然只有有限多个 $\xi_j=1$，故两个随机和均为有限非负整数值。级数 $\sum_jj^m p_j<\infty$ 对每个固定非负整数 $m$ 成立；由非负求和计算期望；对于各中心化部分和，由独立性知尾部平方范数为尾方差和，其趋于零，故在 $L^2$ 中收敛，可计算方差及协方差。设

$$
k_t=\mathbb E_t K_t,\quad m_t=\mathbb E_t X_t,\quad
A_t=\operatorname{Var}_t K_t,\quad
B_t=\operatorname{Cov}_t(K_t,X_t),\quad
V_t=\operatorname{Var}_t X_t.
$$

由独立性及求和公式得

$$
k_t=\sum_jp_j,\quad m_t=\sum_jjp_j,\quad
A_t=\sum_jp_j(1-p_j),\quad
B_t=\sum_jjp_j(1-p_j),\quad
V_t=\sum_jj^2p_j(1-p_j).
$$

对指定有限集合 $S\subset\mathbb N$，成功部件集合恰为 $S$ 的概率是

$$
\mathbb P_t(\{j:\xi_j=1\}=S)
=\frac{e^{-t\sum_{j\in S} j}}{Z(t)},\qquad
Z(t)=\prod_{j\ge1}(1+e^{-tj}).
$$

此式由有限乘积取极限得到；未选部件的概率乘积收敛，后者严格正，因为 $\sum_jp_j<\infty$。故对任意非负整数 $n$（事件有正概率：零对应空集，正整数对应单部件集合），给定 $X_t=n$，成功集合在所有和为 $n$ 的互异正整数部件集合中均匀分布，与 $t$ 无关。由此可用 Gibbs 分布的条件概率研究固定能量下的分拆分布。

## 133.2 期望渐近与极限协方差矩阵的正定性

记 $p(x)=(1+e^x)^{-1}$、$q(x)=p(x)(1-p(x))=-p'(x)$，并定义下列常数

$$
\ell=\log2,\qquad C=\frac{\pi^2}{12}.
$$

首先计算下列积分：

$$
\int_0^\infty p(x)dx=\ell,\qquad
\int_0^\infty xp(x)dx=C .
$$

第一式利用 $p(x)=-\frac d{dx}\log(1+e^{-x})$，第二式见第132章。由分部积分及指数衰减，

$$
\int_0^\infty q(x)dx=\frac12,\quad
\int_0^\infty xq(x)dx=\ell,\quad
\int_0^\infty x^2q(x)dx=2C.
$$

第132章的二阶梯形求积估计适用于这些函数及其乘以固定非负整数幂后的函数，因为其二阶导数都绝对可积。对 $p$ 有 $p(0)=1/2$，对 $xp$、$xq$、$x^2q$ 在零点的值为零，对 $q$ 有 $q(0)=1/4$。故

$$
\begin{aligned}
k_t&=\ell t^{-1}-\tfrac14+O(t),&
m_t&=Ct^{-2}+O(1),\\
A_t&=\tfrac12t^{-1}-\tfrac18+O(t),&
B_t&=\ell t^{-2}+O(1),&
V_t&=2Ct^{-3}+O(t^{-1}).
\end{aligned}
$$

考虑按不同尺度归一化的中心向量

$$
Y_t=\left(t^{1/2}(K_t-k_t),\ t^{3/2}(X_t-m_t)\right).
$$

其协方差矩阵趋于

$$
\Sigma=\begin{pmatrix}1/2&\ell\\ \ell&2C\end{pmatrix}.
$$

$\Sigma$ 的严格正定性可由积分表示得到：对任意 $(u,v)\ne(0,0)$，

$$
(u,v)\Sigma(u,v)^\mathsf T
=\int_0^\infty(u+vx)^2q(x)dx>0
$$

因为 $q$ 严格正，非零次数不超过一次的实多项式至多有一个零点。特别地， $\det\Sigma=C-\ell^2>0$。相关系数趋于 $\ell/\sqrt C>0$，这表明极限高斯模型的条件方差不同于部件数的边缘方差（实际整数条件极限见下一章）。

## 133.3 联合中心极限定理的特征函数证明

固定实数 $u,v$，定义

$$
W_{tj}=t^{1/2}(u+vtj)(\xi_j-p_j).
$$

则 $uY_{t,1}+vY_{t,2}=\sum_j W_{tj}$。该和的方差趋于 $s^2=(u,v)\Sigma(u,v)^\mathsf T$，见上一节。三阶绝对中心矩之和趋零：Bernoulli 的三阶绝对中心矩为

$$
\mathbb E|\xi_j-p_j|^3=p_j(1-p_j)[(1-p_j)^2+p_j^2]\le p_j(1-p_j).
$$

固定 $u,v$ 后，$|u+vx|^3q(x)\le C_{u,v}(1+x^3)e^{-x}$ 对 $x\ge0$ 成立。右端函数在网格上的求和为 $O(t^{-1})$（用积分比较或第132章梯形求积估计），所以

$$
\sum_j\mathbb E|W_{tj}|^3=O(t^{1/2})\longrightarrow0.
$$

以下利用特征函数展开证明具有无穷多项的三角阵列的极限。实数 $w$ 的指数 Taylor 余项满足

$$
|e^{iw}-1-iw+w^2/2|\le |w|^3/6.
$$

由于 $W_{tj}$ 零均值，令 $z_{tj}=\mathbb E e^{iW_{tj}}-1$，可写

$$
z_{tj}=-\tfrac12\mathbb E W_{tj}^2+r_{tj},\qquad
\sum_j|r_{tj}|\le\tfrac16\sum_j\mathbb E|W_{tj}|^3\to0.
$$

由单项方差 $\mathbb E W_{tj}^2\le t\,\sup_{x\ge0}(u+vx)^2q(x)=O(t)$，并且 $\max_j|r_{tj}|\le\sum_j|r_{tj}|\to0$，有 $\sup_j|z_{tj}|\to0$；又 $\sum_j|z_{tj}|$ 有界。因此 $\sum_j|z_{tj}|^2=o(1)$。对充分小的 $t$，各 $1+z_{tj}$ 位于以1为中心、半径 $1/2$ 的圆盘内，可取同一解析对数分支，并在该圆盘内使用 $\log(1+z)=z+O(|z|^2)$。由独立性和无限乘积的绝对收敛，

$$
\log\prod_{j\ge1}\mathbb E e^{iW_{tj}}
=-\tfrac12\sum_j\mathbb E W_{tj}^2+o(1)
\longrightarrow-\tfrac12s^2 .
$$

左端表示各因子在上述分支下的对数之和。原随机级数几乎处处收敛：$\sum_j \xi_j$ 有限，而由中心化产生的确定性级数绝对可和，因此有限乘积极限确为该和的特征函数。这证明对任意 $(u,v)$，

$$
\mathbb E e^{i(uY_{t,1}+vY_{t,2})}
\longrightarrow e^{-(u,v)\Sigma(u,v)^\mathsf T/2}.
$$

右端是二维中心高斯的特征函数，且在原点连续。由特征函数连续性定理，

$$
\boxed{Y_t\ \Rightarrow\ N(0,\Sigma)\qquad(t\downarrow0).}
$$

## 133.4 高斯回归残差与条件方差参数

令 $G=(G_1,G_2)\sim N(0,\Sigma)$，定义

$$
R=G_1-\frac{\ell}{2C}G_2 .
$$

它与 $G_2$ 的协方差为零，联合高斯向量的零协方差蕴含独立性（其二元特征函数恰为各边缘特征函数之积）。故

![部件数和能量的联合高斯等值线及回归线](assets/figures/ch133-gaussian-covariance-regression.svg)

图133.1　令横轴 v 为归一化能量、纵轴 u 为归一化部件数。联合高斯协方差决定倾斜椭圆；虚线为回归均值 u=(ln2)v/(2C)，在 v=0 处，竖线标出残差的标准差 τ。椭圆表示等 Mahalanobis 距离，而非一维标准差覆盖概率。

$$
\tau^2:=\operatorname{Var}R
=\frac12-\frac{\ell^2}{2C}=\frac{C-\ell^2}{2C}>0.
$$

对实际 Gibbs 分布，定义相应的残差

$$
R_t=t^{1/2}(K_t-k_t)-\frac{\ell}{2C}t^{3/2}(X_t-m_t).
$$

由联合中心极限定理，$(R_t,t^{3/2}(X_t-m_t))$ 联合收敛到相互独立的 $N(0,\tau^2)$ 与 $N(0,2C)$。由此得到极限高斯向量在第二分量固定时第一分量的条件方差参数，但尚未证明实际条件分布的矩收敛。但仅凭联合弱收敛不能确定给定 $X_t=n$ 下的条件极限，因为由第132章一致局部极限定理，所有整数能量事件的概率均为 $O(t^{3/2})$。下一章须估计二维整数特征函数，分别控制联合格点概率和能量格点概率在相应尺度下的误差，才能严谨得到条件极限。

## 133.5 习题

<div data-mb-exercise="ch133-ex01">

验证成功集合的 Gibbs 概率公式，并证明给定整数能量后的分拆均匀性。

</div>

<div data-mb-exercise="ch133-ex02">

求部件数均值和方差、能量协方差的渐近展开，包括由梯形求积公式产生的常数项。

</div>

<div data-mb-exercise="ch133-ex03">

证明极限协方差矩阵 $\Sigma$ 严格正定，并求极限相关系数。

</div>

<div data-mb-exercise="ch133-ex04">

用三阶绝对矩和乘积对数估计建立上述二维联合中心极限定理，解释无限乘积和余项收敛。

</div>

<div data-mb-exercise="ch133-ex05">

求高斯回归残差的方差，证明实际归一化回归残差与能量的联合极限具有独立分量，并解释为何不能仅由联合弱收敛得到整数单点条件定理。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十三章)
