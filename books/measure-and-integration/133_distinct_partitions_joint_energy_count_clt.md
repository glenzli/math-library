# 第一百三十三章　互异正整数分拆的部件数与能量联合中心极限定理

第132章从独立 Bernoulli 的整数能量得到分拆重数的尖锐渐近。若在固定整数的所有不同部件分拆间均匀取样，另一个自然观测量是部件总数。为了理解它，需保留正则系综下部件数和能量之间的相关性，不能把两个量的边缘 Gaussian 近似误作独立。本章证明精确的二维联合中心极限，下一章再证明二维局部极限，以允许对单个整数能量作条件化。

## 133.1 联合正则系综

给定 $t>0$，取相互独立的 Bernoulli 随机变量 $\xi_j$（$j\ge1$），其成功概率

$$
p_j=\frac1{1+e^{tj}}.
$$

令

$$
K_t=\sum_{j\ge1}\xi_j,\qquad X_t=\sum_{j\ge1}j\xi_j .
$$

因为 $\sum_j p_j<\infty$，Borel–Cantelli 蕴含几乎必然只有有限多个 $\xi_j=1$，所以两个和都是有限的非负整数。实际上 $\sum_jj^m p_j<\infty$ 对每个固定非负整数 $m$ 成立，可用独立性和绝对收敛计算均值、方差、协方差。设

$$
k_t=\mathbb E_t K_t,\quad m_t=\mathbb E_t X_t,\quad
A_t=\operatorname{Var}_t K_t,\quad
B_t=\operatorname{Cov}_t(K_t,X_t),\quad
V_t=\operatorname{Var}_t X_t.
$$

直接计算给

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

此式由有限乘积及尾部零成功概率乘积的极限获得，后者严格正，因为 $\sum_jp_j<\infty$。因此给定 $X_t=n$，成功集合在所有和为 $n$ 的不同正整数部件集合中均匀分布，与 $t$ 无关。这一事实是下一章从独立模型回到固定能量模型的桥梁。

## 133.2 期望、协方差矩阵与其严格正性

写 $p(x)=(1+e^x)^{-1}$、$q(x)=p(x)(1-p(x))=-p'(x)$，并记

$$
\ell=\log2,\qquad C=\frac{\pi^2}{12}.
$$

有积分

$$
\int_0^\infty p(x)dx=\ell,\qquad
\int_0^\infty xp(x)dx=C .
$$

第一式由 $p(x)=-\frac d{dx}\log(1+e^{-x})$，第二式在第132章已计算。由分部积分及指数衰减，

$$
\int_0^\infty q(x)dx=\frac12,\quad
\int_0^\infty xq(x)dx=\ell,\quad
\int_0^\infty x^2q(x)dx=2C.
$$

第132章的二阶梯形估计适用于这些函数及其乘有限次幂的函数，因为其二阶导数都绝对可积。对 $p$ 有 $p(0)=1/2$，对 $xp$、$xq$、$x^2q$ 的零点值为零，对 $q$ 有 $q(0)=1/4$。故

$$
\begin{aligned}
k_t&=\ell t^{-1}-\tfrac14+O(t),&
m_t&=Ct^{-2}+O(1),\\
A_t&=\tfrac12t^{-1}-\tfrac18+O(t),&
B_t&=\ell t^{-2}+O(1),&
V_t&=2Ct^{-3}+O(t^{-1}).
\end{aligned}
$$

考虑不同尺度下的中心化向量

$$
Y_t=\left(t^{1/2}(K_t-k_t),\ t^{3/2}(X_t-m_t)\right).
$$

其协方差矩阵趋于

$$
\Sigma=\begin{pmatrix}1/2&\ell\\ \ell&2C\end{pmatrix}.
$$

$\Sigma$ 严格正定，不需要比较两个超越常数的数值。事实上对任意 $(u,v)\ne(0,0)$，

$$
(u,v)\Sigma(u,v)^\mathsf T
=\int_0^\infty(u+vx)^2q(x)dx>0
$$

因为 $q$ 严格正，非零一次多项式只在至多一个点为零。特别 $\det\Sigma=C-\ell^2>0$。相关系数趋于 $\ell/\sqrt C>0$，所以忽略相关性会改变固定能量下的部件数方差。

## 133.3 联合中心极限的直接验证

固定实数 $u,v$，定义

$$
W_{tj}=t^{1/2}(u+vtj)(\xi_j-p_j).
$$

则 $uY_{t,1}+vY_{t,2}=\sum_j W_{tj}$。该和的方差趋于 $s^2=(u,v)\Sigma(u,v)^\mathsf T$，由上一节给出。第三绝对矩总和趋零：Bernoulli 的中心三阶绝对矩为

$$
\mathbb E|\xi_j-p_j|^3=p_j(1-p_j)[(1-p_j)^2+p_j^2]\le p_j(1-p_j).
$$

又固定 $u,v$ 后，$|u+vx|^3q(x)\le C_{u,v}(1+x^3)e^{-x}$ 对 $x\ge0$ 成立。函数右端的采样和为 $O(t^{-1})$（用积分比较或第132章梯形估计），所以

$$
\sum_j\mathbb E|W_{tj}|^3=O(t^{1/2})\longrightarrow0.
$$

为严格处理无限三角阵列，直接用特征函数展开。实数 $w$ 的指数 Taylor 余项满足

$$
|e^{iw}-1-iw+w^2/2|\le |w|^3/6.
$$

由于 $W_{tj}$ 零均值，令 $z_{tj}=\mathbb E e^{iW_{tj}}-1$，可写

$$
z_{tj}=-\tfrac12\mathbb E W_{tj}^2+r_{tj},\qquad
\sum_j|r_{tj}|\le\tfrac16\sum_j\mathbb E|W_{tj}|^3\to0.
$$

由单项方差 $\mathbb E W_{tj}^2\le t\,\sup_{x\ge0}(u+vx)^2q(x)=O(t)$，并且 $\max_j|r_{tj}|\le\sum_j|r_{tj}|\to0$，有 $\sup_j|z_{tj}|\to0$；又 $\sum_j|z_{tj}|$ 有界。因此 $\sum_j|z_{tj}|^2=o(1)$。对充分小的 $t$，各 $1+z_{tj}$ 位于以一为中心半径 $1/2$ 的圆中，可取同一解析对数分支，在其中 $\log(1+z)=z+O(|z|^2)$。由独立性和无限乘积的绝对收敛，

$$
\log\prod_{j\ge1}\mathbb E e^{iW_{tj}}
=-\tfrac12\sum_j\mathbb E W_{tj}^2+o(1)
\longrightarrow-\tfrac12s^2 .
$$

这里对数左侧表示逐因子对数的和。原随机和几乎处处收敛：$\sum_j \xi_j$ 有限，而确定性中心化级数绝对可和，因此有限乘积极限确为该和的特征函数。这证明对任意 $(u,v)$，

$$
\mathbb E e^{i(uY_{t,1}+vY_{t,2})}
\longrightarrow e^{-(u,v)\Sigma(u,v)^\mathsf T/2}.
$$

右端是中心二维 Gaussian 的特征函数，且在原点连续。由特征函数连续性定理，

$$
\boxed{Y_t\ \Rightarrow\ N(0,\Sigma)\qquad(t\downarrow0).}
$$

## 133.4 线性回归残差与条件方差候选

令 $G=(G_1,G_2)\sim N(0,\Sigma)$，定义

$$
R=G_1-\frac{\ell}{2C}G_2 .
$$

它与 $G_2$ 的协方差为零，联合 Gaussian 的零协方差推出独立（其二元特征函数恰为各边缘特征函数之积）。故

$$
\tau^2:=\operatorname{Var}R
=\frac12-\frac{\ell^2}{2C}=\frac{C-\ell^2}{2C}>0.
$$

在正则模型中相应构造

$$
R_t=t^{1/2}(K_t-k_t)-\frac{\ell}{2C}t^{3/2}(X_t-m_t).
$$

由联合中心极限，$(R_t,t^{3/2}(X_t-m_t))$ 渐近分布为独立的 $N(0,\tau^2)$ 与 $N(0,2C)$。这给出在能量固定在其中心附近时部件数的候选归一化方差。然而联合弱收敛本身不能证明给定 $X_t=n$ 后的分布，因为其条件事件的概率趋零。下一章须控制二维整数特征函数，分别获得联合点概率和能量点概率的相对尺度，才能严谨得到条件极限。

## 习题

<div data-mb-exercise="ch133-ex01">

验证成功集合的 Gibbs 概率公式，并证明给定整数能量后的分拆均匀性。

</div>

<div data-mb-exercise="ch133-ex02">

求部件数均值和方差、能量协方差的渐近展开，包括由梯形公式产生的常数项。

</div>

<div data-mb-exercise="ch133-ex03">

证明极限协方差矩阵 $\Sigma$ 严格正定，并求极限相关系数。

</div>

<div data-mb-exercise="ch133-ex04">

用第三绝对矩和乘积对数估计建立上述二维联合中心极限，解释无限乘积和余项收敛。

</div>

<div data-mb-exercise="ch133-ex05">

求 Gaussian 回归残差的方差，证明其渐近独立于标准化能量，并解释为何不能仅由联合弱收敛得到整数单点条件定理。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十三章)
