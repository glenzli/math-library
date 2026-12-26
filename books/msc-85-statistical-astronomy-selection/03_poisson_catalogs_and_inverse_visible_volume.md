# 第三章　怎样用有限目录估计空间数密度

设一份合成目录里有六颗亮天体、两颗暗天体，能否直接说亮天体在空间中多三倍？如果亮类进入目录的体积是暗类的四倍，两边的计数来自不同大小的空间。因此应先给每个对象分配一个体积权重，再加总同类计数。用 Poisson 模型可以精确回答这种估计何时无偏、起伏多大，以及哪一类对象完全无法从目录中识别。

## 3.1　把有限巡天写成带选择的 Poisson 目录

取空间观测窗 $\mathcal D\subset\mathbb R^3$，假定其体积 $|\mathcal D|\in(0,\infty)$。天体的标记是绝对星等 $M\in\mathbb R$。令 $\Lambda(\mathrm dM)$ 为总体的有限非负数密度测度，单位为每单位空间体积。均匀模型给底层位置与星等的平均计数测度 $\mathrm d^3x\,\Lambda(\mathrm dM)$。这包含连续星等密度，也允许一些离散光度群。

在观测窗内，设底层天体数 $N_0$ 服从均值 $\lambda_0=|\mathcal D|\Lambda(\mathbb R)$ 的 Poisson 分布。给定 $N_0$，各天体独立，位置在观测窗均匀分布，星等服从归一后的 $\Lambda$ 且与位置独立。如果 $\lambda_0=0$，直接取 $N_0=0$。

定义**选择函数** $s(\mathbf x,M)\in[0,1]$ 为给定真实位置和星等时，一个天体进入目录的概率。假定给定底层天体后，入选决定彼此独立。在第一章的纯通量截断中，这个函数就是是否通过阈值的指示函数。它也可用来表达给定位置和星等下不完全但已知的检测概率。定义

$$
V(M)=\int_{\mathcal D}s(\mathbf x,M)\,\mathrm d^3x .
\tag{3.1}
$$

$V(M)$ 是该星等的有效体积，介于零和 $|\mathcal D|$ 之间。在纯通量截断与第一章的几何下，它就是相应的 $V_{\max}$。

**命题 3.1（Poisson 目录的选择）。** 在上述模型中，不交叠星等集合 $B$ 的入选计数相互独立且为 Poisson，其中各自均值为

$$
\lambda_B=\int_B V(M)\Lambda(\mathrm dM).
\tag{3.2}
$$

当 $\lambda=\lambda_{\mathbb R}>0$ 时，给定入选总数 $N$，各目录星等独立同分布，其分布为 $\lambda^{-1}V(M)\Lambda(\mathrm dM)$。

**证明。** 在 $\lambda_0>0$ 时，对一个底层天体，由位置及星等积分，入选并落在 $B$ 的概率是 $\lambda_B/\lambda_0$。取有限个不交叠集合 $B_j$，给定底层个数，各天体独立地落入这些类别或其余类别。于是计数的联合概率生成函数为

$$
\mathbb E\left[\left(1+\sum_j(\lambda_{B_j}/\lambda_0)(z_j-1)\right)^{N_0}\right]
=\prod_j e^{\lambda_{B_j}(z_j-1)} .
$$

右边是独立 Poisson 计数的生成函数。对于一个已入选的天体，其星等落在 $B$ 的条件概率是 $\lambda_B/\lambda$。给定底层个数及哪些天体入选后，入选星等仍彼此独立，并各有这个相同的条件分布。因此只给定入选个数后，结论仍然成立。若 $\lambda_0=0$，所有计数恒为零。$\square$

## 3.2　有效体积进入分母

若关心一个星等区间 $B$ 的总体数密度 $\Lambda(B)$，可在入选目录中把每个星等 $M_i\in B$ 的天体加权为 $1/V(M_i)$。记

$$
\widehat n_B=\sum_{i=1}^N\frac{\mathbf 1_{\{M_i\in B\}}}{V(M_i)} .
\tag{3.3}
$$

在 $V(M)=0$ 的星等处约定权重为零，因为这种天体在模型下没有正概率入选。若选择是纯通量截断，这就是 $1/V_{\max}$ 估计。它的单位为数目每体积。如果想报告每星等的平均密度，可再除以星等箱宽。关于这一估计在光度函数中的使用与方向相关体积，见 [Felten，1976，§I–II](https://adsabs.harvard.edu/pdf/1976ApJ...207..700F)。

**定理 3.2（逆体积估计的期望与方差）。** 在命题 3.1 的模型下，

$$
\mathbb E\widehat n_B=\Lambda(B\cap\{V>0\}).
\tag{3.4}
$$

如果 $\int_{B\cap\{V>0\}}V^{-1}\,\mathrm d\Lambda<\infty$，则

$$
\operatorname{Var}(\widehat n_B)
=\int_{B\cap\{V>0\}}\frac{1}{V(M)}\,\Lambda(\mathrm dM).
\tag{3.5}
$$

尤其在 $V>0$ 对 $B$ 内 $\Lambda$ 几乎处处成立时，$\widehat n_B$ 对 $\Lambda(B)$ 无偏。

**证明。** 用 $\lambda=\lambda_{\mathbb R}>0$ 的情况。令 $w(M)$ 表示 (3.3) 中的单项权重，由命题 3.1，给定 $N$ 时，$\widehat n_B$ 是 $N$ 个同分布且独立的权重的和。这些权重来自分布 $\lambda^{-1}V\,\mathrm d\Lambda$，记其中一个的均值为 $\mu_w$。于是 $\mathbb E[\widehat n_B\mid N]=N\mu_w$，取期望得到 $\lambda\mu_w=\int w(M)V(M)\,\Lambda(\mathrm dM)$。代入 $w$ 就是 (3.4)。

平方可积时，$\operatorname{Var}(\widehat n_B\mid N)=N\,\operatorname{Var}(w)$。用全方差公式及 Poisson 的 $\mathbb E N=\operatorname{Var}(N)=\lambda$，得

$$
\operatorname{Var}(\widehat n_B)
=\lambda\operatorname{Var}(w)+\lambda\mu_w^2
=\int w(M)^2V(M)\,\Lambda(\mathrm dM).
$$

这就是 (3.5)。若 $\lambda=0$，$V\,\mathrm d\Lambda$ 为零测度，两式的有效部分和目录计数都为零。$\square$

在均匀位置模型中，一个给定星等的入选概率为 $V(M)/|\mathcal D|$。因此 $1/V(M)$ 可以看成先按入选概率倒数加权，再除以观测窗总体积。这个解释也说明了为什么体积很小的入选对象会得到很大的权重。

**例 3.1（两类合成天体）。** 用归一体积单位，暗类的 $V_{\mathrm f}=1$，亮类的 $V_{\mathrm b}=4$。一次合成目录中，暗类计数为 $2$，亮类为 $6$。两类密度估计分别为 $2/1=2$ 与 $6/4=3/2$，合计 $7/2$。若把这两类看作离散星等且有效体积已知，Poisson 方差估计用 $N_{\mathrm f}/V_{\mathrm f}^2+N_{\mathrm b}/V_{\mathrm b}^2$，此处是 $2+6/16=19/8$。它对 (3.5) 的方差无偏，因为 $\mathbb E[N_j]=V_j\Lambda(\{M_j\})$。

## 3.3　非均匀密度和零体积留下不同的问题

若数密度还乘一个在 $\mathcal D$ 上可积的空间因子 $\rho(\mathbf x)\ge0$，平均计数变为 $\rho(\mathbf x)\,\mathrm d^3x\,\Lambda(\mathrm dM)$。则入选后星等的平均计数测度是

$$
V_\rho(M)\Lambda(\mathrm dM),\qquad
V_\rho(M)=\int_{\mathcal D}\rho(\mathbf x)s(\mathbf x,M)\,\mathrm d^3x .
$$

此时依然用几何体积 $V$ 作权重，会给出期望 $\int_{B\cap\{V>0\}}(V_\rho/V)\,\mathrm d\Lambda$。例如观测窗分为等体积的内、外两层，各为 $1$，密度因子分别为 $3/2$ 和 $1/2$。若亮类可遍及两层，暗类只进入内层，则亮类的 $V_\rho/V=1$，暗类的 $V_\rho/V=3/2$。窗的体积平均密度因子本来是 $1$，却只有暗类的简单逆体积估计被放大。若已知 $\rho$ 并在目标尺度上归一化，可以使用 $V_\rho$ 作分母，通过同样的期望计算校正这个放大。

若在星等集合 $A$ 上 $V=0$，情况更强。给总体 $\Lambda$ 加上任意一个支撑于 $A$ 的有限非负测度，乘上 $V$ 后得到的入选星等测度仍然相同。因为 $s\ge0$，$V(M)=0$ 也意味着在该星等下几乎所有位置的 $s$ 都为零，所以记录了位置的目录也没有变化。由命题 3.1 的同一选择计算，两种总体给出相同的观测分布。因此单凭这份目录，$A$ 内的数密度无法辨认；在几乎零而尚未为零的体积区间，(3.5) 则说明校正仍可能有很大的计数起伏。

## 习题

<div data-mb-exercise="inverse-volume-count-and-variance">

**3.1　由一份合成目录估计总密度。** 两个离散星等群的有效体积分别为 $2$ 和 $5$，观察到的计数分别为 $3$ 和 $10$。求两组的密度估计、合计及 Poisson 方差的无偏估计。

</div>

<div data-mb-exercise="conditional-poisson-class-fraction">

**3.2　给定总数后哪类更常见？** 两类天体的实际空间数密度均为 $2$，有效体积分别为 $1$ 和 $3$。求两类入选计数的 Poisson 均值；在目录恰好有 $4$ 个对象时，求体积较小的那类恰有 $1$ 个的条件概率。

</div>

<div data-mb-exercise="known-nonuniform-density-effective-volume">

**3.3　用已知空间因子重新计算体积。** 观测窗内层、外层体积分别为 $1,2$，密度因子分别为 $2,1/2$。暗类只能进入内层，亮类可进两层。求两类按几何体积校正时的期望倍率、以及使用已知密度因子时的有效体积。

</div>

<div data-mb-exercise="zero-selection-from-inner-distance-cut">

**3.4　内径截断造成不可识别。** 巡天同时有 $r_{\min}>0$ 和 $m\le m_{\mathrm{lim}}$，且外径足够大于 $r_{\min}$。求哪些绝对星等拥有零可见体积。若把这些星等处的数密度加倍，目录的分布怎样变化？

</div>

<div data-mb-exercise="inverse-volume-divergent-variance">

**3.5　处处能入选仍可能有无限方差。** 用标记 $u\in(0,1)$ 表示一个合成亮度坐标，取 $\Lambda(\mathrm du)=\mathrm du$，有效体积 $V(u)=u$。求对整个区间使用逆体积估计的期望，并判断方差是否有限。若只估计 $u\ge\varepsilon$ 的数密度（$0<\varepsilon<1$），求期望与方差。

</div>

[查看习题解答](SOLUTIONS.md#第三章)
