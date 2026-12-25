# 第一章　两个输入的方差，怎样区分单独贡献和交互

一台装置有左右两个开关。每个开关都有两个位置，记作 $-1$ 和 $1$。试验时，四种设置等可能地被选中。右开关在 $-1$ 时，无论怎样拨左开关，读数都是 $-2$；右开关在 $1$ 时，把左开关从 $-1$ 拨到 $1$，读数却会从 $0$ 升到 $4$。左开关究竟该为多少波动负责？只看第一种背景，会以为它毫无作用；只看第二种背景，又会把一次增加 $4$ 当成它一贯的作用。一个办法是把两种背景都算进去，比较左开关两个位置下的平均读数。但这样只得到了平均差，还没有说明为什么同一个动作有时改变读数、有时不改变。要分清波动的来源，我们得把平均效应和这种随背景而变的部分分开，再检查它们的方差能不能相加。

## 1.1 固定一个输入，再对另一个取平均

把每一对输入值看成表中的一个格子。格子里有一个读数，也有一个被抽中的概率。即使两张表的读数完全相同，只要抽取各格子的概率不同，读数的平均水平和波动大小就可能不同。因此，要谈方差，既要给出响应表，也要给出输入怎样抽取。

设 $X,Z$ 为同一次试验中的两个有限值输入。分别用 $\mathcal X,\mathcal Z$ 表示它们以正概率取到的值所组成的集合。记
$$
p_x=\mathbb P(X=x),\qquad q_z=\mathbb P(Z=z),\qquad
w_{xz}=\mathbb P(X=x,Z=z).
$$
以下对 $x,z$ 的求和分别遍历 $\mathcal X,\mathcal Z$。本章的响应由两个输入确定：给定函数 $f:\mathcal X\times\mathcal Z\to\mathbb R$，令 $Y=f(X,Z)$。有限情形下，期望就是按概率加权求和。例如，总均值为 $\mu=\mathbb E[Y]=\sum_{x,z}w_{xz}f(x,z)$。方差是到均值的平方距离的期望，即 $\operatorname{Var}(Y)=\mathbb E[(Y-\mu)^2]$。

在有限情形，$X,Z$ 独立恰好是指对每个 $x\in\mathcal X$ 和 $z\in\mathcal Z$ 都有
$$
w_{xz}=p_xq_z.
\tag{1.1}
$$
这是对抽样概率的要求，不是对响应表的要求。两个开关可以独立抽取，但它们对读数的作用仍可能彼此牵连。

固定 $X=x$，意思是只在这一行中求平均。由于这一行的总概率是 $p_x>0$，行内第 $z$ 格的条件概率是 $w_{xz}/p_x$。按列求平均也一样。于是两个条件均值为
$$
\begin{aligned}
m_X(x)&=\mathbb E[Y\mid X=x]=\sum_z\frac{w_{xz}}{p_x}f(x,z),\\
m_Z(z)&=\mathbb E[Y\mid Z=z]=\sum_x\frac{w_{xz}}{q_z}f(x,z).
\end{aligned}
\tag{1.2}
$$
式 (1.2) 不需要独立性。若式 (1.1) 成立，每一行都用同一组列权重 $q_z$，每一列也都用同一组行权重 $p_x$。这时比较两行，相当于在同一套背景概率下比较两个 $X$ 值，而不是一边换输入值，一边换背景的抽取方式。

**定义 1.1（主效应与剩余交互项）。** 设 $X,Z$ 为有限值输入，正概率支持集分别为 $\mathcal X,\mathcal Z$，且 $Y=f(X,Z)$，其中 $f:\mathcal X\times\mathcal Z\to\mathbb R$。用式 (1.2) 的条件均值和总均值 $\mu=\mathbb E[Y]$，定义
$$
A(x)=m_X(x)-\mu,\qquad B(z)=m_Z(z)-\mu,
$$
以及对每个 $(x,z)\in\mathcal X\times\mathcal Z$ 定义
$$
R(x,z)=f(x,z)-\mu-A(x)-B(z).
$$
$A,B$ 分别称为 $X,Z$ 的主效应，$R$ 称为剩余交互项。代入随机输入，得到 $Y=\mu+A(X)+B(Z)+R(X,Z)$。

主效应度量的是偏离总均值多少，而不是条件均值本身。若直接把两个条件均值相加，两个均值里各带的一份 $\mu$ 就会被重复计入。$\mu+A(x)+B(z)$ 只放一次总均值，再分别加上行和列的平均偏移。它在某一格里还差多少，就由 $R(x,z)$ 记录。这一步只是拆开读数。要把方差也拆开，还得检查各部分相乘以后会发生什么。

## 1.2 为什么三项方差可以相加

零均值只说明一个分量的正负偏移在平均时抵消。两个零均值分量仍可能常常一起偏高、一起偏低，因而乘积的均值不一定为零。展开 $Y-\mu$ 的平方时，真正需要检查的是三个混合乘积。

**命题 1.2（零均值与两两正交）。** 设 $X,Z$ 为独立的有限值输入，正概率支持集分别为 $\mathcal X,\mathcal Z$。设 $Y=f(X,Z)$，其中 $f:\mathcal X\times\mathcal Z\to\mathbb R$。取定义 1.1 的 $A,B,R$，则 $A(X),B(Z),R(X,Z)$ 的均值均为零，且两两正交，即任取两个不同分量，它们的乘积期望为零。此外，对每个 $x\in\mathcal X$ 和每个 $z\in\mathcal Z$，分别有
$$
\sum_{z'}q_{z'}R(x,z')=0,\qquad
\sum_{x'}p_{x'}R(x',z)=0.
\tag{1.3}
$$

**证明。** 先用式 (1.2) 计算
$$
\sum_xp_xm_X(x)=\sum_{x,z}w_{xz}f(x,z)=\mu,\qquad
\sum_zq_zm_Z(z)=\sum_{x,z}w_{xz}f(x,z)=\mu.
$$
所以减去 $\mu$ 后，$\mathbb E[A(X)]=\mathbb E[B(Z)]=0$。再对定义 1.1 中的分解取期望，得到 $\mathbb E[R(X,Z)]=0$。到这一步，还没有用到独立性。

现在把独立性等式 (1.1) 代入式 (1.2)，得到 $m_X(x)=\sum_zq_zf(x,z)$ 和 $m_Z(z)=\sum_xp_xf(x,z)$。于是
$$
\begin{aligned}
\sum_zq_zR(x,z)&=m_X(x)-\mu-A(x)-\mathbb E[B(Z)]=0,\\
\sum_xp_xR(x,z)&=m_Z(z)-\mu-B(z)-\mathbb E[A(X)]=0.
\end{aligned}
$$
这就证明了式 (1.3)。

再用式 (1.1)。对任意实值函数 $h$ 和 $k$，分别定义在 $\mathcal X$ 和 $\mathcal Z$ 上，有
$$
\begin{aligned}
\mathbb E[h(X)k(Z)]
&=\sum_{x,z}p_xq_z h(x)k(z)\\
&=\left(\sum_xp_xh(x)\right)\left(\sum_zq_zk(z)\right)
=\mathbb E[h(X)]\,\mathbb E[k(Z)].
\end{aligned}
\tag{1.4}
$$
取 $h=A,k=B$，由零均值得 $\mathbb E[A(X)B(Z)]=0$。对于含剩余项的乘积，用式 (1.1) 拆开权重，再用式 (1.3)：
$$
\begin{aligned}
\mathbb E[h(X)R(X,Z)]&=\sum_xp_xh(x)\sum_zq_zR(x,z)=0,\\
\mathbb E[k(Z)R(X,Z)]&=\sum_zq_zk(z)\sum_xp_xR(x,z)=0.
\end{aligned}
\tag{1.5}
$$
分别取 $h=A$ 和 $k=B$，便得到另外两个乘积的期望为零。

式 (1.3) 比剩余项的总均值为零更强：无论固定在哪一行，还是固定在哪一列，剩余项都在该行或该列内部抵消。这并不是说每个格子的剩余项都为零。只看平均读数，恰好会漏掉这些抵消掉的变化。

**命题 1.3（方差分解）。** 设 $X,Z$ 为独立的有限值输入，正概率支持集分别为 $\mathcal X,\mathcal Z$。设 $Y=f(X,Z)$，其中 $f:\mathcal X\times\mathcal Z\to\mathbb R$。对定义 1.1 的三个分量，记
$$
V_X=\operatorname{Var}(A(X)),\qquad
V_Z=\operatorname{Var}(B(Z)),\qquad
V_{XZ}=\operatorname{Var}(R(X,Z)).
$$
则总方差 $V=\operatorname{Var}(Y)$ 满足
$$
V=V_X+V_Z+V_{XZ}.
\tag{1.6}
$$
而且，$V=0$ 当且仅当 $f$ 在 $\mathcal X\times\mathcal Z$ 上为常值；此时三项方差全为零。

**证明。** 简记 $U=A(X),T=B(Z),W=R(X,Z)$。由定义 1.1，$Y-\mu=U+T+W$。因此
$$
V=\mathbb E[U^2]+\mathbb E[T^2]+\mathbb E[W^2]
   +2\mathbb E[UT+UW+TW].
$$
命题 1.2 适用于这里的独立有限值输入，所以三个乘积的期望都为零，三个分量也都已是零均值。于是前三个平方期望就是各自的方差，得到式 (1.6)。

另一方面，由式 (1.1)，
$$
V=\sum_{x,z}p_xq_z\bigl(f(x,z)-\mu\bigr)^2.
$$
两个支持集上的概率都为正，所以每一格的权重 $p_xq_z$ 都为正。和为零恰好要求每一格的平方都为零，也就是所有格子的响应都等于 $\mu$。此时由式 (1.6) 和方差的非负性，三项方差也都为零。

**定义 1.4（归一化方差指标）。** 在命题 1.3 的条件下，若总方差 $V>0$，定义两个主效应的方差份额和交互方差份额为
$$
S_X=\frac{V_X}{V},\qquad S_Z=\frac{V_Z}{V},\qquad
S_{XZ}=\frac{V_{XZ}}{V}.
$$

由命题 1.3，三个份额非负，和为 $1$。如果 $V=0$，三个分子也为零，得到的是 $0/0$，所以三个归一化指标都**无定义**。常值响应依然是一个有效的模型，只是没有波动可供分配。与此不同，若 $V>0$ 而某一项方差为零，那一项的份额确实是零。

## 1.3 回到开关的四个读数

**例 1.5（两个对称开关）。** 设 $X,Z$ 独立，各以概率 $1/2$ 取 $-1$ 或 $1$。对响应 $Y=X+2Z+XZ$，求两个主效应、剩余交互项及各自的方差和份额。

**解。** 代入四种设置，得到开头的读数表。由式 (1.1)，每格概率都是 $1/4$；由式 (1.2)，每一行和每一列内部都可取等权平均。
$$
\begin{array}{c|rr|r}
 &z=-1&z=1&m_X(x)\\ \hline
x=-1&-2&0&-1\\
x=1&-2&4&1\\ \hline
m_Z(z)&-2&2&\mu=0
\end{array}
$$
例如，左开关在 $-1$ 时，行平均为 $(-2+0)/2=-1$；在 $1$ 时，行平均为 $(-2+4)/2=1$。总均值为零，所以按定义 1.1，对全部输入值都有
$$
A(x)=x,\qquad B(z)=2z,\qquad
R(x,z)=(x+2z+xz)-x-2z=xz.
$$
由命题 1.2，这三个分量的方差等于各自的平方期望。$X^2=Z^2=(XZ)^2=1$，所以
$$
V_X=1,\qquad V_Z=4,\qquad V_{XZ}=1.
$$
命题 1.3 给出 $V=6$。也可以直接从表中核对：$\mu=0$，四个读数的平方平均是 $(4+0+4+16)/4=6$。按定义 1.4，三个份额分别为
$$
S_X=\frac16,\qquad S_Z=\frac23,\qquad S_{XZ}=\frac16.
$$

固定 $Z=z$，把左开关从 $-1$ 拨到 $1$，读数差是 $2+2z$。其中 $2$ 是在两种背景下平均得到的差，来自主效应 $A$；另外的 $2z$ 来自交互项，恰好让实际差值有时为 $0$、有时为 $4$。所以左开关的主效应份额为 $1/6$，并不是说与左开关有关的波动只出现在这一项里。另有一份波动要同时用两个输入来描述。

## 1.4 输入相关时，哪里出了问题

要看清独立性用在哪里，不必选一个更复杂的响应。保留两个开关各自等概率取正负一的设定，只让它们更常同号，甚至让响应只读其中一个开关。

**例 1.6（相关输入的反例）。** 设 $X,Z$ 的联合分布如下，令 $Y=X$。用定义 1.1 计算三个分量，检验命题 1.2 的正交性和命题 1.3 的方差加法是否仍然成立。
$$
\begin{array}{c|cc}
 & Z=-1 & Z=1\\ \hline
X=-1 &3/8&1/8\\
X=1  &1/8&3/8
\end{array}
$$

**解。** 每行、每列的概率和都是 $1/2$，但同号格子的概率是 $3/8$，并不是独立时的 $1/4$。四格仍都有正概率。由于 $Y=X$ 且 $X$ 对称，$\mu=0$。给定 $X=x$，响应就是 $x$；给定 $Z=z$，按式 (1.2)，$X$ 以概率 $3/4$ 等于 $z$、以概率 $1/4$ 等于 $-z$。所以
$$
m_X(x)=x,\qquad m_Z(z)=\tfrac34 z-\tfrac14 z=\tfrac12 z.
$$
定义 1.1 给出 $A(x)=x,\ B(z)=z/2,\ R(x,z)=-z/2$。三个分量的均值仍为零，却不再两两正交。例如
$$
\mathbb E[B(Z)R(X,Z)]=-\tfrac14\mathbb E[Z^2]=-\tfrac14.
$$
三个分量的方差分别是 $1,1/4,1/4$，相加是 $3/2$，而总方差 $\operatorname{Var}(Y)=\operatorname{Var}(X)=1$。因此原来的方差加法不成立。

这个反例里，固定 $X$ 后怎样改动 $Z$ 都不会改变响应。然而，在这套抽样方式下，知道 $Z$ 会帮助判断 $X$，所以按 $Z$ 求得的条件均值仍会变化。问题不在于响应表缺了格子，而在于给定一个输入后，另一个输入的条件权重不再等于它的边缘权重。条件均值和剩余项仍能计算，也仍然给出读数的代数分解，但不能再把它们的方差当成互不重叠的三份。

## 1.5 各输入只在标称值附近波动

两支仪表常被放在同一个环境里，用它们的差值做报告时，环境造成的共同偏移可能在相减时消掉。单独看两支仪表，各自的方差可以都很大。要知道差值还能波动多少，需要把响应随输入的变化和输入之间的协方差放在一起计算。

**命题 1.7（相关小扰动的矩传播）。** 设 $F:U\to\mathbb R$ 是开集 $U\subseteq\mathbb R^d$ 上的 $C^3$ 函数，$d\ge1$。取标称点 $x_*\in U$ 和均值为零的随机向量 $V\in\mathbb R^d$，假定 $\|V\|\le R<\infty$ 几乎必然，记 $\Sigma=\mathbb E(VV^{\mathsf T})$。取使 $x_*+\varepsilon V$ 留在 $U$ 内同一个闭球的充分小实数 $\varepsilon$，定义 $Y_\varepsilon=F(x_*+\varepsilon V)$。记
$$
L=\nabla F(x_*)^{\mathsf T}V,\qquad
Q=\frac12 V^{\mathsf T}D^2F(x_*)V.
$$
当 $\varepsilon\to0$ 时，
$$
\begin{aligned}
\mathbb E Y_\varepsilon
&=F(x_*)+\frac{\varepsilon^2}{2}\operatorname{tr}(D^2F(x_*)\Sigma)+O(|\varepsilon|^3),\\
\operatorname{Var}(Y_\varepsilon)
&=\varepsilon^2\nabla F(x_*)^{\mathsf T}\Sigma\nabla F(x_*)
  +2\varepsilon^3\operatorname{Cov}(L,Q)+O(\varepsilon^4).
\end{aligned}
\tag{1.7}
$$
若 $\operatorname{Var}(L)=0$，则 $\operatorname{Var}(Y_\varepsilon)=\varepsilon^4\operatorname{Var}(Q)+O(|\varepsilon|^5)$。这些结论允许 $\Sigma$ 奇异，也允许输入分量相关。

**证明。** 固定一个中心为 $x_*$ 的闭球包含在 $U$ 内，让 $|\varepsilon|R$ 不超出球半径。三阶导数在该闭球上有界。沿 $x_*+t\varepsilon V$ 作 Taylor 展开，得 $Y_\varepsilon=F(x_*)+\varepsilon L+\varepsilon^2Q+r_\varepsilon$，且 $|r_\varepsilon|\le C|\varepsilon|^3 R^3$ 几乎必然，常数与样本及 $\varepsilon$ 无关。$L,Q,r_\varepsilon$ 都有界，故所需的期望和协方差均存在。由 $\mathbb E L=0$ 和 $\mathbb E Q=\tfrac12\operatorname{tr}(D^2F(x_*)\Sigma)$ 得第一式。

将中心化后的展开平方。$L$ 的平方项为 $\varepsilon^2\mathbb E L^2$，$L,Q$ 的乘积给 $2\varepsilon^3\operatorname{Cov}(L,Q)$。$Q$ 的平方及所有含余项的乘积均为 $O(\varepsilon^4)$ 或更小，因为 $\|r_\varepsilon-\mathbb E r_\varepsilon\|_\infty\le 2C|\varepsilon|^3R^3$。又 $\mathbb E L^2=\nabla F(x_*)^{\mathsf T}\Sigma\nabla F(x_*)$，得到第二式。若 $\operatorname{Var}(L)=0$，则 $L=0$ 几乎必然，剩下的最早项是 $\varepsilon^4\operatorname{Var}(Q)$，与中心化余项的交叉项至多为 $O(|\varepsilon|^5)$。

**例 1.8（相减时共同偏移划掉多少）。** 取 $x_*=(0,0)$、$F(u,v)=u-v+uv$。令 $V_1,V_2$ 各以相等概率取 $-1,1$，联合分布允许相关，设 $\rho=\mathbb E(V_1V_2)$。此时 $L=V_1-V_2$、$Q=V_1V_2$。$L$ 与 $Q$ 的协方差等于 $\mathbb E(V_2-V_1)=0$，$Q$ 的方差为 $1-\rho^2$。因为响应是二次式，展开无余项，所以
$$
\mathbb E Y_\varepsilon=\varepsilon^2\rho,\qquad
\operatorname{Var}(Y_\varepsilon)=2\varepsilon^2(1-\rho)+\varepsilon^4(1-\rho^2).
$$
若两支仪表总是同向偏移，$\rho=1$，差值中的线性两项逐次抵消，输出恒为 $\varepsilon^2$。若误把它们视作独立，就会多记 $2\varepsilon^2+\varepsilon^4$ 的方差。

线性项 $\nabla F(x_*)^{\mathsf T}\Sigma\nabla F(x_*)$ 是整体方差，展开时的交叉项可以有符号，例 1.8 中的 $-2\rho$ 就来自两个响应斜率的相反方向。若要把一个非负份额分配给每个相关输入，需要另立分配定义。[第八章](08_dependent_inputs_and_shapley_effects.md)采用的是逐组揭示变量时条件方差的增益。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1（不等权的四个格子）。** 设 $X,Z$ 独立，取值均在 $\{0,1\}$，且 $\mathbb P(X=1)=1/4$、$\mathbb P(Z=1)=1/3$。令 $Y=1+4XZ$。求总均值、两个主效应、剩余交互项、总方差，以及三项方差与各自的归一化指标。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2（没有主效应，就没有影响吗）。** 设 $X,Z$ 独立，各以概率 $1/2$ 取 $-1$ 或 $1$，且 $Y=XZ$。求三个效应分量及其归一化方差指标。固定 $Z=1$，改变 $X$ 会不会改变响应？这和算出的主效应是否矛盾？

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3（一个输入只有一个取值）。** 设 $X$ 以概率 $1$ 取 $x_0$，$Z$ 的正概率支持集为非空有限集 $\mathcal Z$，且 $Y=f(X,Z)$，其中 $f:\{x_0\}\times\mathcal Z\to\mathbb R$。说明这两个输入为什么仍然独立，并求三个效应分量。分别讨论 $f(x_0,\cdot)$ 在 $\mathcal Z$ 上为常值和不为常值时的归一化指标。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4（怎样从表中识别零交互）。** 设 $X,Z$ 是独立的有限值输入，正概率支持集分别为 $\mathcal X,\mathcal Z$，且 $Y=f(X,Z)$，其中 $f:\mathcal X\times\mathcal Z\to\mathbb R$。证明下列三条等价：

1. $V_{XZ}=0$。
2. 存在常数 $c$ 以及分别定义在 $\mathcal X,\mathcal Z$ 上的实值函数 $u,v$，使每个格子都满足 $f(x,z)=c+u(x)+v(z)$。
3. 对任意 $x,x'\in\mathcal X$ 和 $z,z'\in\mathcal Z$，都有
   $$
   f(x,z)-f(x',z)-f(x,z')+f(x',z')=0.
   $$

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5（最好的相加近似）。** 设 $X,Z$ 是独立的有限值输入，正概率支持集分别为 $\mathcal X,\mathcal Z$，且 $Y=f(X,Z)$，其中 $f:\mathcal X\times\mathcal Z\to\mathbb R$。用 $c+u(X)+v(Z)$ 近似 $Y$，其中 $c$ 是实常数，$u,v$ 分别是定义在 $\mathcal X,\mathcal Z$ 上的实值函数，并要求 $\mathbb E[u(X)]=\mathbb E[v(Z)]=0$。证明平方误差期望
$$
\mathbb E\bigl[(Y-c-u(X)-v(Z))^2\bigr]
$$
在 $(c,u,v)=(\mu,A,B)$ 处取得唯一最小值，而最小值等于 $V_{XZ}$。

</div>

<div data-mb-exercise="ch01-ex06">

**练习 1.6（相关可以把主导阶数移走）。** 设 $F(u,v)=u-v+buv$，其中 $b\ne0$，标称点为零。先取 $V_1=V_2=U$，$U$ 在 $[-1,1]$ 上均匀。再将 $V_1,V_2$ 改为独立且保持同样的边缘。分别计算 $F(\varepsilon V_1,\varepsilon V_2)$ 的期望和方差，说明为何在第一种设定下梯度非零，方差却从四次项才开始。

</div>
