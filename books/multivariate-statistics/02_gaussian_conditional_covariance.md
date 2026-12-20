# 第二章　分块高斯的条件协方差

一台仪器同时记录两路信号，另有一路参考读数先传回来。拿到参考值以后，可以修正对另外两路信号的预测。但报告两个预测值还不够：误差各有多大？两路信号还容易一起偏高，还是一高一低？即使参考读数恰好等于平时的均值，预测值不必改动，预测误差也可能比原来小。第一章 1.2 用协方差记录有有限二阶矩的分量怎样共同变化。这里要问的是，知道其中一块读数后，另一块的协方差要怎样改写。一个自然的尝试是先减去随参考读数线性变化的部分，再检查剩下的误差是否还依赖于这项观测。

## 2.1 从未见读数中减去什么

把待预测的读数组成随机列向量 $X\in\mathbb R^p$，把作为观测的读数组成随机列向量 $Y\in\mathbb R^q$。这里 $p,q$ 是正整数，两个向量定义在同一概率空间上，均有有限二阶矩。记它们的均值为 $\mu_X,\mu_Y$，把拼接向量的协方差写成
$$
\Sigma=\operatorname{Cov}\begin{pmatrix}X\\Y\end{pmatrix}
=\begin{pmatrix}A&B\\B^\top&C\end{pmatrix},
$$
其中 $A=\operatorname{Cov}(X)$，$C=\operatorname{Cov}(Y)$，而 $p\times q$ 矩阵
$$
B=\operatorname{Cov}(X,Y)
=\mathbb E\big[(X-\mu_X)(Y-\mu_Y)^\top\big]
$$
记录两个块之间的交叉协方差。它的第 $(i,j)$ 项对应 $X_i$ 与 $Y_j$。

先试用 $\mu_X+L(Y-\mu_Y)$ 预测 $X$，其中 $L$ 是待选的 $p\times q$ 实矩阵。如果剩下的误差仍与某个观测分量有非零协方差，这个线性预测就还没有消去与观测的全部线性关联。我们先找一个能使这些交叉协方差全为零的 $L$。

**定义 2.1（Schur 补）。** 设 $A,C$ 分别为 $p\times p$、$q\times q$ 的实对称矩阵，$B\in\mathbb R^{p\times q}$。若 $C$ 可逆，则称 $A-BC^{-1}B^\top$ 为分块矩阵 $\begin{pmatrix}A&B\\B^\top&C\end{pmatrix}$ 关于块 $C$ 的 Schur 补。

**命题 2.2（与观测不相关的残差）。** 设 $X\in\mathbb R^p$ 和 $Y\in\mathbb R^q$ 是有有限二阶矩的随机列向量，协方差分块如上，且 $C$ 可逆。对任意 $L\in\mathbb R^{p\times q}$，记 $R_L=X-\mu_X-L(Y-\mu_Y)$。使 $\operatorname{Cov}(R_L,Y)=0$ 的矩阵恰有一个，即 $L=BC^{-1}$。取此 $L$ 时，$R_L$ 的均值为零，协方差为半正定矩阵
$$
S=A-BC^{-1}B^\top.
$$

**证明。** $R_L$ 由中心化后的向量组成，所以 $\mathbb E[R_L]=0$。各分量都有有限二阶矩，直接用总体协方差的定义逐项计算：
$$
\operatorname{Cov}(R_L,Y)
=\mathbb E\big[R_L(Y-\mu_Y)^\top\big]=B-LC.
$$
由于 $C$ 可逆，$LC=B$ 的唯一解是 $L=BC^{-1}$。对这个解，把 $X-\mu_X=R_L+L(Y-\mu_Y)$ 代入 $A$ 的定义。展开外积取期望，两项交叉项都为零，故
$$
A=\operatorname{Cov}(R_L)+LCL^\top.
$$
$C$ 对称，所以其逆也对称，代入 $L=BC^{-1}$ 得 $LCL^\top=BC^{-1}B^\top$。于是残差的协方差是定义 2.1 中的 Schur 补。对每个 $a\in\mathbb R^p$，$a^\top Sa=\operatorname{Var}(a^\top R_L)\ge 0$，故 $S$ 半正定。

这一步只算出了零协方差。它没有说明看了 $Y$ 之后，残差会不会按原来的分布波动。练习 2.2 中，残差与 $Y$ 不相关，却能由 $Y$ 完全确定。下面需要的是对联合分布的假设。

## 2.2 零交叉协方差何时给出独立

**定义 2.3（有限维高斯向量）。** 设 $d$ 为正整数。若对每个 $a\in\mathbb R^d$，实随机变量 $a^\top Z$ 都服从一维正态分布，就称随机列向量 $Z\in\mathbb R^d$ 为高斯向量。这里允许方差为零：$\mathcal N_1(m,0)$ 指集中在 $m$ 的点质量。若高斯向量的协方差奇异，就称它为退化高斯向量。称 $X,Y$ 联合高斯，是指拼接向量 $\begin{pmatrix}X\\Y\end{pmatrix}$ 为高斯向量。

取坐标方向可知，高斯向量的每个分量都有有限二阶矩。高斯性也在确定的仿射变换下保留：任取尺寸相容的矩阵 $T$ 和向量 $b$，$a^\top(TZ+b)=(T^\top a)^\top Z+a^\top b$ 仍是一维正态变量，可能是常数。

这里使用两条概率论事实。第一，$W\sim\mathcal N_1(m,v)$ 的特征函数是 $\mathbb E[e^{\mathrm i sW}]=\exp(\mathrm i sm-vs^2/2)$，$s\in\mathbb R$；$v=0$ 时也可直接代入常数 $W=m$。第二，有限维实空间中的 Borel 概率分布由其特征函数唯一确定。这条唯一性定理不要求分布有密度。

**引理 2.4（联合特征函数与独立性）。** 设 $Z\in\mathbb R^d$ 是高斯向量，均值为 $m$，协方差为 $\Gamma$。则对每个 $t\in\mathbb R^d$，
$$
\phi_Z(t)=\mathbb E[e^{\mathrm i t^\top Z}]
=\exp\!\left(\mathrm i t^\top m-\tfrac12 t^\top\Gamma t\right).
$$
若把 $Z$ 分成两个非空块 $Z_1,Z_2$，且 $\operatorname{Cov}(Z_1,Z_2)=0$，则这两个块独立。这里不要求 $\Gamma$ 可逆。

**证明。** 按定义 2.3，$t^\top Z$ 是均值为 $t^\top m$、方差为 $t^\top\Gamma t$ 的一维正态变量。把它的特征函数在 $1$ 处求值，就得到上式。对两个块分别取特征函数变量 $s,u$。交叉协方差为零时，指数中的二次项没有混合项，线性项也按块相加，所以
$$
\phi_Z\!\begin{pmatrix}s\\u\end{pmatrix}
=\phi_{Z_1}(s)\phi_{Z_2}(u).
$$
右侧正是两个边际分布的乘积分布的特征函数，因为对乘积分布积分时，两个指数因子可以分别积分。由特征函数的唯一性，联合分布等于这个乘积分布。这就是两块的独立性。

因此，高斯分布由均值 $m$ 和协方差 $\Gamma$ 确定，记作 $\mathcal N_d(m,\Gamma)$。例题中还会用到一种构造：相互独立的标准正态变量 $G_1,\ldots,G_d$ 拼接成高斯向量。事实上，任取系数 $a_1,\ldots,a_d$，独立性给出
$$
\mathbb E\!\left[e^{\mathrm i s\sum_j a_jG_j}\right]
=\prod_j e^{-s^2a_j^2/2}
=e^{-s^2\sum_j a_j^2/2}.
$$
由一维特征函数的唯一性，这个线性组合服从 $\mathcal N_1(0,\sum_j a_j^2)$，因而满足定义 2.3。

## 2.3 给定观测后的均值与协方差

如果残差独立于 $Y$，看到 $Y$ 就只确定了预测项，并不改变剩余误差的分布。为了把这句话写成等式，先说明怎样检验一个量是不是给定观测后的均值。

**定义 2.5（给定观测的均值、协方差与分布）。** 设 $X\in\mathbb R^p$ 有有限二阶矩，与 $Y\in\mathbb R^q$ 定义在同一概率空间上。$\sigma(Y)$ 是由 $Y$ 确定的事件所成的 $\sigma$ 代数，即所有形如 $\{Y\in H\}$ 的事件，其中 $H$ 是 Borel 集。条件均值 $M=\mathbb E[X\mid Y]$ 是 $\sigma(Y)$ 可测的可积向量，满足对每个这样的 $H$，
$$
\mathbb E[M\,\mathbf 1_{\{Y\in H\}}]
=\mathbb E[X\,\mathbf 1_{\{Y\in H\}}].
$$
也就是说，无论用观测选出哪一组情形，等式两边在这一组中的平均贡献都相同。这里使用条件期望的存在性和几乎处处唯一性。由条件 Jensen 不等式，每个分量满足 $\mathbb E[M_i^2]\le \mathbb E[X_i^2]$，因此可以定义条件协方差
$$
\operatorname{Cov}(X\mid Y)
=\mathbb E[(X-M)(X-M)^\top\mid Y],
$$
右边逐项取条件期望。$X$ 为标量时，记作 $\operatorname{Var}(X\mid Y)$。

若 $K(y,\cdot)$ 对每个 $y\in\mathbb R^q$ 都是 $\mathbb R^p$ 上的概率分布，且对每个 Borel 集 $D\subseteq\mathbb R^p$，$K(\cdot,D)$ 可测，并对每个 Borel 集 $H\subseteq\mathbb R^q$ 满足
$$
\mathbb P(X\in D,Y\in H)=\int_H K(y,D)\,P_Y(dy),
$$
就称 $K$ 为给定 $Y$ 时 $X$ 的一版条件分布。这里 $P_Y$ 是 $Y$ 的分布。

**定理 2.6（分块高斯的条件均值与协方差）。** 设 $X\in\mathbb R^p$ 和 $Y\in\mathbb R^q$ 联合高斯，$p,q\ge 1$，均值分别为 $\mu_X,\mu_Y$，协方差分块为 $\begin{pmatrix}A&B\\ B^\top&C\end{pmatrix}$。假设 $C$ 可逆。令
$$
L=BC^{-1},\qquad S=A-BC^{-1}B^\top,\qquad
f(y)=\mu_X+L(y-\mu_Y).
$$
则几乎处处有
$$
\mathbb E[X\mid Y]=f(Y),\qquad \operatorname{Cov}(X\mid Y)=S.
$$
对每个 $y\in\mathbb R^q$ 取 $K(y,\cdot)=\mathcal N_p(f(y),S)$，所得概率族是一版条件分布。整个联合协方差和 $S$ 均可以是奇异的。

**证明。** 令 $R=X-f(Y)$。由定义 2.3，$X,Y$ 的各分量有有限二阶矩；又因 $C$ 可逆，命题 2.2 适用。它给出 $\mathbb E[R]=0$、$\operatorname{Cov}(R)=S$ 和 $\operatorname{Cov}(R,Y)=0$。$(R,Y)$ 是联合高斯向量的仿射变换，仍联合高斯。引理 2.4 在这里把联合特征函数分解成
$$
\phi_{R,Y}(s,t)=
\exp\!\left(-\tfrac12 s^\top Ss\right)
\exp\!\left(\mathrm i t^\top\mu_Y-\tfrac12 t^\top Ct\right),
\qquad s\in\mathbb R^p,\quad t\in\mathbb R^q.
$$
两因子分别是 $R$ 和 $Y$ 的特征函数，故 $R$ 独立于 $Y$。

于是对每个 Borel 集 $H\subseteq\mathbb R^q$，独立性给出
$$
\mathbb E[R\,\mathbf 1_{\{Y\in H\}}]=0,\qquad
\mathbb E[RR^\top\,\mathbf 1_{\{Y\in H\}}]=S\,\mathbb P(Y\in H).
$$
在第一式中用 $R=X-f(Y)$，就得到定义 2.5 对条件均值的检验等式。$f(Y)$ 可积且由 $Y$ 决定，所以它就是条件均值的一版。再用第二式逐项检验 $RR^\top$ 的条件期望，得到 $\operatorname{Cov}(X\mid Y)=S$。

最后，记 $P_R$ 为 $R$ 的分布。对每个 Borel 集 $D\subseteq\mathbb R^p$，令
$$
K(y,D)=\int \mathbf 1_D\big(f(y)+r\big)\,P_R(dr).
$$
被积函数关于 $(y,r)$ 是 Borel 可测的，因此 $K(\cdot,D)$ 可测。由于 $R,Y$ 独立，对它们的乘积分布作迭代积分，便把 $\mathbb E[\mathbf 1_D(f(Y)+R)\mathbf 1_H(Y)]$ 写成 $\int_H K(y,D)\,P_Y(dy)$。这是定义 2.5 所需的等式。对每个 $y$，这个分布就是把中心高斯向量 $R$ 平移 $f(y)$，故为 $\mathcal N_p(f(y),S)$。

当 $\mathbb P(Y=y)=0$ 时，不能用事件概率相除来解释给定 $Y=y$。定理给出的是一套可在每个 $y$ 处使用的公式；在 $P_Y$ 的零测集上改用别的可测取值，不影响定义 2.5 的积分等式。按定理给出的版本，观测值可以改变条件均值，却不改变条件协方差。命题 2.2 还说明 $A-S=LCL^\top$ 是一个协方差矩阵，所以任一固定方向上的条件方差都不超过原方差。这并不意味着各分量会变得更接近不相关。

**例题 2.7（固定一项总读数）。** 设 $G_1,G_2,G_3$ 相互独立且均为标准正态，令
$$
X=\begin{pmatrix}2+G_1\\5+G_2+G_3\end{pmatrix},
\qquad Y=10+G_1+G_2.
$$
求给定 $Y=y$ 的条件均值与协方差，并比较给定前后 $X$ 的两个分量之间的协方差。

**解。** $(X,Y)$ 是独立标准正态向量的仿射变换，所以联合高斯。均值为 $\mu_X=(2,5)^\top$ 和 $\mu_Y=10$。用各 $G_j$ 的单位方差及彼此的零协方差计算，得
$$
A=\begin{pmatrix}1&0\\0&2\end{pmatrix},\qquad
B=\begin{pmatrix}1\\1\end{pmatrix},\qquad C=2.
$$
例如，$B$ 的第二项是 $\mathbb E[(G_2+G_3)(G_1+G_2)]=1$。条件块 $C$ 可逆，故由定理 2.6，在它给出的版本中，条件均值和协方差分别为
$$
\begin{pmatrix}2\\5\end{pmatrix}
+\frac{y-10}{2}\begin{pmatrix}1\\1\end{pmatrix},
\qquad
\begin{pmatrix}1&0\\0&2\end{pmatrix}
-\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}
=\begin{pmatrix}1/2&-1/2\\-1/2&3/2\end{pmatrix}.
$$
例如 $y=12$ 时，条件均值是 $(3,6)^\top$。两个分量原先的协方差是零，给定总读数后却成了 $-1/2$。原因是 $G_1+G_2$ 一旦固定，$G_1$ 越高，$G_2$ 就越低；$G_3$ 仍提供独立于总读数的波动。

## 2.4 整体退化与条件块退化

定理 2.6 要检查的是 $C$，而不是整张协方差矩阵。对任意 $b\in\mathbb R^q$，
$$
b^\top Cb=\operatorname{Var}(b^\top Y).
$$
若右边为零，则 $b^\top(Y-\mu_Y)=0$ 几乎处处，把它乘以 $Y-\mu_Y$ 后取期望便得 $Cb=0$。反过来，$Cb=0$ 当然给出零方差。因此 $C$ 可逆恰好意味着：没有非零的系数向量 $b$ 使 $b^\top Y$ 几乎处处为常数。这个判别只涉及被观测的一块。

**例题 2.8（二维联合分布退化，条件块仍可逆）。** 设 $G\sim\mathcal N_1(0,1)$，令 $X=1+2G$、$Y=3-G$。判断 $(X,Y)$ 是否为退化高斯向量，并求一版给定 $Y=y$ 的条件分布。

**解。** 任取实数 $a,b$，$aX+bY=a+3b+(2a-b)G$ 是一维正态变量，允许为常数，所以 $(X,Y)$ 联合高斯。它的均值是 $(1,3)^\top$，协方差为
$$
\Sigma=\begin{pmatrix}4&-2\\-2&1\end{pmatrix}.
$$
其行列式为零；事实上，所有读数对都满足 $X+2Y=7$。但条件块是 $C=1$，仍可逆。定理 2.6 给出条件均值 $1-2(y-3)=7-2y$，条件方差 $4-(-2)^2=0$。所以一版条件分布是在 $7-2y$ 的点质量。这里方差为零，正好对应观测一旦给定，另一项读数就完全确定。

**反例 2.9（每个观测分量都有方差，不保证条件块可逆）。** 取相互独立的标准正态变量 $G,H$，令 $X=G+H$、$Y=(G,2G)^\top$。两块联合高斯，因为它们由 $(G,H)$ 线性变换得到。两个观测分量的方差分别为 $1$ 和 $4$，但
$$
C=\begin{pmatrix}1&2\\2&4\end{pmatrix}
$$
的第二行是第一行的两倍，因而没有逆矩阵。定理 2.6 的公式不能直接用于这组二维读数。不过，$Y$ 的第一项就是 $G$，第二项由第一项确定，因此 $\sigma(Y)=\sigma(G)$。对联合高斯的标量对 $(X,G)$ 使用定理 2.6，此时条件块为 $1$、交叉协方差为 $1$，得到
$$
\mathbb E[X\mid Y]=G,\qquad \operatorname{Var}(X\mid Y)=2-1=1
$$
几乎处处成立。失效的是对原来的 $C$ 求逆这一步，不是条件均值或条件协方差本身。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（第二项读数给出以后）。** 设标量 $X$ 与 $Y=(Y_1,Y_2)^\top$ 联合高斯，且
$$
\mu_X=1,\quad \mu_Y=\begin{pmatrix}2\\-1\end{pmatrix},\quad
A=5,\quad B=\begin{pmatrix}1&3\end{pmatrix},\quad
C=\begin{pmatrix}2&1\\1&3\end{pmatrix}.
$$
用定理 2.6 给出的版本，分别求只知道 $Y_1=3$ 时，以及同时知道 $Y=(3,0)^\top$ 时，$X$ 的条件均值和条件方差。解释为什么同时使用两项读数时，预测式可以不含 $Y_1$，尽管 $\operatorname{Cov}(X,Y_1)=1$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（最优线性预测不一定是条件均值）。** 设 $X$ 为标量，$Y\in\mathbb R^q$，两者有有限二阶矩，且 $C=\operatorname{Cov}(Y)$ 可逆。不假定联合高斯。沿用命题 2.2 的其余记号，证明对每个行向量 $K\in\mathbb R^{1\times q}$，
$$
\mathbb E\big[(X-\mu_X-K(Y-\mu_Y))^2\big]
=S+(K-L)C(K-L)^\top.
$$
指出使左边最小的唯一 $K$。再令 $Y$ 在 $-1,0,1$ 上等概率取值，$X=Y^2$，分别求该最优预测和真正的条件均值、条件方差。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（两个高斯分量未必联合高斯）。** 设 $G$ 为标准正态变量，$J$ 独立于 $G$，以相同概率取 $1$ 和 $-1$。令 $Y=G$，$X=JG$。证明 $X,Y$ 各自是标准正态变量且协方差为零，但不是联合高斯。求 $\mathbb E[X\mid Y]$ 和 $\operatorname{Var}(X\mid Y)$，并指出哪一个结果与误用定理 2.6 得到的值不同。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（哪个方向可以准确恢复）。** 在定理 2.6 的条件下，任取固定的非零向量 $a\in\mathbb R^p$。证明 $a^\top Sa=0$ 当且仅当存在 $d\in\mathbb R$ 和 $b\in\mathbb R^q$，使 $a^\top X=d+b^\top Y$ 几乎处处成立，并确定此时的 $d,b$。据此证明：在 $C$ 可逆时，联合协方差 $\Sigma$ 奇异当且仅当 $S$ 奇异。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（把两项观测分两步使用）。** 设 $G,U,V$ 相互独立且均为标准正态。令 $X=G$、$Y_1=G+U$、$Y_2=G+V$。

1. 把 $(Y_1,Y_2)^\top$ 作为一个条件块，求 $X$ 的条件均值与条件方差。
2. 先只使用 $Y_1$，把 $X$ 和 $Y_2$ 各自减去给定 $Y_1$ 的条件均值，所得残差分别记为 $R,W$。求 $(R,W)^\top$ 的协方差，并说明它为什么独立于 $Y_1$。再用 $W$ 预测 $R$，从所得残差出发验证两步计算与第 1 问一致。

</div>
