# 第五十一章　条件期望、子 σ-代数与条件分布

设随机变量 $X$ 表示抽到的零件的宽度，$Y$ 表示对应的最大允许宽度，且观测对 $(X,Y)$ 满足 $0<X<Y<1$。现欲仅依据最大允许宽度预测零件宽度。在[第四章](04_joint_distributions_and_conditioning.md)的有限离散模型中，可通过给定事件的组内平均定义条件期望。但若最大允许宽度服从连续分布，则对任意固定的 $y$，事件 $\{Y=y\}$ 的概率均为零，不能直接以单点事件的概率为分母定义条件平均。

虽然零概率单点不能直接用于条件概率的比值定义，但仍可对观测值属于区间（如 $[1/2,3/4]$）的事件计算积分。条件期望应是观测变量的可测函数，且在每个由观测确定的事件上，其积分与原随机变量的积分相等。这一定义不要求联合分布具有密度。

## 51.1 子 σ-代数上的条件期望

设 $(\Omega,\mathcal F,\mathbb P)$ 为概率空间。期望是对 $\mathbb P$ 的 Lebesgue 积分。记号 $L^p(\mathcal G)$（$p=1,2$）表示相对于子 $\sigma$-代数 $\mathcal G\subseteq\mathcal F$ 可测、满足 $\mathbb E|X|^p<\infty$ 的实函数，按几乎处处相等识别。记 $\mathbb E[X;A]=\mathbb E[X\mathbf1_A]$。

子 $\sigma$-代数 $\mathcal G$ 描述已观测信息所确定的可测事件。给定实值观测变量 $Y$，其生成的子 σ-代数为 $\sigma(Y)=\{Y^{-1}(B):B\in\mathcal B(\mathbb R)\}$，其中 $\mathcal B(\mathbb R)$ 表示 Borel $\sigma$-代数。若观测只确定一个有限可测分割中的所属分组，则 $\mathcal G$ 由各组的所有并集组成。

**定义 51.1（给定子 $\sigma$-代数的条件期望）。** 给定 $X\in L^1(\mathcal F)$，若 $M\in L^1(\mathcal G)$ 满足
$$
\mathbb E[M;A]=\mathbb E[X;A]\qquad(A\in\mathcal G),
\tag{51.1}
$$
则称 $M$ 为 $\mathbb E[X\mid\mathcal G]$。满足式（51.1）的具体可测代表元称为该条件期望的一个版本。对事件 $D\in\mathcal F$，记 $\mathbb P(D\mid\mathcal G)$ 为 $\mathbb E[\mathbf1_D\mid\mathcal G]$。

在有限分组的情形，对概率为正的组 $A$，由式（51.1）得到组内条件均值 $\mathbb E[X;A]/\mathbb P(A)$。若组的概率为零，则其上的积分均为零，式（51.1）不限制该组上的条件期望取值。一般条件期望也具有零测集上的版本自由。

**定理 51.2（存在、唯一与加权检验）。** 定义 51.1 中的 $M$ 存在且几乎处处唯一。式（51.1）等价于对每个有界 $\mathcal G$-可测实函数 $H$ 有 $\mathbb E[HM]=\mathbb E[HX]$。

**证明。** 在 $(\Omega,\mathcal G)$ 上记 $\mu=\mathbb P|_{\mathcal G}$，定义有限非负测度 $\nu_\pm(A)=\mathbb E[X^\pm;A]$，其中 $X^\pm$ 分别为正部和负部。由非负积分在可数不交并上的可加性知上述函数均为测度。若 $\mu(A)=0$，则两个积分均为零，故 $\nu_\pm\ll\mu$。应用[《测度与积分》第十章推论 10.7](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/10_radon_nikodym_and_lebesgue_decomposition.md#L101)的 Radon–Nikodym 定理，其有限测度版本给出 $m_\pm=\mathrm d\nu_\pm/\mathrm d\mu$。两导数的积分均有限，故可在 $\mathcal G$ 中的零测集上选择其有限值代表元。因此 $M=m_+-m_-$ 属于 $L^1(\mathcal G)$，且满足式（51.1）。

若 $M'$ 亦满足该式，取 $A_k=\{M-M'\ge1/k\}\in\mathcal G$，则 $0=\mathbb E[M-M';A_k]\ge\mathbb P(A_k)/k$。对全部正整数 $k$ 取并集，再互换 $M,M'$，即得二者几乎处处相等。由式（51.1）对有限线性组合应用线性性，先得到对 $\mathcal G$-可测简单函数的加权等式，再以此类简单函数一致逼近有界函数 $H$。由于 $X,M$ 均可积，可对等式两端取极限。反之，取 $H=\mathbf1_A$ 即得式（51.1）。

同一定义也给出观测值空间中的写法。记 $\mathbb P_Y$ 为 $Y$ 在实轴上的分布，在 Borel 集 $B$ 上令 $\widetilde\nu_\pm(B)=\mathbb E[X^\pm;Y\in B]$。这两个有限测度都对 $\mathbb P_Y$ 绝对连续。两份密度之差给出实值 Borel 函数
$$
m(y)=\frac{\mathrm d\widetilde\nu_+}{\mathrm d\mathbb P_Y}(y)
     -\frac{\mathrm d\widetilde\nu_-}{\mathrm d\mathbb P_Y}(y).
$$
在各事件 $\{Y\in B\}$ 上检验式（51.1），得到 $m(Y)=\mathbb E[X\mid\sigma(Y)]$ 几乎处处成立。记号 $\mathbb E[X\mid Y=y]$ 表示所选函数 $m$ 在该点的取值。任意两个版本 $\mathbb P_Y$-几乎处处相等，因为 $m_1(Y)=m_2(Y)$ 几乎处处成立。仅当 $\mathbb P_Y(\{y\})>0$ 时，式（51.1）才唯一确定单点上的函数值为 $\mathbb E[X;Y=y]/\mathbb P(Y=y)$。

## 51.2 条件期望的性质与塔式法则

**命题 51.3（线性、保序、提出已知因子和塔式法则）。** 令 $T_{\mathcal G}X=\mathbb E[X\mid\mathcal G]$。在 $L^1(\mathcal F)$ 上，$T_{\mathcal G}$ 线性、保序，且对 $X\in L^1(\mathcal G)$ 有 $T_{\mathcal G}X=X$。若 $H$ 有界且 $\mathcal G$-可测，则 $T_{\mathcal G}(HX)=H T_{\mathcal G}X$。若 $\mathcal G\subseteq\mathcal H\subseteq\mathcal F$ 均为 $\sigma$-代数，则
$$
T_{\mathcal G}T_{\mathcal H}X=T_{\mathcal G}X .
\tag{51.2}
$$
所有等式和不等式都按几乎处处解释。若 $X$ 与 $\mathcal G$ 独立，即对所有 Borel 集 $B$ 与 $A\in\mathcal G$ 有 $\mathbb P(\{X\in B\}\cap A)=\mathbb P(X\in B)\mathbb P(A)$，则 $T_{\mathcal G}X=\mathbb EX$。

**证明。** 对线性性及恒等性，把相应候选函数代入式（51.1），应用唯一性即可。若 $X\ge0$，取 $A_k=\{T_{\mathcal G}X\le-1/k\}\in\mathcal G$。在该事件上有 $\mathbb E[T_{\mathcal G}X;A_k]\le-\mathbb P(A_k)/k$，而 $\mathbb E[X;A_k]\ge0$。取可数并集即得 $T_{\mathcal G}X\ge0$ 几乎处处成立，进而由线性性得保序性。对有界可测因子，应用定理 51.2 的加权等式，以有界 $\mathcal G$-可测函数 $H\mathbf1_A$ 作检验即可。对塔式法则，由 $A\in\mathcal G$ 亦属于 $\mathcal H$，故 $\mathbb E[T_{\mathcal H}X;A]=\mathbb E[X;A]$，这正是 $T_{\mathcal G}T_{\mathcal H}X$ 所需满足的积分条件。

在独立情形下，给定 $A\in\mathcal G$，先对 $X$ 的简单函数利用独立性，得到 $\mathbb E[h(X);A]=\mathbb E[h(X)]\mathbb P(A)$。对正部和负部分别由非负简单函数单调逼近，得到 $\mathbb E[X;A]=\mathbb E[X]\mathbb P(A)$。因而常值随机变量 $\mathbb EX$ 满足式（51.1），由唯一性即得所述结论。

当 $\mathcal G$ 为平凡 σ-代数，只含 $\varnothing,\Omega$ 时，式（51.1）给出普通期望。取 $A=\Omega$，亦得 $\mathbb E[T_{\mathcal G}X]=\mathbb EX$。对不等式 $-|X|\le X\le |X|$ 应用 $T_{\mathcal G}$ 的保序性及期望保持性质，可得 $\mathbb E|T_{\mathcal G}X|\le\mathbb E|X|$。即条件期望保持总体均值，且是 L¹ 范数下的压缩算子。

## 51.3 条件期望与最小均方误差

**命题 51.4（平方损失和条件方差）。** 若 $X\in L^2(\mathcal F)$，则 $M=T_{\mathcal G}X$ 属于 $L^2(\mathcal G)$。对任意 $V\in L^2(\mathcal G)$，
$$
\mathbb E[(X-V)^2]=\mathbb E[(X-M)^2]+\mathbb E[(M-V)^2].
\tag{51.3}
$$
所以 $M$ 是在均方意义下唯一最优的 $\mathcal G$-可测预测。定义 $\operatorname{Var}(X\mid\mathcal G)=T_{\mathcal G}((X-M)^2)$，则
$$
\operatorname{Var}(X\mid\mathcal G)=T_{\mathcal G}(X^2)-M^2,\qquad
\operatorname{Var}(X)=\mathbb E[\operatorname{Var}(X\mid\mathcal G)]
                         +\operatorname{Var}(M).
\tag{51.4}
$$

**证明。** 在定理 51.2 的加权等式中取 $H=M\mathbf1_{\{|M|\le k\}}$。令 $a_k=\mathbb E[M^2;|M|\le k]$，由 Cauchy–Schwarz 不等式得
$$
a_k=\mathbb E[X M;|M|\le k]\le(\mathbb E X^2)^{1/2}a_k^{1/2}.
$$
因此 $a_k\le\mathbb E X^2$（包括 $a_k=0$），由单调收敛定理得 $M\in L^2(\mathcal G)$。对任意 $H\in L^2(\mathcal G)$，以截断函数 $H\mathbf1_{\{|H|\le k\}}$ 逼近；由平方可积性，两边的乘积均在 $L^1$ 中收敛。故对所有这类 $H$ 有 $\mathbb E[H(X-M)]=0$。取 $H=M-V$，展开平方即得（51.3）。若另有最优预测，由式（51.3）必知其与 $M$ 几乎处处相等。

为证明第一条条件方差公式，对任意 $A\in\mathcal G$ 取 $H=M\mathbf1_A$，得到 $\mathbb E[MX;A]=\mathbb E[M^2;A]$。对 $A$ 上的 $(X-M)^2$ 展开并应用式（51.1），得 $T_{\mathcal G}(X^2)-M^2$ 满足条件方差的积分刻画。最后在（51.3）中取 $V=\mathbb EX$，并利用 $\mathbb EM=\mathbb EX$ 及 $\mathbb E[T_{\mathcal G}((X-M)^2)]=\mathbb E[(X-M)^2]$，即得总体方差分解公式。

## 51.4 联合密度与条件分布

**命题 51.5（联合密度给出的条件分布）。** 设实值随机变量 $(X,Y)$ 的联合分布对平面 Lebesgue 测度有非负 Borel 密度 $f(x,y)$。令
$$
g(y)=\int_{\mathbb R} f(x,y)\,\mathrm dx,\qquad
K(y,A)=
\begin{cases}
\displaystyle\frac{\int_A f(x,y)\,\mathrm dx}{g(y)},&0<g(y)<\infty,\\
\mathbf1_A(0),&\text{其余情形},
\end{cases}
\tag{51.5}
$$
其中 $A\subseteq\mathbb R$ 为任意 Borel 集。每个 $y$ 上 $A\mapsto K(y,A)$ 是概率测度，每个 $A$ 上 $y\mapsto K(y,A)$ 为 Borel 函数。$K(Y,A)$ 是 $\mathbb P(X\in A\mid\sigma(Y))$ 的一个版本。若 $h$ 为实值 Borel 函数且 $\mathbb E|h(X)|<\infty$，则
$$
\mathbb E[h(X)\mid\sigma(Y)]=\int_{\mathbb R}h(x)\,K(Y,\mathrm dx)
\quad\text{几乎处处}.
\tag{51.6}
$$
在绝对积分为无穷的观测值处，约定将右端取为零。

**证明。** 应用[《测度与积分》定理 7.7（Tonelli）](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/07_product_measures_and_tonelli.md#L82)，知 $g$ 及各截面积分 $\int_A f(x,y)\,\mathrm dx$ 均可测，且 $\mathbb P_Y(B)=\int_B g(y)\,\mathrm dy$。由 $\int g(y)\,\mathrm dy=1$，知 $\{g=\infty\}$ 为 Lebesgue 零测集，且 $\mathbb P_Y(\{g=0\}\cup\{g=\infty\})=0$。当 $0<g<\infty$ 时，归一化截面密度的总质量为一；其他观测值处取点质量 $\delta_0$，即得式（51.5）所述概率测度及可测性性质。对任意 Borel 集 $B$，
$$
\mathbb E[K(Y,A);Y\in B]
=\int_B\int_A f(x,y)\,\mathrm dx\,\mathrm dy
=\mathbb P(X\in A,\ Y\in B).
$$
这正是条件概率的积分刻画。该等式先由示性函数推广至非负简单函数，再由单调收敛定理推广至任意非负 $h$。应用于 $|h|$，得到右端绝对积分的期望为 $\mathbb E|h(X)|$，故绝对积分为无穷的观测值集合是 $\mathbb P_Y$ 零测集。将结论分别用于正、负部 $h^\pm$ 并相减，即得式（51.6）。

**例题 51.6（三角形内的两项读数）。** 设章首的随机观测对在三角形 $0<x<y<1$ 上服从均匀分布，即 $f(x,y)=2\mathbf1_{\{0<x<y<1\}}$。求给定上限时的最小均方误差预测及其均方误差。

**解。** 边缘密度为 $g(y)=2y\mathbf1_{\{0<y<1\}}$。式（51.5）使给定 $Y=y$ 的条件分布在 $(0,y)$ 上均匀，故 $M=Y/2$，条件方差是 $Y^2/12$。均方误差从后者再平均得到
$$
\mathbb E[(X-M)^2]=\int_0^1\frac{y^2}{12}\,2y\,\mathrm dy=\frac1{24}.
$$
若只允许采用常数预测，最优常数为 $\mathbb EX=\mathbb E(Y/2)=1/3$。由于 $\mathbb E Y^2=1/2$、$\mathbb EY=2/3$，由式（51.4）得该常数预测的均方误差为 $1/24+(1/2-4/9)/4=1/18$。相比常数预测，利用完整上限信息减少的均方误差恰为条件均值的方差 $1/72$。

![联合密度三角形内的横截线与条件密度的归一化，给定四分之三时条件均值为八分之三](figures/51_triangular_conditional_density.svg)

图中取 $y_0=3/4$。左图截线长为 $3/4$，故边缘密度为 $2\cdot(3/4)=3/2$；按式（51.5）归一化，右图条件密度在 $(0,3/4)$ 上为 $4/3$，面积为一，条件均值为 $3/8$。这条截线用于计算密度所定义的条件分布版本，并不是将零概率事件 $\{Y=3/4\}$ 直接用作条件概率分母。

若两项观测完全相同，即 $X=Y$，且 $Y$ 在 $(0,1)$ 上服从均匀分布，则联合分布集中在对角线上，而该对角线的平面 Lebesgue 测度为零，故不满足式（51.5）的联合密度假设。由式（51.1）仍直接得到 $M=Y$，而 $m(y)=y$ 在某个内部点任意修改其取值后仍是一个条件期望版本。该例说明连续观测下条件分布或条件期望应理解为相应的可测版本，参见习题 51.5。

随观测信息增加而形成的递增 $\sigma$-代数列称为滤过。对给定的可积终端随机变量，关于各时刻 σ-代数的条件期望由塔式法则（51.2）形成相容的随机过程。[《鞅论》第一章](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/martingale-theory/01_introduction_to_martingale_theory.md)通过有限信息分割介绍此类过程的越界概率控制。

## 习题

[查看本章题解](SOLUTIONS.md#第五十一章)

<div data-mb-exercise="ch51-ex01">

**练习 51.1（零概率组）。** 样本点 $a,b,c,d$ 的概率分别为 $1/8,3/8,1/2,0$，$X$ 在相应点上的取值依次为 $0,4,2,100$。若仅观测样本点所属的三个分组 $\{a,b\},\{c\},\{d\}$，求条件期望的所有版本，并求最小均方误差。

</div>

<div data-mb-exercise="ch51-ex02">

**练习 51.2（三角形内的条件尾概率）。** 在例题 51.6 中，求 $\mathbb P(X\ge1/3\mid Y=y)$ 在 $0<y<1$ 上的版本，再对 $Y$ 的分布积分以求无条件尾概率。

</div>

<div data-mb-exercise="ch51-ex03">

**练习 51.3（条件均值与条件分布的区别）。** 设 $Y$ 在 $0,1$ 上等概率取值，$U$ 独立于 $Y$，并在 $-1,1$ 上等概率取值。令 $X=(1+Y)U$。求 $\mathbb E[X\mid\sigma(Y)]$ 与 $\mathbb E[X^2\mid\sigma(Y)]$，并判断 $X$ 与 $Y$ 是否独立。

</div>

<div data-mb-exercise="ch51-ex04">

**练习 51.4（关于二元分组的条件预测）。** 在例题 51.6 中，仅观测 $Y$ 是否大于 $1/2$。求依据该分组预测 $X$ 的均方最优预测，并计算相对于观测完整 $Y$ 所增加的均方误差。

</div>

<div data-mb-exercise="ch51-ex05">

**练习 51.5（零概率点上的条件分布版本）。** 令 $Y$ 服从 $[-1,1]$ 上的均匀分布，$X=Y^2$。定义 $K(y,\cdot)=\delta_{y^2}$，在 $y=0$ 处将其改为 $\delta_1$ 并保持其他值不变，得到 $K'$。用式（51.1）验证二者对任意 Borel 集 $A$ 均给出 $\mathbb P(X\in A\mid\sigma(Y))$ 的一个版本，并说明式（51.5）在该模型中不适用的原因。

</div>
