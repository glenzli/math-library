# 第五十一章　只看到部分记录，怎样计算条件平均

一盒零件的质检记录有两项：抽中零件的宽度 $X$，以及该盒允许的最大宽度 $Y$。完整记录里，每一对 $(X,Y)$ 都满足 $0<X<Y<1$。若只给我们盒子的上限，怎样估计抽中零件的宽度？在[第四章](04_joint_distributions_and_conditioning.md)的有限概率表里，我们可以把同一组的记录放在一起求平均。现在假设上限服从连续分布，对每个事先指定的 $y$，事件 $\{Y=y\}$ 的概率都是零，靠同一个上限来分组就没有办法求均值。

虽然无法在每个单点上作概率的除法，像「上限落在 $[1/2,3/4]$ 内」这样的分组仍可以汇总宽度。一个合格的条件平均，应该用上限算得出来，并且对每个这类分组都保留原始宽度的总贡献。后一条约束也适用于没有密度的记录。

## 51.1 用可观测事件刻画平均

设 $(\Omega,\mathcal F,\mathbb P)$ 为概率空间。期望是对 $\mathbb P$ 的 Lebesgue 积分。记号 $L^p(\mathcal G)$（$p=1,2$）表示相对于子 $\sigma$-代数 $\mathcal G\subseteq\mathcal F$ 可测、满足 $\mathbb E|X|^p<\infty$ 的实函数，按几乎处处相等识别。记 $\mathbb E[X;A]=\mathbb E[X\mathbf1_A]$。

子 $\sigma$-代数 $\mathcal G$ 所含各事件都能由手头信息判定。给定实值观测 $Y$，这批事件是 $\sigma(Y)=\{Y^{-1}(B):B\in\mathcal B(\mathbb R)\}$，其中 $\mathcal B(\mathbb R)$ 是 Borel $\sigma$-代数。若只知道一个有限分组，$\mathcal G$ 就是由各整组取并得到的事件。

**定义 51.1（给定子 $\sigma$-代数的条件期望）。** 给定 $X\in L^1(\mathcal F)$，若 $M\in L^1(\mathcal G)$ 满足
$$
\mathbb E[M;A]=\mathbb E[X;A]\qquad(A\in\mathcal G),
\tag{51.1}
$$
则把 $M$ 写成 $\mathbb E[X\mid\mathcal G]$。满足式（51.1）的具体可测函数称为这个条件期望的一个版本。对事件 $D\in\mathcal F$，$\mathbb P(D\mid\mathcal G)$ 表示 $\mathbb E[\mathbf1_D\mid\mathcal G]$。

在有限分组里，式（51.1）对一个正概率组 $A$ 给出组均值 $\mathbb E[X;A]/\mathbb P(A)$。若一组的概率为零，式（51.1）在这一组只要求两个积分同为零。一般观测中的版本选择有同样的自由。

**定理 51.2（存在、唯一与加权检验）。** 定义 51.1 中的 $M$ 存在且几乎处处唯一。式（51.1）等价于对每个有界 $\mathcal G$-可测实函数 $H$ 有 $\mathbb E[HM]=\mathbb E[HX]$。

**证明。** 在 $(\Omega,\mathcal G)$ 上记 $\mu=\mathbb P|_{\mathcal G}$，定义有限非负测度 $\nu_\pm(A)=\mathbb E[X^\pm;A]$，其中 $X^\pm$ 为正部、负部。测度性来自可列不交并上的非负积分可加性。若 $\mu(A)=0$，两种积分都为零，故 $\nu_\pm\ll\mu$。调用[《测度与积分》第十章推论 10.7](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/10_radon_nikodym_and_lebesgue_decomposition.md#L101)的 Radon–Nikodym 定理，其有限测度版本给出 $m_\pm=\mathrm d\nu_\pm/\mathrm d\mu$。二者各自的积分有限，可在 $\mathcal G$ 中的零集上改成有限值。$M=m_+-m_-$ 于是属于 $L^1(\mathcal G)$，并满足式（51.1）。

若 $M'$ 也满足该式，取 $A_k=\{M-M'\ge1/k\}\in\mathcal G$，则 $0=\mathbb E[M-M';A_k]\ge\mathbb P(A_k)/k$。对正整数 $k$ 取并，再互换 $M,M'$，即得二者几乎处处相等。由式（51.1）和有限线性组合先得到对 $\mathcal G$-简单函数的加权等式，再把有界 $H$ 一致逼近为这样的简单函数。$X,M$ 均可积，故可取极限。反过来取 $H=\mathbf1_A$ 就得到式（51.1）。

同一定义也给出观测值空间中的写法。记 $\mathbb P_Y$ 为 $Y$ 在实轴上的分布，在 Borel 集 $B$ 上令 $\widetilde\nu_\pm(B)=\mathbb E[X^\pm;Y\in B]$。这两个有限测度都对 $\mathbb P_Y$ 绝对连续。两份密度之差给出实值 Borel 函数
$$
m(y)=\frac{\mathrm d\widetilde\nu_+}{\mathrm d\mathbb P_Y}(y)
     -\frac{\mathrm d\widetilde\nu_-}{\mathrm d\mathbb P_Y}(y).
$$
对 $\{Y\in B\}$ 检验式（51.1），可得 $m(Y)=\mathbb E[X\mid\sigma(Y)]$ 几乎处处。表述 $\mathbb E[X\mid Y=y]$ 指这样一个函数 $m$ 的值。两个版本在 $\mathbb P_Y$-几乎处处相等，因为 $m_1(Y)=m_2(Y)$ 几乎处处。只有在 $\mathbb P_Y(\{y\})>0$ 时，式（51.1）才强制单点上的值为 $\mathbb E[X;Y=y]/\mathbb P(Y=y)$。

## 51.2 信息变粗时可以再平均一次

**命题 51.3（线性、保序、提出已知因子和塔式法则）。** 令 $T_{\mathcal G}X=\mathbb E[X\mid\mathcal G]$。在 $L^1(\mathcal F)$ 上，$T_{\mathcal G}$ 线性、保序，且对 $X\in L^1(\mathcal G)$ 有 $T_{\mathcal G}X=X$。若 $H$ 有界且 $\mathcal G$-可测，则 $T_{\mathcal G}(HX)=H T_{\mathcal G}X$。若 $\mathcal G\subseteq\mathcal H\subseteq\mathcal F$ 均为 $\sigma$-代数，则
$$
T_{\mathcal G}T_{\mathcal H}X=T_{\mathcal G}X .
\tag{51.2}
$$
所有等式和不等式都按几乎处处解释。若 $X$ 与 $\mathcal G$ 独立，即对所有 Borel 集 $B$ 与 $A\in\mathcal G$ 有 $\mathbb P(\{X\in B\}\cap A)=\mathbb P(X\in B)\mathbb P(A)$，则 $T_{\mathcal G}X=\mathbb EX$。

**证明。** 对线性和恒等性质，把候选函数代入式（51.1），用唯一性即可。若 $X\ge0$，取 $A_k=\{T_{\mathcal G}X\le-1/k\}\in\mathcal G$。在此集合上，$\mathbb E[T_{\mathcal G}X;A_k]\le-\mathbb P(A_k)/k$，而 $\mathbb E[X;A_k]\ge0$。可数并给出 $T_{\mathcal G}X\ge0$ 几乎处处，再由线性得到保序。对已知因子，用定理 51.2 中的加权等式检验有界 $\mathcal G$-可测函数 $H\mathbf1_A$ 即得。对塔式法则，$A\in\mathcal G$ 也属于 $\mathcal H$，所以 $\mathbb E[T_{\mathcal H}X;A]=\mathbb E[X;A]$。这给出 $T_{\mathcal G}T_{\mathcal H}X$ 的检验式。

在独立情形，给定 $A\in\mathcal G$，用独立性的定义先对 $X$ 的简单函数求得 $\mathbb E[h(X);A]=\mathbb E[h(X)]\mathbb P(A)$。对正部、负部分别从非负简单函数单调逼近，得到 $\mathbb E[X;A]=\mathbb E[X]\mathbb P(A)$，所以常值 $\mathbb EX$ 满足式（51.1）。

当 $\mathcal G$ 只含 $\varnothing,\Omega$ 时，式（51.1）给出普通期望。取 $A=\Omega$ 也得到 $\mathbb E[T_{\mathcal G}X]=\mathbb EX$。由保序对 $-|X|\le X\le |X|$ 应用 $T_{\mathcal G}$，可得 $\mathbb E|T_{\mathcal G}X|\le\mathbb E|X|$。信息分辨率改变时，累计的总贡献仍相同。

## 51.3 哪个预测的均方误差最小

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

**证明。** 取 $H=M\mathbf1_{\{|M|\le k\}}$ 用于定理 51.2 的加权等式。记 $a_k=\mathbb E[M^2;|M|\le k]$，由 Cauchy–Schwarz 有
$$
a_k=\mathbb E[X M;|M|\le k]\le(\mathbb E X^2)^{1/2}a_k^{1/2}.
$$
故 $a_k\le\mathbb E X^2$（也包括 $a_k=0$），单调收敛给出 $M\in L^2(\mathcal G)$。对 $H\in L^2(\mathcal G)$ 以 $H\mathbf1_{\{|H|\le k\}}$ 逼近，平方可积保证两边的乘积均在 $L^1$ 中收敛。因此对每个这样的 $H$ 有 $\mathbb E[H(X-M)]=0$。取 $H=M-V$，展开平方即可得式（51.3）。若有另一个最优预测，式（51.3）迫使它与 $M$ 几乎处处相等。

为证第一条方差公式，对每个 $A\in\mathcal G$ 取 $H=M\mathbf1_A$，得到 $\mathbb E[MX;A]=\mathbb E[M^2;A]$。在 $A$ 上展开 $(X-M)^2$ 并用式（51.1），知 $T_{\mathcal G}(X^2)-M^2$ 符合条件方差的积分检验式。最后在式（51.3）中取 $V=\mathbb EX$，用 $\mathbb EM=\mathbb EX$ 和 $\mathbb E[T_{\mathcal G}((X-M)^2)]=\mathbb E[(X-M)^2]$，得到第二条方差公式。

## 51.4 给定一个连续读数后怎样积分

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
其中在绝对积分无穷的观测值上，将右端改为零。

**证明。** 用[《测度与积分》定理 7.7（Tonelli）](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/07_product_measures_and_tonelli.md#L82)，可知 $g$ 和各 $\int_A f(x,y)\,\mathrm dx$ 可测，且 $\mathbb P_Y(B)=\int_B g(y)\,\mathrm dy$。$\int g(y)\,\mathrm dy=1$，故 $\{g=\infty\}$ 为 Lebesgue 零集，$\mathbb P_Y(\{g=0\}\cup\{g=\infty\})=0$。在 $0<g<\infty$ 上，除法给出总质量一的密度，其余地方选用点质量 $\delta_0$，所以式（51.5）确有两种所述性质。对任意 Borel 集 $B$，
$$
\mathbb E[K(Y,A);Y\in B]
=\int_B\int_A f(x,y)\,\mathrm dx\,\mathrm dy
=\mathbb P(X\in A,\ Y\in B).
$$
这就是条件概率的检验式。该等式从指标函数先推广到非负简单函数，再用单调收敛推广到任意非负 $h$。用于 $|h|$ 时给出右端绝对积分的期望为 $\mathbb E|h(X)|$，故绝对积分无穷的观测值属于 $\mathbb P_Y$ 零集。对 $h^\pm$ 作差就得到式（51.6）。

**例题 51.6（三角形内的两项读数）。** 令章首记录在 $0<x<y<1$ 的三角形上均匀，即 $f(x,y)=2\mathbf1_{\{0<x<y<1\}}$。求观察上限后的均方最优预测和它的均方误差。

**解。** 边缘密度为 $g(y)=2y\mathbf1_{\{0<y<1\}}$。式（51.5）使给定 $Y=y$ 的条件分布在 $(0,y)$ 上均匀，故 $M=Y/2$，条件方差是 $Y^2/12$。均方误差从后者再平均得到
$$
\mathbb E[(X-M)^2]=\int_0^1\frac{y^2}{12}\,2y\,\mathrm dy=\frac1{24}.
$$
若一律报总体平均，最好的常数是 $\mathbb EX=\mathbb E(Y/2)=1/3$。因为 $\mathbb E Y^2=1/2$，$\mathbb EY=2/3$，式（51.4）给出它的均方误差 $1/24+(1/2-4/9)/4=1/18$。记录上限所省去的误差正是不同上限之间那部分预测波动 $1/72$。

如果两列记录完全相同，取 $X=Y$ 且 $Y$ 在 $(0,1)$ 均匀，则联合分布的质量全在对角线上，而对角线的平面 Lebesgue 测度为零。式（51.5）的联合密度假设在此失效。式（51.1）仍直接给出 $M=Y$，而 $m(y)=y$ 在单个内部点任取新值仍是一个版本。这也解释了为什么连续观测下的条件分布需要指定一个版本，见习题 51.5。

逐次增添观测得到的递增 $\sigma$-代数列称为滤过。对终点的同一个可积量，按每次已知信息取条件平均，式（51.2）让相邻两次平均相容。[《鞅论》第一章](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/martingale-theory/01_introduction_to_martingale_theory.md)从有限信息块展示了这种过程怎样控制越界概率。

## 习题

[查看本章题解](SOLUTIONS.md#第五十一章)

<div data-mb-exercise="ch51-ex01">

**练习 51.1（零概率组）。** 样本点 $a,b,c,d$ 的概率分别是 $1/8,3/8,1/2,0$，$X$ 依次取 $0,4,2,100$。若仅知样本落在 $\{a,b\},\{c\},\{d\}$ 三组的哪一组，求条件期望的所有版本，并求最小均方误差。

</div>

<div data-mb-exercise="ch51-ex02">

**练习 51.2（三角形内的尾概率）。** 在例题 51.6 的模型中，求 $\mathbb P(X\ge1/3\mid Y=y)$ 在 $0<y<1$ 上的版本。对 $Y$ 积分算出无条件尾概率。

</div>

<div data-mb-exercise="ch51-ex03">

**练习 51.3（相同的平均，不同的条件分布）。** 设 $Y$ 在 $0,1$ 上等概率取值，$U$ 独立于 $Y$，在 $-1,1$ 上等概率取值。令 $X=(1+Y)U$。求 $\mathbb E[X\mid\sigma(Y)]$ 与 $\mathbb E[X^2\mid\sigma(Y)]$，并判断 $X$ 与 $Y$ 是否独立。

</div>

<div data-mb-exercise="ch51-ex04">

**练习 51.4（把准确上限改成二分标签）。** 在例题 51.6 中只报告 $Y$ 是否大于 $1/2$。求用这个标签预测 $X$ 的最优预测，计算它比使用完整 $Y$ 多出的均方误差。

</div>

<div data-mb-exercise="ch51-ex05">

**练习 51.5（给定零概率点）。** 令 $Y$ 在 $[-1,1]$ 上均匀、$X=Y^2$。令 $K(y,\cdot)=\delta_{y^2}$，再把它在 $y=0$ 处换成 $\delta_1$ 而保持其余值不动，得到 $K'$。用式（51.1）验证两者对每个 Borel 集 $A$ 都给出 $\mathbb P(X\in A\mid\sigma(Y))$ 的版本。解释为什么在此例中无法通过式（51.5）求出条件分布。

</div>
