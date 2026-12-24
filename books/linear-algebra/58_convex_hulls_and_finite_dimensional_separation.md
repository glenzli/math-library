# 第五十八章　凸包与有限维分离：非负重心坐标怎样控制线段与距离

上一章允许仿射组合的系数取任意实数，只需和为一。如果再要求这些系数非负，组合点就不能越过原来点列的凸包；这一限制让线性方程中的坐标获得了几何意义。本章建立凸组合、单纯形中的重心坐标和 Carathéodory 定理，说明在高维空间中一个凸包点实际只需要多少原始点表示。最后利用有限维欧氏空间中的距离极小元，证明闭凸集的分离判据。

## 58.1 凸集与凸包的有限组合

固定有限维实向量空间 $V$。集合 $C\subseteq V$ 为凸集，指对任意 $x,y\in C$ 及 $0\le t\le1$，均有 $(1-t)x+ty\in C$，也就是连接两点的整条线段包含于集合中。允许空集为凸集。

**命题 58.1（有限凸组合刻画）。** $C$ 为凸集当且仅当对任意正整数 $k$、任意 $x_1,\ldots,x_k\in C$ 与非负实数 $\lambda_1,\ldots,\lambda_k$ 满足 $\sum_i\lambda_i=1$，有 $\sum_i\lambda_i x_i\in C$。

**证明。** 反向只需取 $k=2$。正向用归纳：对 $k=1$ 显然成立。若 $\lambda_k=1$，其余权全为零，所得点就是 $x_k$。若 $\lambda_k<1$，令 $\mu_i=\lambda_i/(1-\lambda_k)$（$i<k$），这些系数非负且和为一。由归纳假设 $z=\sum_{i<k}\mu_i x_i\in C$。再用线段凸性知
$$
(1-\lambda_k)z+\lambda_k x_k=\sum_{i=1}^k\lambda_i x_i\in C.
$$
故结论成立。$\square$

给定非空集合 $S\subseteq V$，其凸包 $\operatorname{conv}S$ 是包含 $S$ 的所有凸集之交。因此它是包含 $S$ 的最小凸集。

**命题 58.2（凸包的计算）。** 凸包恰是所有从 $S$ 中有限多个点作凸组合所得的集合：
$$
\operatorname{conv}S
=\left\{\sum_{i=1}^k\lambda_i x_i:
k\ge1,\ x_i\in S,\ \lambda_i\ge0,\ \sum_i\lambda_i=1\right\}.
$$

**证明。** 记右侧为 $H$。取单点组合即知 $S\subseteq H$。若 $u,v\in H$，分别写成有限凸组合，则对 $0\le t\le1$，按 $1-t$ 和 $t$ 缩放各自的组合系数后拼成一组新系数，仍非负且和为一。于是 $(1-t)u+tv\in H$，所以 $H$ 凸。任意包含 $S$ 的凸集由命题 58.1 必包含全部这些组合，故也包含 $H$；这就证明 $H=\operatorname{conv}S$。$\square$

凸包与仿射包不同。若 $S$ 为两个不同点，凸包是连接它们的闭线段，仿射包却是经过它们的整条直线。

## 58.2 单纯形的重心坐标

设 $p_0,\ldots,p_k$ 仿射无关。它们的凸包称为一个 $k$ 维单纯形。根据第五十七章的重心坐标定理，任意 $x$ 在仿射包内都有唯一的系数 $\lambda_i(x)$，满足
$$
x=\sum_{i=0}^k\lambda_i(x)p_i,\qquad \sum_{i=0}^k\lambda_i(x)=1.
$$

**推论 58.3（单纯形成员判据）。** 对 $x\in\operatorname{aff}\{p_0,\ldots,p_k\}$，有
$$
x\in\operatorname{conv}\{p_0,\ldots,p_k\}
\quad\Longleftrightarrow\quad
\lambda_i(x)\ge0\ \text{对所有 }0\le i\le k.
$$

**证明。** 若全部系数非负，即为一组凸组合，因此属于凸包。若 $x$ 在凸包中，由命题 58.2 存在一组非负系数表示它，把重复点的系数合并即可写成对指定点列的组合。重心坐标的唯一性迫使这组系数恰为 $\lambda_i(x)$，所以所有重心坐标非负。$\square$

例如三点 $(0,0),(2,0),(0,3)$ 围成的三角形中，点 $(x,y)$ 的三个重心坐标为
$$
1-\frac x2-\frac y3,\quad \frac x2,\quad\frac y3.
$$
由非负判据，三角形区域由三个线性不等式 $x\ge0,y\ge0,x/2+y/3\le1$ 刻画。点 $(1,1)$ 满足三条严格不等式，点 $(2,3)$ 则不满足第三条。

对于任意固定单纯形，上述坐标是其仿射包上的仿射函数：若 $x=p_0+\sum_{i=1}^k t_i(p_i-p_0)$，则 $\lambda_i(x)=t_i$ 对 $i\ge1$，且 $\lambda_0(x)=1-\sum_{i\ge1}t_i$。这给出用仿射函数的非负区域描述单纯形的坐标表达。

## 58.3 Carathéodory 定理：至多需要维数加一个点

从凸包的定义看，一个点可以由任意多原始点的凸组合表示。但在有限维空间中可以减少所使用的原始点数量。

**定理 58.4（Carathéodory 定理）。** 设 $S$ 是 $n$ 维实向量空间 $V$ 的非空子集。任意 $x\in\operatorname{conv}S$ 都能写成至多 $n+1$ 个 $S$ 中点的凸组合。更一般地，若 $\operatorname{aff}S$ 的维数为 $r$（对任意非空 $S$，它指包含 $S$ 的最小仿射子空间），则只需要至多 $r+1$ 个点。

**证明。** 固定这样的 $x$。由命题 58.2，在所有有限凸组合表示中取使用正系数点数最少的一种，记为
$$
x=\sum_{i=1}^{k}\lambda_i p_i,\qquad
p_i\in S,\ \lambda_i>0,\ \sum_i\lambda_i=1.
$$
假设 $k>n+1$。按上一章仿射无关的维数上界，这些点存在非平凡仿射关系
$$
\sum_{i=1}^k c_i p_i=0,\qquad
\sum_{i=1}^k c_i=0,
$$
其中至少有一个 $c_i\ne0$。由于系数和为零，必同时有正、负系数。令
$$
t=\min_{\{i:c_i>0\}}\frac{\lambda_i}{c_i}>0,\qquad
\lambda_i'=\lambda_i-tc_i.
$$
对 $c_i>0$，按 $t$ 的选择知 $\lambda_i'\ge0$，且至少一个这样的系数恰为零；对 $c_i\le0$，有 $\lambda_i'\ge\lambda_i>0$。由齐次关系，
$$
\sum_i\lambda_i'=1,\qquad \sum_i\lambda_i'p_i=x.
$$
删除零系数项后，得到使用更少正系数点的凸组合，与最少性矛盾。因此 $k\le n+1$。

若 $S$ 位于一个 $r$ 维仿射子空间 $a+U$ 中，则将 $x,S$ 同时平移 $-a$ 到 $r$ 维线性空间 $U$，对它们应用刚证的结果，再平移回去。因为凸组合的系数和为一，共同平移与凸组合相容，故得到更精细的界。任意非空 $S$ 的仿射包确实存在：固定 $a\in S$，它就是 $a+\operatorname{span}(S-a)$，证明与有限点的公式相同。$\square$

这个界在一般情形下不能减少。若 $S$ 由 $n+1$ 个仿射无关点组成，取其均值 $x=\frac1{n+1}\sum_{i=0}^n p_i$。其所有重心坐标严格为正且唯一。若用更少点表示，就会有某个重心系数为零，与唯一性矛盾。

**推论 58.5（紧集的凸包紧）。** 在有限维欧氏空间 $\mathbb R^n$ 中，若 $S$ 非空且紧，则 $\operatorname{conv}S$ 也紧。

**证明。** 定义标准系数单纯形
$$
\Lambda=\left\{(\lambda_0,\ldots,\lambda_n)\in\mathbb R^{n+1}:
\lambda_i\ge0,\ \sum_i\lambda_i=1\right\}.
$$
它闭有界，故紧。Carathéodory 定理给凸包是连续映射
$$
S^{n+1}\times\Lambda\longrightarrow \mathbb R^n,\qquad
((p_i)_{i=0}^n,\lambda)\longmapsto\sum_{i=0}^n\lambda_i p_i
$$
的完整像：不足 $n+1$ 个点的表示可以任取 $S$ 中已知一点补齐并赋予零系数；反过来任何参数像都是凸组合。定义域为有限个紧空间的积，故紧，其连续像也紧。$\square$

非空性在补足参数时使用。如果 $S$ 为空，可自然规定其凸包为空，也仍为紧集；但不需要套用上述参数表示。

## 58.4 闭凸集上的距离极小与严格分离

现在固定 $\mathbb R^n$ 的通常 Euclidean 内积和范数。设 $C\subseteq\mathbb R^n$ 为非空闭凸集，不要求有界。对任意 $x\in\mathbb R^n$ 考虑距离
$$
\operatorname{dist}(x,C)=\inf_{z\in C}\|x-z\|_2 .
$$

**定理 58.6（闭凸集的唯一最近点）。** 存在唯一 $p\in C$ 达到上述最小值，并且对 $p\in C$，有以下充要条件：
$$
p\text{ 是 }x\text{ 在 }C\text{ 中的最近点}
\quad\Longleftrightarrow\quad
\langle x-p,z-p\rangle\le0\quad\text{对每个 }z\in C.
\tag{58.1}
$$

**证明。** 首先取一个 $z_0\in C$，令 $R=\|x-z_0\|_2$。集合 $C\cap\{z:\|x-z\|_2\le R\}$ 非空（含 $z_0$）、闭有界，故紧。连续距离函数在这个紧集上达到最小值；集外的点距离大于 $R$，而集内最小距离不超过 $R$，所以这也是在全体 $C$ 上的最小值。

设 $p$ 达到最小，对任意固定 $z\in C$ 与 $0<t\le1$，凸性给 $p+t(z-p)\in C$。比较平方距离，
$$
\|x-p\|_2^2
\le\|x-p-t(z-p)\|_2^2
=\|x-p\|_2^2-2t\langle x-p,z-p\rangle+t^2\|z-p\|_2^2.
$$
消去共同项并除以 $t>0$，使 $t\to0^+$，得 $\langle x-p,z-p\rangle\le0$。反过来若 (58.1) 对所有 $z$ 成立，则
$$
\|x-z\|_2^2
=\|x-p\|_2^2-2\langle x-p,z-p\rangle+\|z-p\|_2^2
\ge\|x-p\|_2^2+\|z-p\|_2^2.
$$
因此 $p$ 为最小点，且对任意 $z\ne p$ 不等式右侧严格大于最小平方距离，故最近点唯一。$\square$

对于线性子空间，若将 $z-p$ 取作任意方向及其负方向，上述不等式两侧符号颠倒，便迫使内积恒为零。这恢复了第五章的正交投影条件。对一般闭凸集，只需向集合允许的方向检验一个不等式，因此可以在边界处取得最近点。

**推论 58.7（外点与闭凸集的严格分离）。** 若 $C$ 非空闭凸，$x\notin C$，则存在非零向量 $a$ 与实数 $\alpha<\beta$，使
$$
\langle a,z\rangle\le\alpha\quad(z\in C),
\qquad \langle a,x\rangle=\beta.
$$

**证明。** 令 $p$ 为 $x$ 在 $C$ 中的最近点，则 $p\ne x$。取 $a=x-p\ne0$。由 (58.1)，对所有 $z\in C$ 有 $\langle a,z\rangle\le\langle a,p\rangle=:\alpha$。同时
$$
\langle a,x\rangle=\langle a,p\rangle+\|x-p\|_2^2=:\beta>\alpha.
$$
因此超平面 $\langle a,v\rangle=(\alpha+\beta)/2$ 将整个 $C$ 与外点 $x$ 严格分隔开来。$\square$

证明的关键不是猜测某条可能的分割超平面，而是直接用最近点和外点的连线作为法向量。闭性确保最小距离能达到，凸性保证由最近点沿集合内任何方向稍作移动仍在集合中，从而得到支撑不等式。

## 习题

<div data-mb-exercise="ch58-ex01">

**58.1** 给出平面中三点 $(0,0),(4,0),(0,2)$ 围成的单纯形的三个重心坐标及相应非负不等式，并判断点 $(1,1)$ 和 $(3,1)$ 是否在其凸包中。

</div>

<div data-mb-exercise="ch58-ex02">

**58.2** 在 $\mathbb R^2$ 中取 $S=\{(0,0),(1,0),(0,1),(1,1)\}$。从四点等权平均表示开始，利用一条非平凡仿射关系将中心点的凸组合项数减少，并核对结果。

</div>

<div data-mb-exercise="ch58-ex03">

**58.3** 取紧集 $S=\{(t,t^2):0\le t\le1\}$，证明其凸包紧，求凸包包含它的原曲线之外的一个点，并说明任意凸包点至多由几个原曲线点表示。

</div>

<div data-mb-exercise="ch58-ex04">

**58.4** 在 $\mathbb R^2$ 中取闭凸集 $C=\{(u,v):u\ge0,v\ge0\}$ 与外点 $x=(-2,3)$。找出最近点并用 (58.1) 核对，计算严格分离中可选的 $a,\alpha,\beta$。

</div>

<div data-mb-exercise="ch58-ex05">

**58.5** 给定闭线段 $C=\{(t,0):0\le t\le1\}$ 以及 $x=(3,2)$。利用最近点的充要条件确定 $p$，算出距离与一条严格分离直线，并核对整条线段都在直线的同一侧。

</div>
