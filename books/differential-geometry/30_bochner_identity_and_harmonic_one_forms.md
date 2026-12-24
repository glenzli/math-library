# 第三十章　非负 Ricci 曲率怎样限制调和一形式

在平坦环面上，常系数的一形式全局有定义：它们沿闭路可以有非零积分，不能写成某个单值函数的微分。换到正曲率的球面，能不能找到类似的一形式？要回答这个问题，先比较两种看起来都像“逐方向求两次导数”的 Laplace 算子：一个来自外微分及其伴随，一个来自 Levi-Civita 联络。它们相差的正好是 Ricci 曲率。

## 30.1 先固定 Laplace 算子的正号

本章令 $M$ 为光滑、定向、紧而无边界的连通黎曼流形（简称闭流形），维数为 $n$，度量为 $g$。写 $dV$ 为黎曼体积形式，$d$ 为外微分，$\delta$ 为它关于 $L^2(dV)$ 的形式伴随。在一个正交标架 $e_1,\ldots,e_n$ 中，
$$
\delta\eta=-\sum_i \iota_{e_i}\nabla_{e_i}\eta
\tag{30.1}
$$
对任意正次数微分形式 $\eta$ 成立。其理由是：在一点选取协变导数为零的正交标架，无挠性给 $d\beta=\sum_i e^i\wedge\nabla_{e_i}\beta$；楔乘 $e^i$ 的点态伴随是插入 $e_i$，再对 $\nabla_{e_i}$ 作分部积分得到负号。具体说，配对与导数交换所多出的是向量场 $\sum_i\langle\beta,\iota_{e_i}\eta\rangle e_i$ 的散度，在闭流形上积分为零。因此 (30.1) 的积分配对满足伴随定义。

定义 Hodge Laplace 算子 $\Delta_H=d\delta+\delta d$；在函数上记为 $\Delta_0=\delta d=-\operatorname{div}\operatorname{grad}$，与[第二十五章](25_conformal_laplacian_and_yamabe_variation.md)的非负号约定一致。另一种算子是粗糙 Laplace 算子
$$
\nabla^*\nabla=
-\sum_i\left(\nabla_{e_i}\nabla_{e_i}-\nabla_{\nabla_{e_i}e_i}\right),
$$
也是非负意义下的算子；按度量相容分部积分，有 $\int_M\langle\nabla^*\nabla\alpha,\alpha\rangle\,dV=\int_M|\nabla\alpha|^2\,dV$。两者虽在欧氏常标架下重合，却不能在有曲率时随意混用。

## 30.2 换一个二阶次序会留下 Ricci

**定理 30.1（一形式上的 Weitzenböck 公式）。** 取[第十章](10_curvature_and_sectional_curvature.md)的曲率符号，在一形式上有
$$
\Delta_H\alpha=\nabla^*\nabla\alpha+\operatorname{Ric}^\sharp\alpha ,
\tag{30.2}
$$
其中 $(\operatorname{Ric}^\sharp\alpha)(v)=\operatorname{Ric}(v,\alpha^\sharp)$，$\alpha^\sharp$ 由度量把一形式换成向量。特别地，
$$
\int_M\bigl(|d\alpha|^2+|\delta\alpha|^2\bigr)\,dV
=\int_M\bigl(|\nabla\alpha|^2+\operatorname{Ric}(\alpha^\sharp,\alpha^\sharp)\bigr)\,dV .
\tag{30.3}
$$

**证明。** 在所算点取正交的测地标架，令 $\alpha_j=\alpha(e_j)$。写二阶导数时，将 $\nabla_i\nabla_j\alpha$ 理解为先求协变导数再对其整体求导；此点的标架联络为零。由无挠性和 (30.1)，
$$
\begin{aligned}
(d\alpha)_{ij}&=\nabla_i\alpha_j-\nabla_j\alpha_i,\\
(\Delta_H\alpha)_j
&=-\sum_i\nabla_i\nabla_i\alpha_j+
\sum_i(\nabla_i\nabla_j-\nabla_j\nabla_i)\alpha_i.
\end{aligned}
$$
对协向量，交换子作用是原向量曲率的负对偶：对任意向量场 $Z$ 在标量 $\alpha(Z)$ 上展开两次导数，得到 $(R(X,Y)\alpha)(Z)=-\alpha(R(X,Y)Z)$。因此最后一项为
$$
-\sum_i\alpha(R(e_i,e_j)e_i)
=\sum_i g(R(e_i,e_j)\alpha^\sharp,e_i)
=\operatorname{Ric}(e_j,\alpha^\sharp).
\tag{30.4}
$$
中间等号用曲率在最后两个内积位置的反对称性，确立了 Ricci 项的正号。首项是这一点的 $\nabla^*\nabla$，所以得到 (30.2)。对 $\alpha$ 作积分配对，分别使用 $d$ 的伴随和协变分部积分，即得 (30.3)。

比如在曲率为 $+1/r^2$ 的圆二球面上，右边最后一项是 $r^{-2}|\alpha|^2$，不是它的负数。这个符号决定下面的障碍方向。

## 30.3 从调和到平行，再读出一次上同调

**推论 30.2（非负 Ricci 的调和一形式）。** 若 $\operatorname{Ric}\ge0$，则每个调和一形式——即 $\Delta_H\alpha=0$ 的一形式——都是平行一形式。若又在某一点 $\operatorname{Ric}$ 正定，则唯一调和一形式是零。无论是否有正定点，调和一形式的空间维数不超过 $n$。

**证明。** 对调和一形式，(30.3) 的左边为零，因为它等于 $\langle\Delta_H\alpha,\alpha\rangle$ 的积分。右边两项都非负，故连续的 $|\nabla\alpha|^2$ 和 Ricci 项必须处处为零。平行一形式沿任一路径由一个起点值唯一确定，其范数沿路径不变。如果在某点正定，它在那点只能取零值，便处处为零。一般地，固定一点取值是调和一形式空间到余切空间的线性单射，给维数界。反过来，任何平行一形式（不论曲率符号）由 (30.1) 和交替化都闭且余闭，故是调和的。

若要将结论翻译成 de Rham 一次上同调，只需要函数的一个标准解方程结论，不预设高次数 Hodge 分解：在连通闭流形上，任一均值零的光滑 $u$ 有均值零的光滑解 $\Delta_0f=u$。这可由均值零子空间上的 Poincaré 不等式、弱解存在和椭圆正则性得出。对任一闭一形式 $\alpha$，$\delta\alpha$ 的积分为零（与 $d1$ 配对），取 $\Delta_0f=\delta\alpha$，则 $\alpha-df$ 闭且余闭。另一方面，调和一形式必闭且余闭，因为其 Hodge 能量即 (30.3) 左边；若调和代表之差是 $df$，则
$$
\|df\|_{L^2}^2=\int_M f\,\delta df\,dV=0,
$$
所以同一类的调和代表唯一。于是一次实上同调维数在非负 Ricci 下不超过 $n$，且一旦有正定点便为零。

**例题 30.3（平坦环面达到上界）。** 在 $T^n=\mathbb R^n/\mathbb Z^n$ 的平坦度量下，每个 $dx_i$ 都下降并平行，值在线性空间中独立，故全部调和一形式正是它们的常系数组合。$dx_i$ 沿第 $i$ 个坐标圆积分为 $1$，沿其他坐标圆为零，所以这些形式的调和性并不意味着它们是恰当形式。这与圆球面的情形不同：后者正 Ricci，根本没有非零调和一形式。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 在欧氏平面取 $\alpha=x^2y\,dx+xy^2\,dy$。先分别计算 $d\alpha,\delta\alpha$，再由两项和算 $\Delta_H\alpha$。最后核对结果是否和分量上的 $-(\partial_x^2+\partial_y^2)$ 一致。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 半径为 $r$ 的圆二球面上，令 $f=r\cos\theta$ 为高度函数。算 $\Delta_0f$，并由 $d$ 与 Laplace 算子的关系求 $\Delta_H(df)$。解释这并不构成或逼出一个非零调和一形式。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 给平坦环面上的一形式 $\alpha=\sum_i a_i\,dx_i$（各 $a_i$ 均为常数），用闭路积分直接证明它恰当当且仅当全体 $a_i=0$。再证明调和一形式必恰好是这些常系数形式。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 在圆球面 $S^2_r$ 与平坦环面 $T^2$ 的黎曼积上求全部调和一形式。该度量在哪些点满足 Ricci 正定？为什么不能把“有正 Ricci 方向”误作推论 30.2 的正定条件？

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 设 $n\ge2$ 且 $\operatorname{Ric}\ge\kappa g$，$\kappa>0$。若 $\Delta_0 f=\lambda f$、$f$ 非常数，利用 (30.3) 检验 $\lambda\ge n\kappa/(n-1)$。提示：对 $\alpha=df$，用 Hessian 的范数平方至少是迹平方的 $1/n$；思考圆二球面上的高度函数何以达到等号。

</div>
