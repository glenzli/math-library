# 第三十章　Bochner 恒等式与调和一形式

Hodge Laplace 算子由外微分及其形式伴随构成，粗糙 Laplace 算子由 Levi-Civita 联络构成。在一形式上，两算子之差由 Ricci 曲率给出。本章推导这一 Weitzenböck 公式，并应用于非负 Ricci 曲率下调和一形式和平行一形式的关系，以及一次 de Rham 上同调的维数估计。

## 30.1　Hodge Laplace 算子与粗糙 Laplace 算子

本章令 $M$ 为光滑、定向、紧而无边界的连通黎曼流形（简称闭流形），维数为 $n$，度量为 $g$。写 $dV$ 为黎曼体积形式，$d$ 为外微分，$\delta$ 为它关于 $L^2(dV)$ 的形式伴随。在一个正交标架 $e_1,\ldots,e_n$ 中，
$$
\delta\eta=-\sum_i \iota_{e_i}\nabla_{e_i}\eta
\tag{30.1}
$$
对任意正次数微分形式 $\eta$ 成立。其理由是：在一点选取协变导数为零的正交标架，无挠性给 $d\beta=\sum_i e^i\wedge\nabla_{e_i}\beta$；楔乘 $e^i$ 的点态伴随是插入 $e_i$，再对 $\nabla_{e_i}$ 作分部积分得到负号。具体说，配对与导数交换所多出的是向量场 $\sum_i\langle\beta,\iota_{e_i}\eta\rangle e_i$ 的散度，在闭流形上积分为零。因此 (30.1) 的积分配对满足伴随定义。

定义 Hodge Laplace 算子 $\Delta_H=d\delta+\delta d$；在函数上记为 $\Delta_0=\delta d=-\operatorname{div}\operatorname{grad}$，与[第二十五章](25_conformal_laplacian_and_yamabe_variation.md)的 $\Delta_g=\operatorname{div}_g\nabla$ 约定相比，$\Delta_0=-\Delta_g$；第二十五章共形 Laplace 算子中的二阶项 $-a_n\Delta_g$ 正是 $a_n\Delta_0$。另一种算子是粗糙 Laplace 算子
$$
\nabla^*\nabla=
-\sum_i\left(\nabla_{e_i}\nabla_{e_i}-\nabla_{\nabla_{e_i}e_i}\right),
$$
在闭流形的 $L^2$ 积分配对下也是非负算子。由度量相容性与分部积分，$\int_M\langle\nabla^*\nabla\alpha,\alpha\rangle\,dV=\int_M|\nabla\alpha|^2\,dV$。两算子在欧氏常标架下重合，其在一般曲率条件下的关系见下一节。

## 30.2　一形式的 Weitzenböck 公式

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

**证明。** 在所算点取正交的测地标架，令 $\alpha_j=\alpha(e_j)$。写二阶导数时，将 $\nabla_i\nabla_j\alpha$ 理解为二阶协变导数，亦即 $\nabla_{e_i}(\nabla_{e_j}\alpha)-\nabla_{\nabla_{e_i}e_j}\alpha$；在所取点标架联络为零，由无挠性知 $[e_i,e_j]$ 在该点也为零。由无挠性和 (30.1)，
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
中间等号来自曲率在最后两个内积位置的反对称性，从而确定 Ricci 项的正号。首项为该点处的 $\nabla^*\nabla$，故得 (30.2)。与 $\alpha$ 作积分配对，分别利用 $d$ 的形式伴随及协变分部积分，即得 (30.3)。

例如在截面曲率为 $+1/r^2$ 的圆二球面上，Ricci 项为 $r^{-2}|\alpha|^2$，因此积分恒等式右侧为两个非负项之和。

## 30.3　调和一形式与一次 de Rham 上同调

**推论 30.2（非负 Ricci 的调和一形式）。** 若 $\operatorname{Ric}\ge0$，则每个调和一形式——即 $\Delta_H\alpha=0$ 的一形式——都是平行一形式。若又在某一点 $\operatorname{Ric}$ 正定，则唯一调和一形式是零。无论是否有正定点，调和一形式的空间维数不超过 $n$。

**证明。** 对调和一形式，(30.3) 左侧等于 $\langle\Delta_H\alpha,\alpha\rangle$ 的积分，因而为零。右侧两项均非负，故连续函数 $|\nabla\alpha|^2$ 及 Ricci 项处处为零。平行一形式沿任一路径由起点值唯一确定，且范数保持不变。若 Ricci 在某点正定，则该一形式在此点为零，进而处处为零。一般地，固定一点的取值映射是调和一形式空间至余切空间的线性单射，从而得到维数上界。反之，任意平行一形式（无须曲率符号条件）由 (30.1) 和交替化知为闭且余闭，故为调和一形式。

若要将结论翻译成 de Rham 一次上同调，只需要函数的一个标准解方程结论，不预设高次数 Hodge 分解：在连通闭流形上，任一均值零的光滑 $u$ 有均值零的光滑解 $\Delta_0f=u$。这里使用以下标准椭圆理论结果：在均值零的 Sobolev 空间 $H^1(M)$ 中，Poincaré 不等式使双线性型 $(f,h)\mapsto\int_M\langle df,dh\rangle dV$ 连续且强制；泛函 $h\mapsto\int_M uh\,dV$ 连续，故由 Lax–Milgram 定理存在唯一均值零弱解。由于 $u$ 均值为零，测试函数可通过减去均值扩展至任意 $H^1$ 函数，故该解确满足全体测试函数下的方程。由光滑紧流形上的椭圆正则性，解为光滑函数。对任一闭一形式 $\alpha$，$\delta\alpha$ 的积分为零（与 $d1$ 配对），取 $\Delta_0f=\delta\alpha$，则 $\alpha-df$ 闭且余闭。另一方面，调和一形式必闭且余闭，因为其 Hodge 能量即 (30.3) 左边；若调和代表之差是 $df$，则
$$
\|df\|_{L^2}^2=\int_M f\,\delta df\,dV=0,
$$
所以同一类的调和代表唯一。于是一次实上同调维数在非负 Ricci 下不超过 $n$，且一旦有正定点便为零。

**例题 30.3（平坦环面达到上界）。** 在平坦环面 $T^n=\mathbb R^n/\mathbb Z^n$ 上，各 $dx_i$ 均可下降并成为平行一形式，且它们逐点线性无关。故调和一形式空间恰为其常系数线性组合。$dx_i$ 沿第 $i$ 个坐标圆的积分为 $1$，沿其余坐标圆的积分为零，因而这些调和一形式并非恰当形式。另一方面，圆球面具有正 Ricci 曲率，不存在非零调和一形式。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 在欧氏平面取 $\alpha=x^2y\,dx+xy^2\,dy$。先分别计算 $d\alpha,\delta\alpha$，再由两项和算 $\Delta_H\alpha$。最后核对结果是否和分量上的 $-(\partial_x^2+\partial_y^2)$ 一致。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 在半径为 $r$ 的圆二球面上，令 $f=r\cos\theta$ 为高度函数。计算 $\Delta_0f$，并利用 $d$ 与 Laplace 算子的交换关系求 $\Delta_H(df)$。说明所得非零一形式为何不是调和的。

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
