# 第二十二章　Weitzenböck 公式与曲率的 Bochner 消失论证

在平直环面上，Hodge Laplacian 对每个系数都是同一个负 Laplacian，所以用频率便能识别所有调和形式。一般流形没有这样一套全局频率：刚在一点选好正交标架，沿不同方向先后移动标架，第二次导数会多出一个曲率项。本章计算这个额外项，辨清为什么一阶形式只看到 Ricci 曲率，而高阶形式通常要看更多曲率信息。积分以后，同一个公式既给出消失定理，也能把外微分和余微分的能量转成控制一阶导数的估计。

## 22.1　两个一阶算子合起来平方

设 $(M,g)$ 是光滑定向 Riemann 流形，$\nabla$ 是 Levi–Civita 联络，也记它在微分形式上诱导的联络为 $\nabla$。在正交单位切标架 $e_i$ 及对偶余标架 $\varepsilon^i$ 下，用 $W_i$ 表示楔乘 $\varepsilon^i$，用 $\iota_i$ 表示缩并 $e_i$，再令 $c_i=W_i-\iota_i$。在任一点，
$$
d=\sum_i W_i\nabla_{e_i},\qquad
\delta=-\sum_i\iota_i\nabla_{e_i},\qquad
c_ic_j+c_jc_i=-2\mathbf1_{\{i=j\}}I.
$$
前一式是无挠联络的交替化；后一阶公式可在该点取 $\nabla e_i=0$ 的标架，用[第二十章的 Hodge 星定义](20_hodge_star_codifferential_and_harmonic_forms.md)和 $\nabla\star=0$，因而该点正好给出平直公式。最后一个关系来自 $W_iW_j+W_jW_i=0$、$\iota_i\iota_j+\iota_j\iota_i=0$，以及 $\iota_iW_j+W_j\iota_i=\mathbf1_{\{i=j\}}I$。

曲率采用 $R(U,V)=[\nabla_U,\nabla_V]-\nabla_{[U,V]}$，其在形式丛上的诱导作用记 $R^\Lambda(U,V)$。粗 Laplacian（即联络 Laplacian）记为 $\nabla^*\nabla$，局部式为 $-\sum_i(\nabla_{e_i}\nabla_{e_i}-\nabla_{\nabla_{e_i}e_i})$，与积分分部给出的形式伴随一致。

**定理 22.1（Weitzenböck 公式）。** 在 $k$ 阶形式上，
$$
\Delta=\nabla^*\nabla+\mathcal R_k,\qquad
\mathcal R_k=\left.\sum_{i<j}c_ic_j R^\Lambda(e_i,e_j)\right|_{\Lambda^kT^*M}.
$$
这里 $\mathcal R_k$ 作用在同一点的形式值，不包含对所作用形式的任何导数。

**证明。** 在要计算的一点取正交标架使 $\nabla e_i=0$。此时 $\nabla_{e_i}c_j=0$，再用联络无挠得到 $[e_i,e_j]=0$ 在该点成立。$(d+\delta)^2=d\delta+\delta d=\Delta$。展开 $(\sum_i c_i\nabla_{e_i})^2$，相同指标项 $c_i^2=-I$ 给出 $\nabla^*\nabla$；每一对不同指标由 $c_jc_i=-c_ic_j$ 合并成 $c_ic_j[\nabla_{e_i},\nabla_{e_j}]$。就在所选点，这个交换子是 $R^\Lambda(e_i,e_j)$。由于两 Laplacian 都保持形式阶数，所以差项也保持，所得正是所写的 $\mathcal R_k$。计算点任意，故公式全局成立。$\square$

若 $M$ 紧且无边界，形式伴随的积分分部给出
$$
\|d\alpha\|_2^2+\|\delta\alpha\|_2^2
=\|\nabla\alpha\|_2^2+\int_M\langle\mathcal R_k\alpha,\alpha\rangle\,d\operatorname{vol}_g.
$$
因曲率项光滑且零阶，在紧流形上有一致的算子范数上界 $C$。特别地，
$$
\|\nabla\alpha\|_2^2\le \|d\alpha\|_2^2+\|\delta\alpha\|_2^2+C\|\alpha\|_2^2.
$$
这比只知道 $\Delta$ 的能量非负多出实质信息：它把两个外微分算子的能量转成完整的一阶控制。下一章将用这一点取得紧性。

## 22.2　一阶形式看见的是 Ricci

**命题 22.2（一阶公式与消失）。** 对一形式 $\alpha$，
$$
(\mathcal R_1\alpha)(U)=\operatorname{Ric}(U,\alpha^\sharp),\qquad
\operatorname{Ric}(U,V)=\sum_j\langle R(e_j,U)V,e_j\rangle.
$$
若 $M$ 紧、连通、无边界且 $\operatorname{Ric}\ge0$，任何调和一形式都是平行的；若 Ricci 在某一点正定，则调和一形式只能为零。

**证明。** 在一点的正规正交标架中，写 $\alpha_i=\alpha(e_i)$。$(\delta d\alpha)_i$ 是 $-\sum_j\nabla_j(\nabla_j\alpha_i-\nabla_i\alpha_j)$，$(d\delta\alpha)_i$ 是 $-\sum_j\nabla_i\nabla_j\alpha_j$，这里二阶导数按张量导数理解。加和以后，除粗 Laplacian 外只剩 $\sum_j([\nabla_j,\nabla_i]\alpha)(e_j)$。对偶联络的曲率给这一项为 $-\sum_j\alpha(R(e_j,e_i)e_j)$；对切向量的曲率在后两个内积输入间反对称，因此恰是 $\operatorname{Ric}(e_i,\alpha^\sharp)$。这说明不能把一般阶数的 $\mathcal R_k$ 直接写成 Ricci。

若 $\alpha$ 调和，左侧总能量为零。右侧两项都非负，故 $\nabla\alpha=0$，并且 Ricci 二次型对 $\alpha^\sharp$ 的值处处为零。平行形式在连通流形上的长度恒定；若在某一点 Ricci 正定，那里必须是零，因而处处是零。$\square$

## 22.3　常截面曲率下可以数清每一项

**命题 22.3（常曲率的标量项）。** 若截面曲率常为 $\kappa$，则在 $k$ 阶形式上
$$
\mathcal R_k=\kappa\,k(n-k)I.
$$

**证明。** 用常曲率公式 $R(U,V)Z=\kappa(\langle V,Z\rangle U-\langle U,Z\rangle V)$。在余标架上代入对偶作用，再以导子规则推广到楔积，可得 $R^\Lambda(e_i,e_j)=\kappa(W_i\iota_j-W_j\iota_i)$。对一个楔积基元，若 $i,j$ 都出现或都不出现，这个曲率项为零。若恰出现 $i$，可将基元写成 $\varepsilon^i\wedge\beta$，其中 $\beta$ 不含 $i,j$；先作用 $W_i\iota_j-W_j\iota_i$ 得 $-\varepsilon^j\wedge\beta$，再作用 $c_ic_j$ 得回 $\varepsilon^i\wedge\beta$。若恰出现 $j$，从 $\varepsilon^j\wedge\beta$ 开始同算：先得 $\varepsilon^i\wedge\beta$，再作用 $c_ic_j$ 又得回原基元。在所有无序下标对中，正好有 $k(n-k)$ 对恰出现一个下标，故求和得式。$\square$

所以在正的常截面曲率下，闭流形上的中间阶调和形式都消失；在曲率为零时，一切调和形式都平行。常曲率还直接给任一中间阶非零特征形式的特征值下界 $\lambda\ge\kappa k(n-k)$（当 $\kappa>0$）。这些是从同一个能量式读出的结论，不主张下界一定取到。更多关于这两个 Laplacian 的框架，可参阅 [Rosenberg, *The Laplacian on a Riemannian Manifold*](https://www.cambridge.org/core/books/abs/laplacian-on-a-riemannian-manifold/laplacian-on-a-riemannian-manifold/CC17220B0AC6494004B1A292392D00E0)。

## 习题

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 在一个正交的二维余切空间中，按顺序 $(1,\varepsilon^1,\varepsilon^2,\varepsilon^1\wedge\varepsilon^2)$，计算 $c_1c_2$ 的作用，并在这四个基元上核对 $c_1c_2(W_1\iota_2-W_2\iota_1)$ 的结果。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 在半径二的标准圆四球面 $S^4$ 上，算一、二、三阶形式的 $\mathcal R_k$。分别说明调和形式是否存在，以及非零特征形式的特征值有什么下界。这里不要求求实际最小特征值。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 设 $M$ 紧、连通且无边界，Ricci 半正，并在一个点严格正定。证明一形式即使只给出 $d\alpha=\delta\alpha=0$，也必为零。再说明为什么平直环面并不能在去掉「一个点严格正定」后成为相同结论的例子。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 在乘积度量的 $S^2\times\mathbb T^2$ 上，刻画全部调和一形式。解释 Ricci 在球面方向严格正，为什么仍不能消去其余方向。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 在紧连通无边界、Ricci 非负的流形上，设 $\alpha$ 为非零调和一形式。证明其对偶向量场处处非零、流保度量且其积分曲线是测地线。用平直二维环面说明积分曲线未必闭合。

</div>

[查看本章习题解答](SOLUTIONS.md#第二十二章)
