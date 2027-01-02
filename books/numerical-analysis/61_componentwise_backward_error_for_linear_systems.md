# 第六十一章　线性方程组的分量后向误差

线性方程组的数值误差分析既要估计近似解的残差，也要确定使近似解成为精确解所需的最小数据扰动。若系数的各分量具有不同量级，统一的绝对误差尺度可能低估较小分量的相对误差。本章对各矩阵元素和右端向量分量分别指定扰动权重，推导精确的后向误差公式及其可行性条件。该公式无需求逆矩阵，并能处理要求保持不变的元素。

## 61.1　加权分量扰动模型

设 $A\in\mathbb K^{m\times n}$、$b\in\mathbb K^m$，其中 $\mathbb K$ 为实数域或复数域，给定候选近似解 $\widehat x\in\mathbb K^n$，其中 $m,n\ge1$ 为整数。记 $r=b-A\widehat x$ 为精确残差。另给定逐项非负的实矩阵 $E\in\mathbb R^{m\times n}$ 和向量 $f\in\mathbb R^m$，允许同域扰动 $\Delta A\in\mathbb K^{m\times n}$、$\Delta b\in\mathbb K^m$ 满足以下预算，其中 $\eta\ge0$：

$$
|\Delta A|\le\eta E,\qquad |\Delta b|\le\eta f,
$$

绝对值与不等式均按分量理解。分量后向误差定义为满足

$$
(A+\Delta A)\widehat x=b+\Delta b
$$

且满足上述预算的最小非负 $\eta$；若不存在有限可行的 $\eta$，则定义为无穷大。有限情形下最小值的取得性将在 61.2 中由显式构造证明。选择 $E=|A|$、$f=|b|$ 得到相对分量误差：原数据中为零的元素须保持为零。若只允许改变矩阵、不改变右端，则取 $f=0$ 即可；其他具体误差预算也可通过选取相应非负权重表示。

## 61.2　Oettli–Prager 后向误差公式

定义 $d=E|\widehat x|+f$，其每个分量非负。若 $\widehat x$ 对某些满足预算的扰动后的数据为精确解，则 $\Delta A\widehat x-\Delta b=r$。对行 $i$ 使用三角不等式得到

$$
|r_i|\le\sum_j|\Delta A_{ij}||\widehat x_j|+|\Delta b_i|
\le\eta d_i.
$$

由此得到必要条件。反之，假设所有分量满足该不等式。若 $d_i=0$，则 $r_i=0$，该行扰动均可取零。若 $d_i>0$，令 $\gamma_i=r_i/d_i$，并对该行取

$$
\Delta A_{ij}=
\begin{cases}
\gamma_i E_{ij}\overline{\widehat x_j}/|\widehat x_j|,&\widehat x_j\ne0,\\
0,&\widehat x_j=0,
\end{cases}
\qquad
\Delta b_i=-\gamma_i f_i.
$$

在实数情形共轭符号可略去。由于 $|\gamma_i|\le\eta$，各分量均在扰动预算内。同时

$$
\sum_j\Delta A_{ij}\widehat x_j-\Delta b_i
=\gamma_i\left(\sum_j E_{ij}|\widehat x_j|+f_i\right)=r_i.
$$

由此构造出满足预算的扰动。合并必要性与充分性可得精确后向误差

$$
\eta_*=\max_{1\le i\le m}\frac{|r_i|}{(E|\widehat x|+f)_i},
$$

其中约定 $0/0=0$、正数除以零为无穷大。当 $\eta_*$ 有限时，上面的构造也确实取得了最小值，而不只是获得上界。该公式并不要求 $A$ 为方阵或非奇异；精确解的可行性是由扰动构造直接建立的。

## 61.3　相对分量误差及缩放不变性

在常见选择 $E=|A|$、$f=|b|$ 下，有

$$
\eta_*=\max_i\frac{|b_i-(A\widehat x)_i|}{(|A||\widehat x|+|b|)_i}.
$$

由于分子按三角不等式不超过分母，任何候选解的相对分量后向误差都不超过一。若某行的分母为零，则该行残差也为零。

若用非奇异对角矩阵 $D$ 对各行重新缩放，新的数据为 $DA,Db$，候选解仍为 $\widehat x$；分子和分母的第 $i$ 项都乘以 $|D_{ii}|$，所以相对分量误差完全不变。若更换变量 $x=S y$，其中 $S$ 为非奇异对角矩阵，则新数据为 $AS,b$，新候选解为 $\widehat y=S^{-1}\widehat x$；逐分量有 $|AS||\widehat y|=|A||\widehat x|$，残差未变，因此同样不变。上述不变性使该误差指标不受相应对角行缩放及变量单位变换的影响。

例如 $A=\operatorname{diag}(1,10^{-8})$、$b=(1,10^{-8})^\top$、$\widehat x=(1,0)^\top$。残差的无穷范数为 $10^{-8}$，相对于最大的输入分量很小。然而第二行的相对后向误差为一：只有允许把右端的该分量完全取消，才可让候选解的第二分量零满足此方程。近似解并没有正确恢复第二分量，分量后向误差反映出这一误差。

## 61.4　后向误差与前向误差界

若 $A$ 可逆且为方阵，令 $x_*=A^{-1}b$，并选取无穷范数以及其诱导矩阵范数。真实误差满足 $A(\widehat x-x_*)=-r$，也就是

$$
\|\widehat x-x_*\|_\infty\le\|A^{-1}\|_\infty\|r\|_\infty.
$$

更精细地，根据分量不等式 $|\widehat x-x_*|\le|A^{-1}||r|$，若 $\eta_*<\infty$，结合行预算不等式可得

$$
|\widehat x-x_*|\le\eta_*|A^{-1}|(E|\widehat x|+f).
$$

该分量界还要求取得 $|A^{-1}|$ 的可信包围。在相对分量模型下，若 $x_*\ne0$，令 $\kappa_\infty=\|A\|_\infty\|A^{-1}\|_\infty$。由

$$
\|r\|_\infty\le\eta_*\bigl(\|A\|_\infty\|\widehat x\|_\infty+\|b\|_\infty\bigr)
$$

及 $\|b\|_\infty\le\|A\|_\infty\|x_*\|_\infty$，再用 $\|\widehat x\|_\infty\le\|x_*\|_\infty+\|\widehat x-x_*\|_\infty$，得到当 $\eta_*\kappa_\infty<1$ 时

$$
\frac{\|\widehat x-x_*\|_\infty}{\|x_*\|_\infty}
\le\frac{2\eta_*\kappa_\infty}{1-\eta_*\kappa_\infty}.
$$

因此由小的输入扰动导出小的输出误差界，还需控制问题的条件数。当该条件不成立，精确后向误差公式仍然有效，只是上述相对前向上界不再适用。所有这些公式以精确残差为基础；若残差来自舍入后的计算，须取得真实残差的可靠包围；计算分量后向误差的上界时，还需为正分母取得可靠下界，若分母下界尚不能证实为正，须另行证明实际分母为零并按 61.2 处理，或取得更紧的正下界。

## 61.5　习题

<div data-mb-exercise="ch61-ex01">

**习题 61.1（精确分量误差及复数相位）。** 证明精确后向误差公式的必要性和充分性，并验证复数情形的相位选择为什么能够正确产生 $r_i$。

</div>

<div data-mb-exercise="ch61-ex02">

**习题 61.2（二元方程组的最小扰动）。** 取 $A=\begin{pmatrix}2&-1\\1&3\end{pmatrix}$、$b=(1,5)^\top$、$\widehat x=(1,3/2)^\top$，在相对分量模型中计算精确后向误差，并构造一组满足最小预算的扰动。

</div>

<div data-mb-exercise="ch61-ex03">

**习题 61.3（对角缩放不变性）。** 证明相对分量后向误差在非奇异对角行缩放和非奇异对角变量缩放下不变，并解释原矩阵的零元素如何被对待。

</div>

<div data-mb-exercise="ch61-ex04">

**习题 61.4（量级差异与不可行扰动）。** 令 $A=\operatorname{diag}(1,\varepsilon)$、$b=(1,\varepsilon)^\top$、$\widehat x=(1,0)^\top$，其中 $0<\varepsilon<1$。计算残差范数、相对分量后向误差和实际相对前向误差；若不许扰动右端，分量后向误差又是多少？

</div>

<div data-mb-exercise="ch61-ex05">

**习题 61.5（后向误差与条件数）。** 从残差和逆矩阵范数推导 61.4 的相对前向误差上界；当 $\eta_*=10^{-6}$、$\kappa_\infty\le100$ 时，给出一个显式小数上界。

</div>

[本章习题解答](SOLUTIONS.md#第六十一章)
