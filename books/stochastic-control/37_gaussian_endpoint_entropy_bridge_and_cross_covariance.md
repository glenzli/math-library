# 第三十七章　两个高斯端点之间，哪种配对偏离参考过程最少

一簇粒子从一个椭圆形分布出发，要求在一段时间后呈现另一个椭圆。若完全按给定的布朗扩散走，末端可能不满足要求。直接把每个起点配到最近的终点，会尽量省位移，却未必保留参考过程的随机性。本章用相对熵给这两种要求记账，并在一般正定协方差下把最优端点配对算成闭式。这个配对是下一章生成整条路径所需的全部端点信息。

## 37.1 端点参考测度的两个尺度

在单位时间内，参考过程的起点 $X$ 服从 $\mathcal N(m_0,A)$，终点由 $Y=X+\sqrt{\varepsilon}\,G$ 产生，其中 $G\sim\mathcal N(0,I_d)$ 与 $X$ 独立，扩散方差率 $\varepsilon>0$。规定的终点边际为 $\mathcal N(m_1,B)$，$A,B$ 都是对称正定矩阵。参考端点联合律记作 $r$，寻求所有具有这两个规定边际的联合律 $\pi$ 中，使 $D(\pi\Vert r)$ 最小者。这个问题是[第三十六章](36_two_marginal_entropy_bridge_and_alternating_scaling.md)的连续端点版本；这里还不需要求中间路径。

写端点交叉协方差
$$
C=\mathbb E_\pi[(X-m_0)(Y-m_1)^{\mathsf T}],\qquad
\Gamma(C)=\begin{pmatrix}A&C\\ C^{\mathsf T}&B\end{pmatrix}.
$$
所有高斯边际都固定了二阶矩，因而有限的 $D(\pi\Vert r)$ 要求联合律有密度，从而 $\Gamma(C)$ 正定。若不正定，存在一个非零线性组合几乎处处等于常数，联合律会落在 Lebesgue 零测的超平面内，不可能绝对连续于参考高斯。

## 37.2 为什么可以只找高斯配对

**命题 37.1（同矩的高斯替换）。** 若 $D(\pi\Vert r)<\infty$，令 $G_C$ 为具有同均值和联合协方差 $\Gamma(C)$ 的高斯律，则其两边际符合限制，而且
$$
D(\pi\Vert r)=D(\pi\Vert G_C)+D(G_C\Vert r).
$$

**证明。** 由于两个参考律 $G_C,r$ 都是非退化高斯，两者密度的对数比例是至多二次的多项式。它在 $\pi$ 和 $G_C$ 下的期望只用到相同的一阶和二阶矩，因而都等于 $D(G_C\Vert r)$。把 $\log(d\pi/dr)$ 分解为 $\log(d\pi/dG_C)+\log(dG_C/dr)$ 得出等式。两边际的均值和协方差固定，而边际本来就是高斯，所以 $G_C$ 也满足原来的两个边际限制。$\square$

对高斯配对，$X$ 自身的参考边际已固定；剩下的参考负对数密度只通过 $\mathbb E\|Y-X\|^2/(2\varepsilon)$ 依赖 $C$。后者展开时，可变部分恰为 $-\operatorname{tr} C/\varepsilon$。联合高斯的负熵可变部分为 $-\frac12\log\det\Gamma(C)$。因此只需求
$$
\min_{\Gamma(C)\succ0}\left\{-\frac{\operatorname{tr}C}{\varepsilon}
-\frac12\log\det\Gamma(C)\right\}.
$$
第一项希望端点方向同向运动，第二项阻止联合协方差奇异。均值差只通过固定的 $\|m_1-m_0\|^2/(2\varepsilon)$ 出现，不参与这个矩阵优化。

## 37.3 奇异值逐项给出端点相关强度

用 $K=A^{-1/2} C B^{-1/2}$ 表示归一后的交叉协方差。Schur 补表明可行域为 $\|K\|_{\mathrm{op}}<1$；并且 $\det\Gamma(C)=\det A\det B\det(I-K^{\mathsf T}K)$。取奇异值分解
$$
B^{1/2}A^{1/2}=V\operatorname{diag}(s_i)U^{\mathsf T},\qquad s_i>0.
$$

**定理 37.2（高斯桥的唯一端点律）。** 最优联合律是高斯，其交叉协方差为
$$
C_\varepsilon=A^{1/2}U\operatorname{diag}(\kappa_i)V^{\mathsf T}B^{1/2},\qquad
\kappa_i=\frac{2s_i}{\varepsilon+\sqrt{\varepsilon^2+4s_i^2}}\in(0,1).
$$

**证明。** 在正定块协方差的凸域上，$-\log\det\Gamma(C)$ 严格凸。沿非零的对称矩阵方向 $D$ 的二阶导数是 $\operatorname{tr}[(\Gamma^{-1/2}D\Gamma^{-1/2})^2]>0$，而 $C$ 的任何非零改变都给非零的块方向。换成 $K$ 后，一阶驻点方程由对数行列式和迹的微分给出
$$
K(I-K^{\mathsf T}K)^{-1}=\frac{A^{1/2}B^{1/2}}{\varepsilon}.
$$
代入 $K=U\operatorname{diag}(\kappa_i)V^{\mathsf T}$，方程化为 $\kappa_i/(1-\kappa_i^2)=s_i/\varepsilon$，其在 $(0,1)$ 中的唯一解为所给值。构造的驻点在域内，严格凸性使它是唯一极小点。再用命题 37.1，比这一高斯律拥有相同矩的任何非高斯律都多付相对熵，故原联合律也唯一。$\square$

$a,b>0$ 为标量端点方差时，将 $s=\sqrt{ab}$ 代入得交叉协方差
$$
c_\varepsilon=\frac{\sqrt{\varepsilon^2+4ab}-\varepsilon}{2},\qquad
ab-c_\varepsilon^2=\varepsilon c_\varepsilon.
$$
例如起终点方差分别为 $1,4$，扩散方差率为 $2$，就有 $c_\varepsilon=\sqrt5-1$。独立配对的交叉协方差为零，却不是这个问题的解；完全同向的确定性配对达到 $c=\sqrt{ab}$，但它使联合协方差奇异，在任何正扩散率下都付无限相对熵。

延伸阅读：Janati、Muzellec、Peyré 与 Cuturi 的[高斯熵输运闭式解](https://arxiv.org/abs/2006.02572)同时处理边际带惩罚的情形；本章仅考虑两边际严格指定的正定高斯情形。

## 37.4 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 取标量 $a=1,b=4,\varepsilon=2$。求最优交叉协方差和两个端点的相关系数，判断相关系数在零和一之间的什么位置。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 标量最优端点律的协方差为 $\begin{pmatrix}a&c\\c&b\end{pmatrix}$。求 $Y\mid X$ 的方差，再直接求联合精度矩阵的非对角元，验证它为 $-1/\varepsilon$。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 两个端点协方差不变，只把终点均值从 $m_0$ 改成 $m_1$。最优交叉协方差是否改变？参考布朗扩散的端点相对熵最优值相应改变多少？

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 若指定的终点均值为 $m_0$、协方差为 $A+\varepsilon I$，证明最优配对就是原参考端点律。对角化 $A$ 后，用定理 37.2 再核对每个坐标的交叉协方差。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** $A=\operatorname{diag}(4,1)$、$B=\operatorname{diag}(1,9)$，$\varepsilon=2$。求最优交叉协方差矩阵；不能直接把两端的方差平均后用一个标量相关系数，原因是什么？

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
