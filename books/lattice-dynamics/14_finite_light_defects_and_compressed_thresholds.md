# 第十四章　一簇轻质量，怎样数出谱带上方的振动

一颗轻质量一定能在二维方格的谱带上方留住一支振动；第二颗会多给一个候选通道，却可能因为反号抵消而留不住第二支。放入一簇位置与减重量都不同的缺陷后，不再有天然的左右对称与反对称来分类。不过方格带边的发散仍只有一种共同形状：远看不分得清缺陷的相对位置，只认得它们的总振幅。本章把发散部分从有限维矩阵里单独拿出来，证明其余通道要逐个和一个有限阈值比较。

## 14.1 缺陷处的有限维方程

沿用[第十二章](12_square_lattice_single_light_mass_and_band_edge.md)的格点 Laplace 算子 $T$、符号 $t(q)=4-2\cos q_1-2\cos q_2$、Fourier 平均 $d\bar q=(2\pi)^{-2}dq$，以及交错坐标 $v$。取互不相同的缺陷位置 $d_1,\ldots,d_m\in\mathbb Z^2$，减重比例为 $0<\epsilon_j<1$。设 $\lambda=8+\delta>8$，$G_\delta=(T+\delta)^{-1}\delta_0$ 为无缺陷带外响应。定义
$$
E=\operatorname{diag}(\epsilon_1,\ldots,\epsilon_m),\qquad
B(\lambda)_{ij}=\lambda\sqrt{\epsilon_i\epsilon_j}\,G_\delta(d_i-d_j).
$$

**命题 14.1（化约及严格单调）。** $\lambda>8$ 是带上本征值当且仅当 $B(\lambda)$ 有特征值 $1$，对应两侧的重数相同。$B(\lambda)$ 的所有按大小排序的特征值都连续且严格递减，并在 $\lambda\to\infty$ 时趋于 $E$ 的相应排序特征值。

**证明。** 本征方程为 $(T+\delta)v=\lambda\sum_j\epsilon_jv(d_j)\delta_{d_j}$。施加逆算子并取各点的值，令 $a_j=\sqrt{\epsilon_j}v(d_j)$，得到 $a=B(\lambda)a$。若 $a=0$，逆算子公式强制 $v=0$；反过来从任意满足有限维方程的 $a$，用原逆算子公式恢复 $v$，其缺陷读数正好是所给的 $a$，并且 $v\in\ell^2$。这是本征空间的线性一一对应；正质量矩阵及其平方根都具有有界逆，以质量矩阵平方根换元可将广义本征问题化为有界自伴算子的本征问题。

对任意 $a\ne0$，有二次型
$$
a^*B(\lambda)a
=\int\frac{\lambda}{\lambda-(8-t(q))}
    \left|\sum_j\sqrt{\epsilon_j}\,a_j e^{-i q\cdot d_j}\right|^2d\bar q .
$$
非零系数的三角多项式平方积分为 $\sum_j\epsilon_j|a_j|^2>0$。分式在几乎每处随 $\lambda$ 严格减小，只有 $8-t(q)=0$ 的零测点例外，因此两不同参数的矩阵差严格正定。用有限维极小极大表征，排序特征值严格递减。连续性可由带外紧区间上的积分支配与矩阵特征值连续性得到。高频时分式一致趋一，正交性给极限 $E$；其特征值都小于一。

## 14.2 带顶只有一个发散方向

记
$$
D(d)=\int \frac{1-\cos(q\cdot d)}{t(q)}\,d\bar q .
$$
分子在原点至多是二阶小量，而 $t(q)$ 在那里与 $|q|^2$ 同阶，所以积分有限。令 $u=(\sqrt{\epsilon_1},\ldots,\sqrt{\epsilon_m})^\mathsf T$，记 $P_\perp$ 是到 $u^\perp$ 的正交投影，定义对称矩阵
$$
C_{ij}=-8\sqrt{\epsilon_i\epsilon_j}\,D(d_i-d_j).
$$

**定理 14.2（任意有限缺陷簇的模式数）。** 带上模态的总重数为
$$
1+\#\bigl\{\mu>1:\ \mu\text{ 是压缩矩阵的特征值}\bigr\},
$$
其中压缩矩阵为 $P_\perp C P_\perp$ 限制到 $u^\perp$，特征值按重数计。若压缩特征值恰等于 $1$，不算成已经进入 $\lambda>8$ 的模式；这个计数亦不自动判断 $\lambda=8$ 能否有平方可和本征态。

**证明。** 因 $G_\delta$ 对位移取反不变，
$$
G_\delta(d)-G_\delta(0)=-\int\frac{1-\cos(q\cdot d)}{\delta+t(q)}d\bar q
\longrightarrow -D(d)
$$
由支配收敛成立。故 $B(\lambda)=\lambda G_\delta(0)uu^\mathsf T+C_\delta$，其中 $C_\delta\to C$。第十二章已证 $G_\delta(0)\to\infty$。在 $\mathbb C u\oplus u^\perp$ 分解下，第一块的对角系数趋于无穷，其余块一致有界。极小极大原理给最大特征值趋于无穷，其余特征值有界。对任一趋于带顶的参数列，取这些有界特征值及相应正交单位向量的共同收敛子列。由本征方程的第一分量，它们沿 $u$ 的分量趋于零；投影到 $u^\perp$ 再取极限，得到压缩矩阵的 $m-1$ 个正交本征向量。因此完整排序极限就是压缩谱，不依赖所选子列。最后每条排序特征值曲线由命题 14.1 连续严格减小到小于一的值，恰在带边极限严格大于一时过一次 $1$。若多条曲线同处一个交点，按有限维本征空间的重数加计。

格点 Green 函数还有精确的特殊函数表示；本章所需的差分极限只用 Fourier 低频估计，可与 [Guttmann 的格点 Green 函数研究](https://arxiv.org/abs/1004.1435) 对照。

## 习题

<div data-mb-exercise="ch14-ex01">

**习题 14.1。** 只有一处轻点时，说明定理 14.2 为什么回到第十二章的恰一支结论，并从有限维方程写出其标量匹配式。

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2。** 两个缺陷位置为 $0,d$，减重比例分别为 $\epsilon_1,\epsilon_2$。求唯一压缩特征值；相邻等减重时核对与第十三章一致。

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3。** 三个等减重位置为 $0,(1,0),(0,1)$，记 $d_{\rm e}=D((1,0))$、$d_{\rm diag}=D((1,1))$。求两个压缩特征值，用 $d_{\rm e},d_{\rm diag}$ 表示即可。

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4。** 在 $\lambda=8$，若右边是任意有限源 $\sum_j b_j\delta_{d_j}$，证明方程 $Tv=\sum_j b_j\delta_{d_j}$ 有 $\ell^2$ 解，当且仅当 $\sum_j b_j=0$ 与 $\sum_j b_j d_j=0$。说明这为什么不是缺陷阈值本征态的全部条件。

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5。** 写 $\epsilon_j=\sigma w_j$，固定 $w_j>0$，只让 $\sigma>0$ 改变且 $\sigma w_j<1$。证明每条已经出现的带上根随 $\sigma$ 增大而严格向上移动，模态总数不会减少。

</div>
