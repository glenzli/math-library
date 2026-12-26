# 第一章　对齐两组标志点以后，怎样量它们的形状差

在两张图上给三角形的三个角逐个编号。第二张图可能整体平移、放大和转动，对应的角却没有变。要比较三角形的形状，可以先把两组三个点各自移到中心，再缩放到共同的大小。余下的工作是寻找让对应标志点靠得最近的旋转。若图像经过镜像，是否允许反射会改变这一步的答案。

## 1.1　用中心化的单位矩阵表示点集

令 $n\ge2,d\ge2$。矩阵 $X\in\mathbb R^{n\times d}$ 的第 $i$ 行是标号为 $i$ 的标志点坐标。比较两组点时，相同行号彼此对应，行号不重新排列。记 $\mathbf1$ 为 $n$ 维全一列向量，

$$
H=I_n-\mathbf1\mathbf1^{\mathsf T}/n,\qquad
\langle U,V\rangle=\operatorname{tr}(U^{\mathsf T}V),\qquad
\|U\|_F^2=\langle U,U\rangle .
$$

$HX$ 将每行减去标志点的平均位置，$\|HX\|_F^2$ 是各点到平均位置的平方距离之和。若 $HX\ne0$，定义

$$
Z(X)=HX/\|HX\|_F .
$$

各点完全重合时 $HX=0$，无法借此除去尺度；以下只使用非重合的配置。中心化的单位矩阵 $Z$ 落在集合 $\mathcal S=\{Z:\mathbf1^{\mathsf T}Z=0,\ \|Z\|_F=1\}$ 中，称为**预形状**。中心化和单位化分别处理平移与正比例尺度；于是对 $s>0$、行向量 $b^{\mathsf T}$ 及正交矩阵 $R$，直接代入给

$$
Z(sXR+\mathbf1 b^{\mathsf T})=Z(X)R.
$$

本册把只相差一个保向旋转的 $Z$ 看成同一形状，写成 $[Z]=\{ZR:R\in SO(d)\}$，其中 $SO(d)=\{R:R^{\mathsf T}R=I_d,\ \det R=1\}$。因此两组非重合配置具有同一形状，当且仅当它们相差平移、正比例缩放与保向旋转。必要性见上式；反过来若 $Z(Y)=Z(X)R$，取 $s=\|HY\|_F/\|HX\|_F$，则 $H(Y-sXR)=0$，余项各行相同，给出平移。

## 1.2　在形状之间量距离

**定义 1.1（保向弦距离）。** 对两个形状选代表 $Z,W\in\mathcal S$，令

$$
d_{\rm P}([Z],[W])=\min_{R\in SO(d)}\|Z-WR\|_F.
\tag{1.1}
$$

它比较的是中心化单位代表间的欧氏弦长。由于 $SO(d)$ 是有界闭集，最小值能够取到。若把代表改成 $ZA$、$WB$，其中 $A,B\in SO(d)$，右乘 $A^{\mathsf T}$ 保持 Frobenius 范数，候选旋转由 $R$ 改成 $BRA^{\mathsf T}$，仍遍历整个群。因此距离只取决于形状类。

**命题 1.2（度量性质）。** 式（1.1）给出形状类上的度量。

**证明。** 非负性来自范数，最小值为零当且仅当存在 $R$ 使 $Z=WR$，也就是同一形状。右乘 $R^{\mathsf T}$ 保持范数，并且转置交换群中旋转及其逆，故距离对称。再取第三个预形状 $V$。若 $R$ 把 $W$ 最优地对齐到 $Z$，而 $S$ 把 $V$ 最优地对齐到 $W$，则 $SR$ 是从 $V$ 到 $Z$ 的一个候选旋转，并且

$$
\|Z-VSR\|_F
\le\|Z-WR\|_F+\|(W-VS)R\|_F
=d_{\rm P}([Z],[W])+d_{\rm P}([W],[V]).
$$

对从 $V$ 到 $Z$ 的旋转再取最小，得到三角不等式。

## 1.3　奇异值分解怎样选出正确旋转

单位化之后，有 $\|Z-WR\|_F^2=2-2\operatorname{tr}(A^{\mathsf T}R)$，其中 $A=W^{\mathsf T}Z$。设 $A=U\Sigma V^{\mathsf T}$ 为奇异值分解，$\sigma_1\ge\cdots\ge\sigma_d\ge0$ 为 $\Sigma$ 的对角元，令 $s=\det(UV^{\mathsf T})$。

**定理 1.3（保向 Procrustes 对齐）。** 取

$$
R_*=U\operatorname{diag}(1,\ldots,1,s)V^{\mathsf T}.
$$

则 $R_*\in SO(d)$ 且达到（1.1）。最大内积为

$$
c(Z,W)=\sum_{j=1}^{d-1}\sigma_j+s\sigma_d,\qquad
d_{\rm P}^2=2-2c(Z,W).
\tag{1.2}
$$

**证明。** 令 $Q=U^{\mathsf T}RV$，则 $Q$ 是正交矩阵，$\det Q=s$，目标变成 $\operatorname{tr}(\Sigma Q)=\sum_j\sigma_j Q_{jj}$。反过来，每个这样的 $Q$ 都对应一个 $R\in SO(d)$。每个 $Q_{jj}\le1$，所以若 $s=1$，取 $Q=I_d$ 即达到 $\sum_j\sigma_j$。

若 $s=-1$，实正交矩阵的非实特征值共轭配对，各对的积为一；实特征值只能为 $-1$ 或 $1$。因此至少有一个特征值为 $-1$，其余特征值的实部至多为一，故 $\operatorname{tr}Q\le d-2$。于是

$$
\sum_j\sigma_j-\operatorname{tr}(\Sigma Q)
=\sum_j \sigma_j(1-Q_{jj})
\ge\sigma_d(d-\operatorname{tr}Q)
\ge2\sigma_d.
$$

取 $Q=\operatorname{diag}(1,\ldots,1,-1)$ 恰达到这个界。两种情形一起给出定理。

若允许全部正交变换，取 $Q=I_d$ 总能达到 $\sum_j\sigma_j$。在保向情形，当 $A$ 奇异时 $\sigma_d=0$，某组奇异向量的取向可能给不同的 $s$，但最优值不依赖该选择。因为 $d\ge2$ 且 $\sum_{j<d}\sigma_j\ge\sigma_d$，式（1.2）还给出 $c(Z,W)\ge0$。另一方面，$\langle Z,WR\rangle\le1$ 由 Cauchy–Schwarz 得到，所以 $0\le d_{\rm P}\le\sqrt2$。

**例题 1.4（保留编号的镜像三角形）。** 取三行 $(1,0),(-1/2,\sqrt3/2),(-1/2,-\sqrt3/2)$ 构成 $X$。三行和为零，$\|X\|_F^2=3$，且 $Z=X/\sqrt3$ 满足 $Z^{\mathsf T}Z=I_2/2$。设 $W=ZD$，其中 $D=\operatorname{diag}(1,-1)$ 是镜像变换。因为 $W^{\mathsf T}Z=D/2$，两个奇异值都为 $1/2$，行列式为负，故（1.2）给 $c(Z,W)=0$、$d_{\rm P}=\sqrt2$。若允许反射，用 $D$ 就能把 $W$ 完全对齐到 $Z$。这个区分依赖编号对应；重新置换标志点将是另一个比较问题。

## 习题

<div data-mb-exercise="shape-01-01">

**练习 1.1。** 令 $X$ 的三行是 $(0,0),(2,0),(0,2)$，$R_0=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，$Y=3XR_0+\mathbf1(4,-1)$。求 $HX$、$\|HX\|_F$ 及 $Z(Y)$ 与 $Z(X)$ 的关系，给出把两个预形状对齐的旋转。

</div>

<div data-mb-exercise="shape-01-02">

**练习 1.2。** 在 $d=3$ 时，假设 $W^{\mathsf T}Z$ 的奇异值为 $3/5,1/5,1/10$。分别对该矩阵行列式为正与为负两种情况求 $d_{\rm P}^2$。若允许反射，这两个答案会怎样变化？

</div>

<div data-mb-exercise="shape-01-03">

**练习 1.3。** 若预形状 $W$ 的列秩小于 $d$，证明它在所有正交矩阵下的轨道与在 $SO(d)$ 下的轨道相同。提示：对 $W$ 核中的单位向量 $u$，考虑 $J=I_d-2uu^{\mathsf T}$。

</div>

<div data-mb-exercise="shape-01-04">

**练习 1.4。** 令 $d=2,n=3$，$u=(1,-1,0)^{\mathsf T}/\sqrt2$、$v=(1,1,-2)^{\mathsf T}/\sqrt6$，且 $e_1=(1,0)^{\mathsf T}$。取 $Z=ue_1^{\mathsf T}$、$W=ve_1^{\mathsf T}$，检验它们是预形状，求 $d_{\rm P}$，判断有多少旋转能达到最优。

</div>

<div data-mb-exercise="shape-01-05">

**练习 1.5。** 两个预形状已经各自单位化，再容许对 $W$ 作非负倍缩放。求 $\min_{b\ge0,\,R\in SO(d)}\|Z-bWR\|_F^2$，用（1.2）中的 $c(Z,W)$ 表示。若只允许 $b>0$，在 $c(Z,W)=0$ 时会怎样？

</div>
