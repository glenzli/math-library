# 第三十八章　Clifford 理论：限制到正规子群后，哪些表示一起出现

考虑有限群的不可约复表示向正规子群的限制。正三角形的旋转子群具有两个非平凡一维表示，它们在旋转生成元处分别取值 $\omega$ 与 $\omega^{-1}$（$\omega$ 为非平凡三次单位根），两个类型在反射共轭下互换。Clifford 理论证明限制中的非零同型分量构成一个共轭轨道，各不可约类型具有相等重数，并通过惯性群建立诱导对应。

## 38.1　同型块和共轭轨道

本章在 $\mathbb C$ 上讨论有限群 $G$ 的有限维表示。设 $H\trianglelefteq G$。若 $W$ 是 $H$-表示，对 $g\in G$ 定义 ${}^{g}{W}$ 的作用为 $h\cdot w=\rho_W(g^{-1}hg)w$；由正规性，共轭元素仍属于 $H$。该构造在表示同构类上给出左作用：
$$
{}^{g}{({}^{k}{W})}\cong{}^{gk}{W}.
$$
对 $g\in H$，$\rho_W(g)$ 给出共轭表示与原表示之间的同构，因此 $H$ 的每个元素固定所有同构类。

对 $G$-表示 $V$ 和不可约 $H$-表示 $W$，记 $V_W$ 为 $V$ 中全部与 $W$ 同构的 $H$-子模之和，称为 **$W$-同型分量**。由 Maschke 定理取限制表示的不可约直和分解。将任一 $H$-等变映射 $f:W\to V$ 与不同构不可约分量上的等变投影复合，由 Schur 引理知所得为零映射。每个与 $W$ 同构的子模均为某个这样的 $f$ 的像，故 $V_W$ 包含于该分解中全部 $W$ 型分量的直和；反向包含由定义成立。由此同型分量不依赖分解选择，且
$$
\operatorname{Res}_H^G V=\bigoplus_{[W]\in\operatorname{Irr}(H)}V_W,
\qquad
V_W\cong W^{\oplus e_W},\quad e_W=\dim_{\mathbb C}\operatorname{Hom}_H(W,V).
\tag{38.1}
$$

**定理 38.1（Clifford 轨道和等重性）。** 若 $V$ 是不可约 $G$-表示，其非零同型分量构成一个 $G$-轨道，且相应的 $e_W$ 相等。任取满足 $V_W\ne 0$ 的不可约 $H$-表示 $W$，令
$$
I=I_G(W)=\{g\in G:{}^{g}{W}\cong W\},
$$
则 $H\le I\le G$，并且取 $G/I$ 的一组左陪集代表 $T$ 后，
$$
\operatorname{Res}_H^G V\cong\bigoplus_{t\in T}({}^{t}{W})^{\oplus e_W},
\qquad
\dim V=[G:I]\,e_W\dim W.
\tag{38.2}
$$
$I$ 称为 $W$ 的**惯性群**。

**证明。** 若 $U$ 是 $W$ 型 $H$-子模，对 $u\in U$ 有 $h(gu)=g(g^{-1}hg)u$，所以 $gU$ 是 ${}^{g}{W}$ 型。由 $g$ 和 $g^{-1}$ 分别作用，得到 $gV_W=V_{{}^{g}{W}}$。各同型分量通过可逆线性映射互相映射，同一轨道各块同维，且共轭不改变 $\dim W$，故重数相等。各轨道上同型分量的直和在 $G$ 下不变；由 $V$ 不可约，只能有一个非零轨道。左陪集 $tI$ 与出现的同构类一一对应，即得所述分解及维数公式。$\square$

## 38.2　固定一块，再诱导回去

**定理 38.2（惯性群对应）。** 固定一个不可约 $H$-表示 $W$，令 $I=I_G(W)$。诱导在以下两类表示的同构类之间给出双射：

- 限制到 $H$ 时含有 $W$ 的不可约 $I$-表示 $L$；
- 限制到 $H$ 时含有 $W$ 的不可约 $G$-表示 $V$。

逆对应为 $V\mapsto V_W$，其中同型分量继承原 $G$-表示在惯性群 $I$ 上的作用。它限制到 $H$ 后为若干份 $W$ 的直和，但各副本未必由 $I$ 分别保持，尤其不能预先假设 $W$ 可扩张为 $I$-表示。

**证明。** 取含单位元的左陪集代表集 $T$。对于右侧的 $V$，同型分量 $L=V_W$ 由 $I$ 保持。若 $0\ne L'\subseteq L$ 是 $I$-子模，则 $\bigoplus_{t\in T}tL'$ 是 $G$-子模：将 $gt$ 唯一写成 $t'i$（$t'\in T,\ i\in I$），则 $g(tL')=t'iL'=t'L'$。各项处于互异同型分量；若 $L'$ 为真子模，其直和维数严格小于 $\dim V$，与不可约性矛盾。因此 $L$ 不可约。映射 $\mathbb C[G]\otimes_{\mathbb C[I]}L\to V$，$g\otimes v\mapsto gv$，保持平衡关系且为等变映射，并在各 $t\otimes L$ 上为到相应同型分量的同构，故整体为同构。

反之，定理38.1应用于 $H\trianglelefteq I$ 表明左侧任一 $L$ 的限制为若干份 $W$ 的直和，因为 $W$ 在 $I$ 下的轨道只有自身。令 $V=\operatorname{Ind}_I^G L$。由 $h(t\otimes v)=t\otimes (t^{-1}ht)v$ 知各 $t\otimes L$ 对应于以 $t$ 共轭 $W$ 所得的同型分量，其类型两两不同。若 $U$ 为非零 $G$-子模，限制到 $H$ 并作不可约分解，其中任何不可约分量都属于某个同型分量，故 $U\cap(t\otimes L)\ne0$ 对某个 $t\in T$ 成立。施加 $t^{-1}$ 得 $U\cap(1\otimes L)\ne0$，这是一非零 $I$-子模；由 $L$ 不可约，它等于 $1\otimes L$。再施加全体陪集代表元，得到 $U=V$。所得 $V$ 的 $W$-同型分量恰为 $1\otimes L$，结合正向同构，两构造在同构类上互逆。$\square$

由同型分量的置换可得到特征标消失的充分条件：若 $g$ 不属于任何 $tIt^{-1}$，则它不保持任何同型分量，在对应分块矩阵的对角块均为零，故 $\chi_V(g)=0$。逆命题不一定成立，因为被保持的同型分量上的迹也可能互相抵消。

## 38.3　重数平方和与看得见的例子

**推论 38.3。** 固定不可约 $H$-表示 $W$ 并令 $I=I_G(W)$。记限制中含 $W$ 的全部互不同构不可约 $I$-表示为 $L_\alpha$，设 $\operatorname{Res}_H^I L_\alpha\cong W^{\oplus e_\alpha}$，其中 $e_\alpha$ 为正整数，则
$$
\operatorname{Ind}_H^G W\cong
\bigoplus_\alpha(\operatorname{Ind}_I^G L_\alpha)^{\oplus e_\alpha},
\qquad
\sum_\alpha e_\alpha^2=[I:H].
\tag{38.3}
$$

**证明。** 由 Frobenius 互反及完全可约性，不可约 $G$-表示在 $\operatorname{Ind}_H^G W$ 中的重数等于 $W$ 在其限制中的重数。定理38.2列出恰有正重数的全部互异同构类型 $\operatorname{Ind}_I^G L_\alpha$，相应重数为 $e_\alpha$。比较所列分解两端维数，左端为 $[G:H]\dim W$，右端为 $[G:I]\dim W\sum_\alpha e_\alpha^2$；除以非零数 $[G:I]\dim W$，得到平方和公式。$\square$

**例 38.4（不变类型未必可以扩张）。** 取四元数群 $Q_8=\{\pm1,\pm i,\pm j,\pm k\}$，$H=\{1,-1\}$，$W$ 为 $-1$ 作用为 $-1$ 的一维表示。$H$ 在中心，故 $I=Q_8$。然而 $W$ 不能扩张成 $Q_8$ 的一维表示：交换子 $iji^{-1}j^{-1}=-1$，而任意一维表示将交换子映至 $1$。考虑二维矩阵表示
$$
i\longmapsto\begin{pmatrix}\mathrm i&0\\0&-\mathrm i\end{pmatrix},
\qquad
j\longmapsto\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
两矩阵平方均为 $-1$ 倍单位矩阵，且反交换，满足四元数群的关系。第二矩阵交换第一矩阵的两条特征线，故所得表示不可约。该表示限制到 $H$ 后是 $W\oplus W$。重数平方和为 $[Q_8:H]=4=2^2$，所以不存在同轨道类型的其他全群不可约表示。下一章证明当惯性群商为循环群时，限制中的重数均为一。

## 习题

<div data-mb-exercise="ch38-ex01">

设 $H\le Z(G)$。证明每个不可约 $G$-表示 $V$ 在 $H$ 上均为某一线性特征标的 $\dim V$ 重直和，并对给定中心特征标求所有相应表示的 $\dim V$ 的平方和。

</div>

<div data-mb-exercise="ch38-ex02">

取 $G=S_3$、$H=A_3$，令 $W((123))=\omega$ 为非平凡三次单位根。求 $I_G(W)$、对应不可约 $G$-表示的维数，以及该表示在单位元、对换和三轮换上的特征标值。

</div>

<div data-mb-exercise="ch38-ex03">

在 $A_4$ 中取正规四元群 $H$（单位元与三个双对换）。证明 $H$ 的三个非平凡线性特征标在 $A_4$ 下构成一个轨道，且对应一个三维不可约表示。求它在双对换及三轮换上的迹。

</div>

<div data-mb-exercise="ch38-ex04">

令 $H=C_3^2$，令 $G=H\rtimes\langle s\rangle$，其中 $s^2=1$ 且 $s$ 交换两坐标。取非平凡三次单位根 $\omega$，用 $\chi_{a,b}(x,y)=\omega^{ax+by}$（$a,b,x,y\in\mathbb Z/3\mathbb Z$）枚举全部不可约 $G$-表示的维数与数目；对于惯性群为 $G$ 的类型，直接写出其全部扩张。

</div>

<div data-mb-exercise="ch38-ex05">

若 $[I_G(W):H]=3$，证明恰有三个不可约 $G$-表示的限制含有 $W$，且相应重数均为一。再取例 38.4 的 $Q_8$，写出 $\operatorname{Ind}_H^{Q_8}W$ 的特征标在中心及其补集的值，并给出诱导表示的不可约分解。

</div>
