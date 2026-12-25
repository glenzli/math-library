# 第一百六十九章 给两个非交换正定变量选出共同尺度

正交象限的原始–对偶方法可以把两个变量的比值逐坐标开方。但在半正定锥中，两个正定矩阵一般不交换，直接将矩阵比值当成正数来开方会破坏对称性。我们需要一个正定矩阵来对两个变量做方向相反的合同变换：变换之后，当前两个正定矩阵恰好相同。这个共同尺度使互补校正可以用一个有强单调下界的线性算子求解，并且不必要求当前两个原矩阵已经交换。

## 169.1 一个唯一的正定合同缩放

设 $X,Y\in\mathbb S^n$（$n\ge1$）均严格正定。所有矩阵范数与内积均沿用 Frobenius 口径，除非另行注明。求 $W\succ0$ 满足

$$
WYW=X.
$$

**命题（正定的原始–对偶缩放）。** 该矩阵唯一存在，并且为

$$
W=X^{1/2}(X^{1/2}YX^{1/2})^{-1/2}X^{1/2}.
$$

**证明。** 令 $C=X^{1/2}YX^{1/2}\succ0$，写 $W=X^{1/2}S X^{1/2}$。所求方程等价于 $SCS=I$，且 $W\succ0$ 当且仅当 $S\succ0$。若此式成立，由 $S$ 可逆得 $C=S^{-2}$，所以 $S^{-1}$ 是 $C$ 的唯一正定平方根，$S=C^{-1/2}$。反过来该正定 $S$ 代入确实满足方程，因此存在性与唯一性均已验证。证毕。

记 $R=W^{1/2}$，用 $R^{-1}XR^{-1}$ 缩放原变量，以 $RYR$ 缩放补变量。由方程 $WYW=X$，有

$$
D=R^{-1}XR^{-1}=RYR\succ0 .
$$

这里 $D$ 是普通 $n\times n$ 正定矩阵，不是上一章矩阵空间上的导数算子。这样的缩放常称为 Nesterov–Todd 缩放。并且 $D^2=R^{-1}XYR$，与 $XY$ 相似；矩阵 $X^{1/2}YX^{1/2}$ 也与 $XY$ 相似，因为等于 $X^{-1/2}(XY)X^{1/2}$。前后两个对称矩阵 $D^2,X^{1/2}YX^{1/2}$ 均正定而同谱，所以对任意实 $t$，

$$
\|D^2-tI\|_F=\|X^{1/2}YX^{1/2}-tI\|_F.
$$

该等式允许在公共尺度下衡量互补误差，而不必固执地对一般不对称的 $XY-tI$ 取 Frobenius 范数。

## 169.2 两个方向相反缩放仍保存内积

对任意对称方向 $U,V$，分别令 $\widehat U=R^{-1}U R^{-1}$、$\widehat V=R V R$，则

$$
\langle\widehat U,\widehat V\rangle
=\operatorname{tr}(R^{-1}U R^{-1} R V R)
=\operatorname{tr}(UV).
$$

这是后续强单调估计真正需要的性质，而非要求两个方向在原范数中缩放同样多。

例如取

$$
R=\begin{pmatrix}2&1\\1&2\end{pmatrix},\quad
W=R^2=\begin{pmatrix}5&4\\4&5\end{pmatrix},\quad
D=\operatorname{diag}(1,2).
$$

构造 $X=R D R=\begin{pmatrix}6&6\\6&9\end{pmatrix}$、$Y=R^{-1}D R^{-1}=\frac19\begin{pmatrix}6&-6\\-6&9\end{pmatrix}$，两者均由正定合同得到，所以严格正。此时 $XY=\begin{pmatrix}0&2\\-2&5\end{pmatrix}$，显然不对称；它的特征值却是1、4（特征多项式为 $\lambda^2-5\lambda+4$），与 $D^2$ 一致。这说明正定缩放的目标是通过相反合同建立公共变量，而不是找一个同时正交对角化 $X,Y$ 的基。

## 169.3 冻结公共尺度后的互补方向

在 Frobenius 空间设 $F(X)=\mathcal A X+b$，其中 $\mathcal A$ 是实线性算子，满足 $\langle H,\mathcal A H\rangle\ge m\|H\|_F^2$、$\|\mathcal A\|_{\mathrm{op}}\le L$、$0<m\le L$；给定参数 $\beta\in\mathbb S^n$。取当前正定变量 $X,Y$，平衡残差为 $r_d=F(X)-\beta-Y$。对目标乘积 $t'>0$，我们要求仿射平衡在线性校正后消去，即 $V=\mathcal A U+r_d$。

互补部分以当前 $W,R,D$ 为固定尺度，在公共变量上对称化。记 $H\circ K=(HK+KH)/2$ 为矩阵的对称乘积，规定线性方程为

$$
D\circ(\widehat U+\widehat V)=t'I-D^2.
$$

这可理解为在第169.1节的冻结尺度内，对更新后的两个矩阵的对称乘积做一次 Newton 校正。若 $D$ 在正交基中对角化为 $\operatorname{diag}(d_i)$、$d_i>0$，左边算子将每个元素乘 $(d_i+d_j)/2>0$，所以唯一解为

$$
\widehat U+\widehat V=t'D^{-1}-D .
$$

乘回 $R$，用 $D=RYR=R^{-1}XR^{-1}$，得到 $U+W V W=t'Y^{-1}-X$。再由 $X=WYW$ 两边乘 $W^{-1}$，得

$$
V+W^{-1} U W^{-1}=t'X^{-1}-Y.
$$

故原变量方向由方程

$$
(\mathcal A+\mathcal T_W)U=t'X^{-1}-Y-r_d,\qquad
\mathcal T_W(U)=W^{-1}U W^{-1},
$$

唯一确定，随后 $V=\mathcal A U+r_d$。算子 $\mathcal T_W$ 自伴正定，因为 $\langle U,\mathcal T_W(U)\rangle=\|W^{-1/2}UW^{-1/2}\|_F^2$。因此整个线性系统具有强单调下界 $m$ 且逆范数至多 $1/m$，与向量场是否对称无关。这也适用于当前 $X,Y$ 尚未满足正乘积的情况。

求得方向并不自动保证完整步后正定，且本章明确冻结了 $W$，并未声称对随 $X,Y$ 变化的缩放函数全量求导。下一章将用这一具体方向来建立完整步的内邻域保护。

## 习题

<div data-mb-exercise="ch169-ex01">

若 $X,Y$ 共用一组正交特征基且特征值 $x_i,y_i>0$，分别写出 $W,D$ 的特征值。对沿同一基对角的方向 $U,V$，核对缩放方向的各坐标恰为第159章的标度。

</div>

<div data-mb-exercise="ch169-ex02">

在第169.2节的非交换算例中，直接计算 $WYW$ 与 $XY$ 的特征多项式。给出目标 $t=2$ 时 $\|X^{1/2}YX^{1/2}-tI\|_F$ 的值，不需要显式计算 $X^{1/2}$。

</div>

<div data-mb-exercise="ch169-ex03">

证明对任何正定 $X,Y$ 与任意对称方向 $U,V$，该缩放保存 $\langle U,V\rangle$；如果 $r_d=0,V=\mathcal A U$，说明保存的是一个非负内积，并证明 $\|\widehat U\|_F^2+\|\widehat V\|_F^2\le\|\widehat U+\widehat V\|_F^2$。

</div>

<div data-mb-exercise="ch169-ex04">

令 $\mathcal L_X(U)=(XU+UX)/2$；取 $X=\operatorname{diag}(1,2),Y=\begin{pmatrix}2&1\\1&2\end{pmatrix}$。在 $\mathbb S^2$ 的 Frobenius 正交基 $E_{11},E_{22},(E_{12}+E_{21})/\sqrt2$ 中写出 $\mathcal L_X,\mathcal L_Y$ 的矩阵，证明 $\mathcal L_X^{-1}\mathcal L_Y$ 不一定自伴。解释为何不能把未缩放对称乘积方程的消元项直接当成自伴正定的障碍导数。

</div>

<div data-mb-exercise="ch169-ex05">

若当前已精确满足 $XY=tI$、$X,Y\succ0,t>0$，证明 $W=X/\sqrt t$、$D=\sqrt t I$。此时消元算子中的 $\mathcal T_W$ 恰好化成第168章的哪一个算子？若平衡残差为零且新目标仍是 $t$，求方向。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十九章)
