# 第一章　在每个正定矩阵处作点对称

对正实数来说，从一走到二和从一走到二分之一，可看作沿相反方向移动了同样的相对距离。取对数，这种相反关系便成为通常的正负号。对正定矩阵做类似的事时，若从单位阵出发，反演也会交换增长和缩小的方向。若基点已经是另一个矩阵，可以先用合同变换把它搬到单位阵。为使这一搬运保留长度，我们先构造一份与合同变换相容的内积，再把单位阵处的反演搬回各个基点。

## 1.1 先把单位阵处的内积搬出去

设 $\mathrm{Sym}(n)$ 是实对称 $n\times n$ 矩阵的向量空间，$\mathcal P_n$ 为其中的正定矩阵集。正定指每个非零 $x\in\mathbb R^n$ 都满足 $x^{\mathsf T}Px>0$。线段上保留这一严格不等式，所以 $\mathcal P_n$ 凸而连通。对固定的 $P$，其二次型在单位球上的最小值严格为正，故小扰动仍正定，$\mathcal P_n$ 是开集。于是 $T_P\mathcal P_n=\mathrm{Sym}(n)$。

由谱定理，$P=Q\operatorname{diag}(\lambda_i)Q^{\mathsf T}$，其中 $Q$ 正交且 $\lambda_i>0$。取平方根得到 $P^{1/2}=Q\operatorname{diag}(\sqrt{\lambda_i})Q^{\mathsf T}$。任何正定平方根都与 $P$ 交换，因而在每个 $\lambda_i$ 的特征空间上是平方等于 $\lambda_i I$ 的正定对称算子，只能是 $\sqrt{\lambda_i}I$。所以平方根唯一。

**命题 1.1（合同不变的迹度量）。** 对 $U,V\in T_P\mathcal P_n$，定义
$$
g_P(U,V)=\operatorname{tr}(P^{-1}UP^{-1}V).
$$
这是光滑黎曼度量。对任意可逆实矩阵 $A$，合同变换 $C_A(P)=APA^{\mathsf T}$ 是其等距映射。

**证明。** 逆矩阵在可逆矩阵上光滑，故度量光滑。由迹的循环性质，$g_P(U,V)$ 是 $P^{-1/2}UP^{-1/2}$ 与 $P^{-1/2}VP^{-1/2}$ 的 Frobenius 内积。这两个矩阵对称，故当 $U\ne0$ 时，$g_P(U,U)$ 是非零对称矩阵的各项平方和，为正。合同变换保持正定，且其逆为 $C_{A^{-1}}$。它的微分把 $U$ 送到 $AUA^{\mathsf T}$。又有 $(APA^{\mathsf T})^{-1}=A^{-\mathsf T}P^{-1}A^{-1}$，代入得
$$
g_{C_A(P)}(AUA^{\mathsf T},AVA^{\mathsf T})
=\operatorname{tr}(A^{-\mathsf T}P^{-1}UP^{-1}VA^{\mathsf T})
=g_P(U,V).
$$

## 1.2 哪些矩阵给出同一个基点

**命题 1.2（光滑齐性商）。** 合同作用将 $GL(n,\mathbb R)$ 传递地作用在 $\mathcal P_n$ 上，单位阵 $I$ 的稳定子为 $O(n)$。映射 $A\mapsto AA^{\mathsf T}$ 给出光滑商 $GL(n,\mathbb R)/O(n)$ 与 $\mathcal P_n$ 的微分同胚。

**证明。** 每个 $P$ 都等于 $P^{1/2}I P^{1/2}$，故作用传递。$AI A^{\mathsf T}=I$ 恰等价于 $A$ 正交。为了核对商的光滑性，先看平方映射 $Q\mapsto Q^2$ 在正定锥上的微分，它把对称矩阵 $H$ 送到 $QH+HQ$。在 $Q$ 的正交特征基中，每个矩阵项乘以两项正特征值之和，故微分可逆。由逆函数定理和正定平方根的唯一性，映射 $P\mapsto P^{1/2}$ 光滑。

于是每个 $A$ 都唯一写成 $A=P^{1/2}B$，其中 $P=AA^{\mathsf T}$，$B=P^{-1/2}A$。因 $BB^{\mathsf T}=I$，$B$ 正交。分解和反解都光滑。在这一积坐标中，右乘 $O(n)$ 只变动 $B$，对右乘取商后保留 $P$。这既验证了左陪集 $AO(n)$ 的对应，也给出了光滑商的坐标。

## 1.3 任一点都有反转全部切向量的等距映射

称连通黎曼流形为**黎曼对称空间**，若每一点 $P$ 都存在以 $P$ 为固定点的全局对合等距映射，其在 $P$ 的微分为 $-\mathrm{id}$。这样的映射称为该点的点对称。

**定理 1.3（反演给出点对称）。** 对迹度量，反演 $\iota(Q)=Q^{-1}$ 是等距映射。任取 $P\in\mathcal P_n$，
$$
s_P(Q)=P Q^{-1}P
$$
是 $\mathcal P_n$ 在 $P$ 的点对称，且 $P$ 是其唯一固定点。

**证明。** 沿任一曲线对 $QQ^{-1}=I$ 求导，得 $d\iota_Q(U)=-Q^{-1}UQ^{-1}$。在 $Q^{-1}$ 处代入两个微分的像，
$$
g_{Q^{-1}}\bigl(d\iota_Q(U),d\iota_Q(V)\bigr)
=\operatorname{tr}(UQ^{-1}VQ^{-1})=g_Q(U,V).
$$
反演自身是其逆，故确实等距。对一般 $P$，先施合同 $C_{P^{-1/2}}$、再反演、最后施 $C_{P^{1/2}}$，就得到所写的 $s_P$。所以它是固定 $P$ 的对合等距映射，并且 $ds_P|_P(U)=P(-P^{-1}UP^{-1})P=-U$。若 $s_P(Q)=Q$，令 $R=P^{-1/2}QP^{-1/2}$，则 $R=R^{-1}$。$R$ 的特征值正且平方为一，只能全为一，故 $R=I$、$Q=P$。

例如在单位阵处，$s_I(3I)=I/3$。坐标向量空间中的普通点反射会把 $3I$ 送到 $-I$，超出了正定锥。第二章将核对 $s_P$ 怎样反转从 $P$ 出发的测地线。

## 1.4 练习

<div data-mb-exercise="spd01-diagonal-metric">

**1.1　逐项读出一个切向量的长度。** 设 $P=\operatorname{diag}(\lambda_1,\ldots,\lambda_n)$。将 $g_P(U,V)$ 写成矩阵项的加权和。再取 $P=\operatorname{diag}(1,4)$、$U=\begin{pmatrix}1&2\\2&4\end{pmatrix}$，求 $\|U\|_P^2$。

</div>

<div data-mb-exercise="spd01-shear-congruence">

**1.2　剪切后的正交方向。** 从 $P=I$ 开始，取二维切向量 $U=\operatorname{diag}(1,0)$、$V=\operatorname{diag}(0,1)$。在 $A=\begin{pmatrix}1&1\\0&1\end{pmatrix}$ 的合同作用下，求新基点和新切向量，用迹式直接核对两者仍正交且各自长度仍为一。

</div>

<div data-mb-exercise="spd01-determinant-one">

**1.3　行列式为一的层。** 证明 $D(\log\det)_P(U)=\operatorname{tr}(P^{-1}U)$。由此给出 $\{P\in\mathcal P_n:\det P=1\}$ 的切空间，并说明当 $P$ 属于该层时，$s_P$ 是否保持这一层。

</div>

<div data-mb-exercise="spd01-explicit-symmetry">

**1.4　非交换的点对称。** 取 $P=\operatorname{diag}(2,1)$、$Q=\begin{pmatrix}2&1\\1&2\end{pmatrix}$。计算 $s_P(Q)$，并用同一个基点再作一次点对称，检验结果回到 $Q$。

</div>

<div data-mb-exercise="spd01-isotropy-orbits">

**1.5　单位阵的稳定子如何作用。** 写出 $B\in O(n)$ 在 $T_I\mathcal P_n$ 上的微分作用。证明两个实对称切向量在该作用下属于同一轨道，当且仅当它们的特征值按重数相同，再说明为何同轨道的切向量具有相同长度。

</div>
