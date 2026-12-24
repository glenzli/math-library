# 第五十二章　投影的代数运算：交、并与联合分量什么时候可以直接从矩阵读出来

上一章证明一个幂等矩阵本质上指定了两块互补的子空间。若同时有两个或多个这样的分解，常常希望通过简单的矩阵运算读出它们的公共分量。例如两个正交投影的乘积看起来像是先后保留两个子空间的公共方向，但在不交换时，乘积未必仍为投影；对于斜投影，乘积与交换的关系还有额外差异。本章刻画交换幂等算子的乘积、和与互补如何对应子空间的交、和、直和，然后给出任意有限个交换投影的联合四值或多值分解。最后讨论两个正交投影乘积的严格判据，以及一般投影在小扰动下的秩与分解稳定性。

## 52.1 两个交换投影的交与和

固定有限维向量空间 $H$（底域为实数或复数），设 $P,Q$ 为幂等算子，即 $P^2=P,Q^2=Q$。首先假设二者交换：$PQ=QP$。

**命题 52.1（乘积投影）。** 乘积 $PQ$ 为幂等算子，且
$$
\operatorname{ran}(PQ)=\operatorname{ran}P\cap\operatorname{ran}Q,\qquad
\ker(PQ)=\ker P+\ker Q.
$$

**证明。** 交换性给 $(PQ)^2=PQPQ=P^2Q^2=PQ$。对任意 $x$，$PQx$ 显然属于 $\operatorname{ran}P$；由于 $PQx=QPx$，它也属于 $\operatorname{ran}Q$。反之若 $y$ 属于两个像的交，则 $Py=Qy=y$，故 $PQy=y$，给出像等式。

若 $z\in\ker P$，则 $PQz=QPz=0$；若 $z\in\ker Q$ 亦有 $PQz=0$。所以两核的和包含于乘积的核。反之若 $PQx=0$，写 $x=(x-Qx)+Qx$。第一项在 $\ker Q$，第二项在 $\ker P$（因 $PQx=0$），得反向包含。$\square$

**命题 52.2（并空间投影）。** 定义 $R=P+Q-PQ$，则 $R$ 为幂等算子，并满足
$$
\operatorname{ran}R=\operatorname{ran}P+\operatorname{ran}Q,\qquad
\ker R=\ker P\cap\ker Q .
$$

**证明。** $I-P$ 与 $I-Q$ 也是幂等且交换。由命题 52.1，它们的乘积 $T=(I-P)(I-Q)$ 幂等，像为 $\ker P\cap\ker Q$，核为 $\operatorname{ran}P+\operatorname{ran}Q$（使用第五十一章的投影与互补投影关系）。展开可见 $R=I-T$，由定理 51.1，$I-T$ 的像与核恰与 $T$ 的核与像互换，所以得到结论。$\square$

这些结论只依赖幂等和交换，不需要任何内积。若额外假设 $P,Q$ 都是正交投影，则 $PQ$ 也自伴随（因为 $(PQ)^*=QP=PQ$），所以上述乘积为交空间的正交投影；同理 $R$ 为和空间的正交投影。

## 52.2 四个联合分量不必预先选定坐标基

固定两个交换幂等算子 $P,Q$，定义四个算子
$$
E_{11}=PQ,\quad E_{10}=P(I-Q),\quad
E_{01}=(I-P)Q,\quad E_{00}=(I-P)(I-Q).
$$
它们的标记说明在该子空间上哪些投影应保持成分，哪些投影应消去成分。

**定理 52.3（联合幂等分解）。** 以上四个算子均幂等，任意两个不同标记的算子乘积为零，且总和为 $I$。它们的像分别为
$$
\begin{aligned}
\operatorname{ran}E_{11}&=\operatorname{ran}P\cap\operatorname{ran}Q,\\
\operatorname{ran}E_{10}&=\operatorname{ran}P\cap\ker Q,\\
\operatorname{ran}E_{01}&=\ker P\cap\operatorname{ran}Q,\\
\operatorname{ran}E_{00}&=\ker P\cap\ker Q.
\end{aligned}
$$
所以 $H$ 是以上四个子空间的直和（某些项可为零）。

**证明。** 所有乘积因子都幂等且两两交换，所以每个 $E_{ij}$ 幂等。不同标记至少在一位不同，对应到乘积中便同时含 $P,I-P$ 或同时含 $Q,I-Q$，其积为零。四者相加恰为 $(P+(I-P))(Q+(I-Q))=I$。像空间的四个等式逐个由命题 52.1 应用于相应交换因子得到。由总和公式，每个向量都可写成四个像空间中向量之和；若这四个分量之和为零，向其施加任一 $E_{ij}$，因幂等且其他投影与它的积为零，恰留下该标记的分量，故它也为零。因此内部直和成立。$\square$

对于有限个两两交换的幂等算子 $P_1,\dots,P_k$，同样定义
$$
E_s=\prod_{i=1}^k P_i^{[s_i]},\qquad
P_i^{[1]}=P_i,\quad P_i^{[0]}=I-P_i,\qquad s\in\{0,1\}^k.
$$
这里方括号标记 $[0]$ 代表互补投影，不是矩阵的零次幂。因所有因子交换，对任意固定标记 $s$，$E_s$ 幂等；不同标记的积为零；总和为 $\prod_i(P_i+(I-P_i))=I$。每个像恰是对应的 $P_i$ 像或核的交。于是得到全部联合分量的直和，从中分别取基就是共同对角化的一种特别直接的构造。若 $P_i$ 正交，这些联合分量彼此在原内积下正交，因为联合投影均自伴随，且不同投影乘积为零。

## 52.3 不交换时，乘积与和的边界

若一般幂等算子不交换，$PQ$ 有时不是幂等，有时仍恰为幂等。后一现象并不能对一般斜投影推出交换性。例如
$$
P=\begin{pmatrix}1&0\\0&0\end{pmatrix},
\qquad Q=\begin{pmatrix}1&1\\0&0\end{pmatrix}
$$
均为幂等，且 $PQ=Q,QP=P$，它们不交换，但 $PQ$ 仍幂等。若二者都正交，情况则不同。

**定理 52.4（正交投影乘积的幂等判据）。** 在有限维内积空间中，若 $P,Q$ 都是正交投影，则下列条件等价：

1. $P,Q$ 交换；
2. $PQ$ 是正交投影；
3. $PQ$ 是幂等算子（不预设自伴随）。

**证明。** $1\Rightarrow2$ 已由命题 52.1 及自伴随性验证，$2\Rightarrow3$ 显然。设 $(PQ)^2=PQ$，有 $PQPQ=PQ$。右乘 $P$，得
$$
PQPQP=PQP.
$$
考虑从 $\operatorname{ran}P$ 到其正交补的算子 $(I-P)QP$。对任意向量 $x$，因 $P=P^*=P^2$、$Q=Q^*=Q^2$，
$$
\begin{aligned}
\|(I-P)QP x\|^2
&=\langle x,\,PQ(I-P)QP x\rangle\\
&=\langle x,(PQP-PQPQP)x\rangle=0.
\end{aligned}
$$
故 $(I-P)QP=0$，也就是 $QP=PQP$。取伴随得 $PQ=PQP$，于是 $PQ=QP$，证明 $3\Rightarrow1$。$\square$

这一反向依赖正交投影的自伴随性。前面斜投影例子已经证明如果没有此性质，幂等的乘积并不足以强迫交换。

还有一种容易区分的关系是和本身已是投影，而不需要减去交部分。

**命题 52.5（幂等之和）。** 对实或复向量空间上的幂等算子 $P,Q$（不预设交换），$P+Q$ 为幂等当且仅当 $PQ=QP=0$。

**证明。** 若 $PQ=QP=0$，直接展开平方得 $(P+Q)^2=P+Q$。反过来由 $(P+Q)^2=P+Q$ 得 $PQ+QP=0$。左右同时乘 $P$，得到 $2PQP=0$，因此在实数或复数域上有 $PQP=0$。再将 $PQ+QP=0$ 仅左乘 $P$，得 $PQ+PQP=0$，故 $PQ=0$，再回代得到 $QP=0$。$\square$

所以把两个投影直接相加仍成为投影的条件，比交换性强得多。即便两个投影交换，若它们共享非零像方向，和在这个公共方向上的特征值会变成二，因此不是幂等；这也是命题 52.2 中减掉交投影 $PQ$ 的必要性。

## 52.4 投影改变很小时，像空间和核空间的维数不会跳变

固定有限维内积空间中的任意两个幂等算子 $P,Q$（不要求正交或交换），采用二范数诱导的算子范数。

**定理 52.6（近邻投影的秩与分解稳定性）。** 若 $\|P-Q\|_2<1$，则 $\operatorname{rank}P=\operatorname{rank}Q$。此外算子
$$
T=QP+(I-Q)(I-P)
$$
可逆，并满足 $TP=QT$。因此两个投影由同一个可逆变换联系起来：$Q=TPT^{-1}$。

**证明。** 对任意 $u\in\operatorname{ran}P$，若 $Qu=0$，则 $Pu=u$，故
$$
\|u\|_2=\|(P-Q)u\|_2\le\|P-Q\|_2\|u\|_2.
$$
在严格小于一的前提下只能 $u=0$，所以 $Q|_{\operatorname{ran}P}$ 单射，且其像在 $\operatorname{ran}Q$ 中。因而 $\dim\operatorname{ran}P\le\dim\operatorname{ran}Q$。交换两者得到反向不等式，故秩相等；因此上述限制映射是两像空间间的同构。

若改用互补投影 $I-P,I-Q$，二者范数差仍为 $\|P-Q\|_2$，同样判据给 $(I-Q)|_{\ker P}$ 为 $\ker P\to\ker Q$ 的同构。任意 $x\in H$ 依定理 51.1 唯一写为 $u+w$（$u\in\operatorname{ran}P,w\in\ker P$）。上式定义的 $T$ 将其送为 $Qu+(I-Q)w$，这两项分别来自两对分支间的同构。目标也按 $\operatorname{ran}Q\oplus\ker Q$ 直和，因此 $T$ 为可逆线性映射。最后直接计算 $TP=QP=QT$，即所需交织关系。$\square$

这里只固定两个已知幂等投影，再假定其差范数严格小于一。若差范数正好为一，秩相等不再有保证，例如零投影与一条非零直线上的正交投影就相差范数一，秩分别为零和一。由此可见这一简单判据的阈值无法在一般情形下无条件放宽。

## 习题

<div data-mb-exercise="ch52-ex01">

**52.1** 在 $\mathbb R^3$ 取 $P=\operatorname{diag}(1,1,0)$、$Q=\operatorname{diag}(0,1,1)$。计算 $PQ,P+Q-PQ$，给出二者的像与核，并分别与交空间、和空间对应核验。

</div>

<div data-mb-exercise="ch52-ex02">

**52.2** 沿用题 52.1 的两个投影，计算四个联合投影 $E_{11},E_{10},E_{01},E_{00}$，说明哪些共同分量非零，并核对它们相加为单位矩阵。

</div>

<div data-mb-exercise="ch52-ex03">

**52.3** 在 $\mathbb R^2$ 中令 $P$ 为投影到 $\operatorname{span}(e_1)$ 的正交投影，$Q$ 为投影到 $\operatorname{span}((1,1)^\mathsf T)$ 的正交投影。计算 $PQ,QP$，验证不交换并直接检查 $PQ$ 不是幂等。

</div>

<div data-mb-exercise="ch52-ex04">

**52.4** 取 $P=\begin{pmatrix}1&0\\0&0\end{pmatrix}$、$Q=\begin{pmatrix}1&1\\0&0\end{pmatrix}$，验证两者是幂等、乘积也幂等却不交换。再检验 $P+Q$ 不幂等，并说明定理 52.4 的哪个前提缺失。

</div>

<div data-mb-exercise="ch52-ex05">

**52.5** 取 $P=\operatorname{diag}(1,0)$、$Q=\begin{pmatrix}1&1/2\\0&0\end{pmatrix}$。计算 $\|P-Q\|_2$，构造定理 52.6 中的 $T$ 并验证其可逆及 $TP=QT$，说明这两个投影的秩相等。

</div>
