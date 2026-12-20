# 第四章　矩阵代数中的条件期望

把一个三维空间的坐标分成两组：前两个坐标一组，最后一个坐标一组。假设允许的观测量可以在每组内任意作用，却不能把向量从一组送到另一组。那么，状态矩阵里哪些条目可以不记？一个朴素的办法是删去所有非对角元。但在第一组内交换两个坐标，仍是一个允许的观测量，它能读出相应非对角元的实部。真正看不到的是跨组的条目，而不是所有离开主对角线的条目。于是我们试着只擦掉跨组的条目。这样做以后，得到的是否仍是一个合法状态？在所有块对角矩阵里，它是不是改动最少的一个？如果旁边还有一个不受操作的辅助系统，只对原系统做这项操作，联合状态又会怎样？

## 4.1 只留下对角块

以下记 $M_n=M_n(\mathbb C)$，用 $X^*$ 表示共轭转置，用 $\operatorname{Tr}$ 表示普通矩阵迹，不除以矩阵的阶数。

**定义 4.1（块对角压缩）。** 设 $n=n_1+\cdots+n_r$，其中 $r\ge 1$，各 $n_j$ 都是正整数。按这些大小把 $\mathbb C^n$ 分成连续的坐标组，令 $P_j\in M_n$ 为到第 $j$ 组坐标子空间的正交投影。记
$$
\mathcal B=\{\operatorname{diag}(B_1,\ldots,B_r):B_j\in M_{n_j}\}.
$$
定义与此分块对应的块对角压缩 $E:M_n\to M_n$ 为
$$
E(X)=\sum_{j=1}^r P_jXP_j.
$$

左乘 $P_j$ 只留下第 $j$ 组的行，右乘 $P_j$ 只留下第 $j$ 组的列。因此 $P_jXP_j$ 是把第 $j$ 个对角块放回原位置，其余位置填零。把这些矩阵相加，留下的是整个对角块，而不只是块内的主对角线。若只有一块，$E$ 是恒等映射；若每块大小都是 $1$，$E$ 才是通常的取对角操作。

块对角矩阵的乘法和取伴随都逐块进行，所以 $\mathcal B$ 是含 $I_n$ 的星子代数。特别地，每个 $B\in\mathcal B$ 都与各 $P_j$ 交换：先只保留第 $j$ 组再作用 $B$，与先作用 $B$ 再只保留第 $j$ 组，结果相同。

**命题 4.2（幂等、保迹与双模性）。** 对定义 4.1 中任意由正整数块大小给出的分块，$E$ 是复线性映射，值域恰为 $\mathcal B$，并逐点固定 $\mathcal B$。特别地，$E(I_n)=I_n$。对每个 $X\in M_n$，
$$
E(E(X))=E(X),\qquad
\operatorname{Tr}(E(X))=\operatorname{Tr}(X),\qquad
E(X^*)=E(X)^*.
$$
此外，对所有 $B,C\in\mathcal B$ 和 $X\in M_n$，
$$
E(BXC)=B E(X) C.
$$
最后一个等式称为双模性（bimodule 性）。

**证明。** 定义 4.1 的求和式关于 $X$ 是线性的。按块读这个式子，$E(X)$ 落在 $\mathcal B$，而 $E(B)=B$ 对每个 $B\in\mathcal B$ 成立。这给出值域、幂等性和保单位性。又因 $P_j^*=P_j$，对每一项取伴随便得到 $E(X)^*=E(X^*)$。

保迹用到 $\operatorname{Tr}(UV)=\operatorname{Tr}(VU)$；对同阶方阵，这可由展开 $\sum_{a,b}U_{ab}V_{ba}$ 得到。由于 $P_j^2=P_j$ 且 $\sum_jP_j=I_n$，
$$
\operatorname{Tr}(E(X))
=\sum_j\operatorname{Tr}(XP_j^2)
=\operatorname{Tr}\left(X\sum_jP_j\right)
=\operatorname{Tr}(X).
$$
最后，$B,C$ 各自与每个 $P_j$ 交换，所以 $P_j BXC P_j=B P_j X P_j C$。对 $j$ 求和即得双模性。

双模性说的是：如果前后乘的都是块对角矩阵，那么可以在压缩之前乘，也可以在压缩之后乘。乘子所属的空间很重要；任意矩阵有可能把跨块条目送回对角块，不能直接从压缩式中移出去。

## 4.2 改动最少是什么意思

保迹只保证与 $I_n$ 的迹配对不变。双模性让我们先乘一个块对角矩阵再取迹，于是可以比较更多的配对。这恰好能回答一个几何问题：删去跨块条目，是否真的是到 $\mathcal B$ 的最短走法？

在 $M_n$ 上用 Frobenius 内积和范数
$$
\langle X,Y\rangle_F=\operatorname{Tr}(X^*Y),
\qquad
\|X\|_F^2=\operatorname{Tr}(X^*X)=\sum_{a,b}|X_{ab}|^2.
$$
这里内积对第二个变量线性，范数把各个条目的改动等权计入。

**命题 4.3（Frobenius 正交投影）。** 设 $M_n$ 按定义 4.1 分成 $r\ge 1$ 个正大小的坐标块，$\mathcal B$ 和 $E$ 如该定义。关于 Frobenius 内积，$E$ 是到 $\mathcal B$ 的正交投影。因此，对每个 $X\in M_n$，$E(X)$ 是 $\mathcal B$ 中唯一使 $\|X-D\|_F$ 最小的矩阵 $D$。此外，对所有 $X,Y\in M_n$，
$$
\operatorname{Tr}(E(X)Y)=\operatorname{Tr}(XE(Y)).
$$

**证明。** 给定 $X\in M_n$ 和 $D\in\mathcal B$。因为 $D^*\in\mathcal B$，命题 4.2 的保迹性和双模性给出
$$
\operatorname{Tr}(D^*X)
=\operatorname{Tr}(E(D^*X))
=\operatorname{Tr}(D^*E(X)).
$$
这就是说 $\langle D,X-E(X)\rangle_F=0$。又因 $E(X)\in\mathcal B$，这正是到 $\mathcal B$ 的正交投影条件。对任意 $D\in\mathcal B$，将 $X-D$ 写成 $X-E(X)$ 与 $E(X)-D$ 之和。两项正交，展开范数平方得到
$$
\|X-D\|_F^2=\|X-E(X)\|_F^2+\|E(X)-D\|_F^2.
$$
右端第二项只在 $D=E(X)$ 时为零，故最小者唯一。

利用同一正交关系，
$$
\langle E(X),Y\rangle_F
=\langle E(X),E(Y)\rangle_F
=\langle X,E(Y)\rangle_F.
$$
将这里的 $X$ 换成 $X^*$，再用命题 4.2 的 $E(X^*)=E(X)^*$，便得到所述迹等式。

**例题 4.4（删得太多会丢掉什么）。** 取 $n=3$，块大小为 $2,1$，令
$$
\rho=\frac13\begin{pmatrix}1&1&1\\1&1&1\\1&1&1\end{pmatrix},
\qquad
A=\begin{pmatrix}0&1&0\\1&0&0\\0&0&0\end{pmatrix}.
$$
求 $\rho$ 在 $\mathcal B$ 中的最近矩阵和相应的 Frobenius 距离。再比较原矩阵、压缩后的矩阵和仅保留主对角元所得的矩阵在观测量 $A$ 上的期望。

**解。** 按定义 4.1 删去跨块条目，得到
$$
E(\rho)=\frac13\begin{pmatrix}1&1&0\\1&1&0\\0&0&1\end{pmatrix}.
$$
由命题 4.3，这是唯一的最近矩阵。差矩阵有四个非零条目，都是 $1/3$，所以距离是 $\sqrt{4/9}=2/3$。

按第二章的密度矩阵表述，半正定且迹为一的矩阵 $\sigma\in M_n$ 表示一个态，它在自伴矩阵 $A\in M_n$ 上的期望是 $\operatorname{Tr}(\sigma A)$。这里 $\rho$ 和 $E(\rho)$ 都自伴、迹为一；它们在向量 $v$ 上的二次型分别为 $|v_1+v_2+v_3|^2/3$ 和 $(|v_1+v_2|^2+|v_3|^2)/3$。因此两者都是密度矩阵。对这个 $A$，迹配对读出的是第 $(1,2)$ 项与第 $(2,1)$ 项之和，所以两者给出的期望都是 $2/3$。若只保留主对角元，所得密度矩阵是 $I_3/3$，给出的期望却是 $0$。被误删的正是第一块内部仍然测得到的条目。

## 4.3 正性为何要在联合系统上再检查

例题 4.4 直接检验了一个输出矩阵的半正定性。现在要问，对任何半正定输入，压缩是否都能给出半正定输出。还有第二个问题：若输入是两个系统的联合矩阵，而只对第二个系统做压缩，输出是否仍然半正定？

**回顾 4.5（正性与完全正性）。** 半正定的约定沿用[第一章](01_operator_algebras_foundations.md)定义 1.3。按[第三章](03_finite_matrix_channel_duality.md)定义 3.3，对复线性映射 $T:M_n\to M_n$ 和正整数 $k$，记
$$
T^{(k)}([Z_{ab}])=[T(Z_{ab})],\qquad [Z_{ab}]\in M_k(M_n).
$$
保半正定称为正；每一阶 $T^{(k)}$ 都为正则称为完全正。

这里 $T^{(k)}$ 对应让 $k$ 维辅助系统保持不动，只在另一个系统上使用 $T$。要检查的是整个 $kn$ 阶矩阵的正性，而不是各个块的正性。即使 $Z\ge 0$，其非对角块通常也只满足 $Z_{ba}=Z_{ab}^*$，并不一定各自是自伴矩阵。因此，不能靠对每块分别调用正性来回答第二个问题。

**定义 4.6（保迹条件期望）。** 设 $\mathcal A\subseteq M_n$ 是含 $I_n$ 的星子代数。称复线性映射 $F:M_n\to M_n$ 为到 $\mathcal A$ 的保迹条件期望，如果 $F$ 为正、取值于 $\mathcal A$、逐点固定 $\mathcal A$，并且对所有 $X\in M_n$ 和 $B,C\in\mathcal A$，
$$
\operatorname{Tr}(F(X))=\operatorname{Tr}(X),\qquad
F(BXC)=BF(X)C.
$$
逐点固定 $\mathcal A$ 和取值于 $\mathcal A$ 合在一起，已保证 $F^2=F$；也因 $I_n\in\mathcal A$，有 $F(I_n)=I_n$。

**命题 4.7（块对角压缩完全正）。** 设 $n=n_1+\cdots+n_r$，其中 $r\ge 1$，各 $n_j$ 为正整数。定义 4.1 的 $E:M_n\to M_n$ 是到 $\mathcal B$ 的保迹条件期望，并且完全正。

**证明。** 若 $X\ge 0$，则每个 $P_jXP_j$ 都自伴，且对任意 $v\in\mathbb C^n$，
$$
v^*P_jXP_jv=(P_jv)^*X(P_jv)\ge 0.
$$
求和得到 $E(X)\ge 0$。再用命题 4.2 的取值、逐点固定、保迹及双模性质，便满足定义 4.6。

给定 $k\ge 1$，令 $Q_j=I_k\otimes P_j$，即以 $k$ 个 $P_j$ 为对角块的矩阵。因为 $Q_jZQ_j$ 的第 $(a,b)$ 块是 $P_j Z_{ab}P_j$，所以
$$
E^{(k)}(Z)=\sum_{j=1}^r Q_j Z Q_j.
$$
若 $Z\ge 0$，右边每项都自伴，且在任意 $w\in\mathbb C^{kn}$ 上的二次型是 $(Q_jw)^*Z(Q_jw)\ge 0$。因此 $E^{(k)}(Z)\ge 0$ 对所有 $k$ 成立。

各阶扩张也保迹：整个矩阵的迹是对角块的迹之和，而命题 4.2 保证每个对角块的迹不变。因此，按第二章的条件，联合密度矩阵经 $E^{(k)}$ 后仍是密度矩阵。

回到单个系统。第三章用迹配对说明：当复线性、正且保迹的映射作用于密度矩阵时，在变换后的态上测量一个自伴矩阵，等于在原态上测量这个矩阵的迹对偶像。在本章，命题 4.3 给出了具体公式
$$
\operatorname{Tr}(E(\rho)A)=\operatorname{Tr}(\rho E(A)).
$$
所以态侧和观测量侧用的是同一个压缩；命题 4.2 也保证 $E(A)$ 仍自伴。若 $A\in\mathcal B$，则 $E(A)=A$，这就解释了为什么只测块对角观测量的人分辨不出 $\rho$ 和 $E(\rho)$。

## 4.4 换成普通子空间，哪里会失效

Frobenius 正交投影可以投到任何线性子空间。双模性却不是这样的：如果一个保单位的投影 $F$ 对值域中任意 $B,C$ 都满足 $F(BXC)=BF(X)C$，取 $X=I_n$ 就得到 $F(BC)=BC$，迫使 $BC$ 也落在值域中。正性虽不直接提到乘法，也不能只靠正交性来保证。

**反例 4.8（保迹的正交投影不一定为正）。** 令 $D=\operatorname{diag}(-1,0,1)$，$\mathcal S=\operatorname{span}_{\mathbb C}\{I_3,D\}\subset M_3$。它含单位元、对伴随封闭，但不是子代数。到 $\mathcal S$ 的 Frobenius 正交投影保迹，却不是正映射。

**证明。** $D^2=\operatorname{diag}(1,0,1)$ 不在 $\mathcal S$ 中：若 $D^2=aI_3+bD$，中间的对角元给出 $a=0$，另外两个对角元却分别要求 $-b=1$ 和 $b=1$。由于 $I_3,D$ 正交，范数平方分别为 $3,2$，投影为
$$
F(X)=\frac{\operatorname{Tr}(X)}3 I_3+\frac{\operatorname{Tr}(DX)}2 D.
$$
事实上，$X-F(X)$ 与 $I_3,D$ 的内积都为零，而 $F(X)$ 落在 $\mathcal S$，这就核对了正交投影条件。由 $\operatorname{Tr}(D)=0$ 可知 $F$ 保迹。但取半正定矩阵 $X=\operatorname{diag}(1,0,0)$，有
$$
F(X)=\operatorname{diag}(5/6,1/3,-1/6),
$$
其在第三个标准基向量上的二次型为负。

**反例 4.9（正的正交投影不一定完全正）。** 在 $M_2$ 中，令 $\mathcal S=\{X:X^{\mathsf T}=X\}$，这里用的是转置，不是伴随。到 $\mathcal S$ 的 Frobenius 正交投影
$$
Q(X)=\tfrac12(X+X^{\mathsf T})
$$
保单位、保迹且为正，但不是完全正。$\mathcal S$ 不是子代数。

**证明。** 记 $e_1,e_2$ 为标准基列向量，$e_{ij}=e_i e_j^*$ 为矩阵单位。$e_{11}$ 和 $e_{12}+e_{21}$ 都在 $\mathcal S$ 中，乘积 $e_{12}$ 却不在。$Q(X)$ 是对称矩阵；若 $B\in\mathcal S$，逐项交换行列指标得到 $\langle B,X^{\mathsf T}\rangle_F=\langle B^{\mathsf T},X\rangle_F=\langle B,X\rangle_F$，所以 $X-Q(X)$ 与 $\mathcal S$ 正交。转置固定单位矩阵、不改变迹，因而 $Q$ 保单位、保迹。

由第三章例 3.4，转置 $T:X\mapsto X^{\mathsf T}$ 为正；$Q$ 是它与恒等映射的平均，所以也为正。但同一个反对称方向仍能检测出放大后的负性。令 $e_1,e_2$ 为标准基，取
$$
w=\binom{e_1}{e_2},\qquad
u=\binom{e_2}{-e_1},\qquad Z=ww^*.
$$
这里 $Z\ge0$ 且 $Zu=0$，因为 $w^*u=0$。转置逐块作用于 $Z=[e_{ij}]$（$e_{ij}=e_i e_j^*$）给出 $[e_{ji}]$，它把 $u$ 送到 $-u$，正是第三章那个失败方向。于是 $Q^{(2)}(Z)u=-u/2$，故 $Q$ 不是完全正。这里失败的已不是转置本身，而是一个正且保迹的正交投影。

这两个反例的失败发生在不同层次：第一个连单个系统的正性都保不住，第二个通过了这一关，却不能用于联合系统的一部分。命题 4.7 中真正保证所有阶正性的，是压缩式在每一阶都能写成相应的夹乘之和，而不是正交投影这一几何性质。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（两次分块）。** 设 $\mathscr P,\mathscr Q$ 是 $\{1,\ldots,n\}$ 的两个划分，组内的坐标不必连续。对坐标集合 $S$，记 $P_S$ 为到相应坐标子空间的投影，令 $E_{\mathscr P}(X)=\sum_{S\in\mathscr P}P_SXP_S$，对 $\mathscr Q$ 也这样定义。记 $\mathscr R$ 为所有非空交集 $S\cap T$ 组成的划分，其中 $S\in\mathscr P,\ T\in\mathscr Q$。证明
$$
E_{\mathscr P}E_{\mathscr Q}=E_{\mathscr Q}E_{\mathscr P}=E_{\mathscr R},
\qquad
\operatorname{ran}(E_{\mathscr R})
=\operatorname{ran}(E_{\mathscr P})\cap\operatorname{ran}(E_{\mathscr Q}).
$$
若 $\mathscr P=\{\{1,2,3\},\{4,5\}\}$，$\mathscr Q=\{\{1,3,4\},\{2,5\}\}$，两次压缩后保留哪些非对角位置？

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（只给一侧双模等式）。** 取定义 4.1 的 $\mathcal B$ 和 $E$。设复线性映射 $T:M_n\to\mathcal B$ 保普通迹，且对所有 $B\in\mathcal B$ 和 $X\in M_n$ 满足 $T(BX)=BT(X)$。不假设 $T$ 为正、幂等或保单位，证明 $T=E$。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（给距离加权）。** 取定义 4.1 的 $\mathcal B$ 和 $E$。设 $H\in M_n$ 正定，即 $H=H^*$ 且每个非零 $v$ 都满足 $v^*Hv>0$。证明 $\langle X,Y\rangle_H=\operatorname{Tr}(HX^*Y)$ 是内积，并证明：$E$ 关于这个内积是到 $\mathcal B$ 的正交投影，当且仅当 $H\in\mathcal B$。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（跨块条目可以保留多少）。** 对定义 4.1 的 $E$ 及实数 $t$，令 $T_t(X)=E(X)+t(X-E(X))$。当块数 $r\ge 2$ 时，求所有使 $T_t$ 为正的 $t$，并证明对同一范围内的 $t$，$T_t$ 实际上完全正。若 $r=1$，答案如何变化？提示：可以从每块各取一个单位向量，再用它们的和构造一个半正定输入。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（只保留各块的迹）。** 设 $p,q\ge 1$ 为整数，将 $X\in M_{pq}$ 写成 $p\times p$ 个 $q$ 阶块 $X_{ab}$。令
$$
\mathcal A=\{[a_{ab}I_q]:[a_{ab}]\in M_p\},
\qquad
F(X)=\left[\frac{\operatorname{Tr}(X_{ab})}{q}I_q\right].
$$
证明 $F$ 是到 $\mathcal A$ 的保迹条件期望，并且完全正。提示：可用 $q$ 阶矩阵单位把每个块内的操作写成若干项之和。

</div>
