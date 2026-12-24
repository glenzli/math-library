# 第二十一章　保迹的算子映射为何不能增加 Bures 角距离

前章的角距离由最优幅度对齐得到。如果将两个输入态交给同一个保迹的正算子映射，它们之间的距离会增加、减少，还是保持不变？只比较输出矩阵的正平方根并不容易直接看出答案。更合适的方法是将输入的每一个已对齐幅度沿相同的 Kraus 分块送到输出，再用关于矩形幅度的迹范数界比较。这将给出有限维状态距离的单调性，也说明何时至少能确定距离完全保持。

## 21.1 矩形幅度的重叠界

对 $m$ 阶密度矩阵 $\rho$，允许一个 $m\times h$ 的矩形幅度 $A$ 满足 $AA^*=\rho$，其中辅助维数 $h$ 不必等于 $m$。

**引理 21.1（任意同宽幅度的重叠）。** 若 $AA^*=\rho$、$BB^*=\omega$，且 $A,B$ 同为 $m\times h$ 矩阵，则
$$
 \operatorname{Re}\operatorname{Tr}(A^*B)\le f(\rho,\omega).
 \tag{21.1}
$$

**证明。** 对 $A$ 取极分解的矩形形式，写 $A=\sqrt\rho\,V$，其中 $V$ 为 $m\times h$ 的收缩矩阵（算子范数至多一）。一种直接构造是用 $\rho$ 的正谱部分的逆平方根左乘 $A$、在核空间置零：所得到的 $V$ 满足 $VV^*$ 为 $\rho$ 的支撑投影，因此范数至多一；而 $A$ 的像属于该支撑，所以确有 $A=\sqrt\rho\,V$。同理写 $B=\sqrt\omega\,U$，且 $\|U\|\le1$。

利用矩形矩阵乘积的迹循环，
$$
 \operatorname{Re}\operatorname{Tr}(A^*B)
 =\operatorname{Re}\operatorname{Tr}(\sqrt\rho\sqrt\omega\,UV^*).
$$
$UV^*$ 是方形收缩矩阵。如果 $C=\sqrt\rho\sqrt\omega=P\Sigma Q^*$ 为奇异值分解，那么对任意收缩矩阵 $K$ 有
$$
 \operatorname{Re}\operatorname{Tr}(CK)
 =\sum_j\Sigma_{jj}\operatorname{Re}(Q^*KP)_{jj}
 \le\sum_j\Sigma_{jj}=f(\rho,\omega),
$$
因为收缩矩阵的所有对角元模至多一。取 $K=UV^*$ 即证。第十八章已经构造等宽方阵的最优对齐，所以允许更宽辅助坐标不会使可达重叠的上界超过根保真度。

## 21.2 Kraus 映射与根保真度

设输入阶数 $d$、输出阶数 $m$，给定有限组 $m\times d$ 矩阵 $K_j$ 使
$$
 \sum_{j=1}^r K_j^*K_j=I_d,
 \qquad
 \Phi(X)=\sum_{j=1}^r K_jXK_j^* .
 \tag{21.2}
$$
这是有限维的 Kraus 表达式。它是正且保迹的：每项 $K_jXK_j^*$ 保持正半定，迹由循环性和 (21.2) 保持。同样的正性成立于任意附加单位映射的张量扩展，因为仍可写成以 $K_j\otimes I$ 为分块的形式，这说明该映射完全正。

**定理 21.2（根保真度的单调性）。** 对任意输入密度矩阵 $\rho,\omega$，
$$
 f(\Phi(\rho),\Phi(\omega))\ge f(\rho,\omega),
 \qquad
 \vartheta(\Phi(\rho),\Phi(\omega))\le\vartheta(\rho,\omega),
 \qquad
 d_{\rm B}(\Phi(\rho),\Phi(\omega))\le d_{\rm B}(\rho,\omega).
 \tag{21.3}
$$

**证明。** 选择输入的最优对齐幅度 $A_0,B_0$，使 $\operatorname{Re}\operatorname{Tr}(A_0^*B_0)=f(\rho,\omega)$。构造输出矩形幅度
$$
 A=[K_1A_0\ \cdots\ K_rA_0],\qquad
 B=[K_1B_0\ \cdots\ K_rB_0].
$$
直接相乘有 $AA^*=\sum_j K_j\rho K_j^*=\Phi(\rho)$，同理 $BB^*=\Phi(\omega)$。同时
$$
 \operatorname{Tr}(A^*B)
 =\sum_j\operatorname{Tr}(A_0^*K_j^*K_jB_0)
 =\operatorname{Tr}(A_0^*B_0).
$$
所以输入最优实内积在这个共同输出幅度选择下原样保留。然而输出幅度的重叠由引理 21.1 被输出根保真度控制，得到第一式。再由 $\vartheta=\arccos f$ 和 $d_{\rm B}^2=2-2f$ 的单调关系得到后两式。

这个证明无需先假定满秩，也不要求输入和输出维数相同。增大的根保真度不是状态发生了字面上的相同变化，而是经过映射后，二者的最优幅度区分不可能比原来更远。

## 21.3 等号的充分条件和严格实例

**推论 21.3（指定两态可恢复时距离保持）。** 若有另一个满足 (21.2) 形式的映射 $\Psi$，使 $\Psi\Phi(\rho)=\rho$ 且 $\Psi\Phi(\omega)=\omega$，则 (21.3) 三式均取等。

**证明。** 先向 $\Phi$ 应用根保真度单调性，再对 $\Phi(\rho),\Phi(\omega)$ 向 $\Psi$ 应用一次，得到
$$
 f(\rho,\omega)\le f(\Phi(\rho),\Phi(\omega))
       \le f(\Psi\Phi(\rho),\Psi\Phi(\omega))=f(\rho,\omega).
$$
两界相同，从而保真度及角、弦距离均保持。此处只给一个等号的充分条件，并未断言单一距离取等一定产生共同恢复映射。

例如二阶去对角相干映射 $\Phi(X)=P_0XP_0+P_1XP_1$，其中 $P_0=|0\rangle\langle0|$、$P_1=|1\rangle\langle1|$。对两个正交纯态 $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$ 与 $|-\rangle=(|0\rangle-|1\rangle)/\sqrt2$，输入根保真度为零，输出却都是 $I_2/2$，根保真度为一。该映射把原先可完全区分的两态映成同一态，故此处单调性严格。

在经典概率向量方向上可以作独立的核对：按若干不交组将分量概率相加，每组由 Cauchy–Schwarz 有 $\sum_{i\in A}\sqrt{p_iq_i}\le\sqrt{(\sum_{i\in A}p_i)(\sum_{i\in A}q_i)}$。再对组求和，就是经典粗粒化提高根保真度的公式。

## 21.4 习题

<div data-mb-exercise="ch21-ex01">

**21.1** 对正文的两个正交纯态 $|+\rangle,|-\rangle$ 及去相干映射，写出输入输出密度矩阵，计算角距离与 Bures 弦长在映射前后的值。

</div>

<div data-mb-exercise="ch21-ex02">

**21.2** 考虑 $0\le\gamma\le1$ 及
$$
 K_0=\begin{pmatrix}1&0\\0&\sqrt{1-\gamma}\end{pmatrix},
 \qquad K_1=\begin{pmatrix}0&\sqrt\gamma\\0&0\end{pmatrix}.
$$
核对 (21.2) 的保迹条件。对输入正交基纯态 $|0\rangle,|1\rangle$，计算两输出密度矩阵的根保真度及角距离。

</div>

<div data-mb-exercise="ch21-ex03">

**21.3** 若 $\Phi(\rho)=U\rho U^*$，其中 $U$ 为方形幺正，证明三种距离完全保持。再对任意固定辅助密度矩阵 $\tau$，说明添加辅助态 $\rho\mapsto\rho\otimes\tau$ 也保持这些距离，要求给出 Kraus 分块和一个恢复映射。

</div>

<div data-mb-exercise="ch21-ex04">

**21.4** 对经典概率向量 $p=(1/2,1/2,0)$、$q=(0,1/2,1/2)$，将第一与第三个分量合并、第二个保持独立。计算合并前后的根保真度，并用每组的 Cauchy–Schwarz 不等式核对为何会严格增大。

</div>

<div data-mb-exercise="ch21-ex05">

**21.5** 对任意实概率对角态 $p,q$ 和不交分组，证明在每组的两概率平方根向量均非零时，该组的保真度比较取等恰为两个平方根向量成比例。若一方在该组的总质量为零，又会怎样？说明整体取等条件。

</div>

[查看习题解答](SOLUTIONS.md#第二十一章)
