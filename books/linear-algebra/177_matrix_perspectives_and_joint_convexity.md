# 第一百七十七章　矩阵透视与联合凸性

标量凸函数 $f$ 的透视变换 $b f(a/b)$（$b>0$）关于两个变量联合凸。矩阵透视通过正定合同归一化定义 Hermitian 矩阵的谱函数，再通过合同变换恢复原尺度。本章用前两章的矩阵 Jensen 不等式证明矩阵透视的联合凸性，并应用于含逆矩阵的矩阵分式函数，建立相应的分块半正定判据。

## 177.1 矩阵透视的定义

设 $f$ 为实区间 $I$ 上的标量函数，$A,B$ 为同阶 Hermitian 矩阵，$B\succ0$。若 $C=B^{-1/2}AB^{-1/2}$ 的谱包含于 $I$，定义
$$
\mathcal P_f(A,B)
=B^{1/2}f(B^{-1/2}AB^{-1/2})B^{1/2}.
\tag{177.1}
$$
它为 Hermitian，且若 $A,B$ 可交换，二者可在公共正交归一特征基下对角化，透视的对应对角元素为 $b_i f(a_i/b_i)$。若使用非对称表示 $Bf(B^{-1}A)$，需明确谱函数的定义及相应合同关系。

例如对平方函数 $f(s)=s^2$，直接展开得到
$$
\mathcal P_f(A,B)=AB^{-1}A.
$$
若 $A\succ0$ 且 $f(s)=s^{-1}$，则
$$
\mathcal P_f(A,B)=BA^{-1}B.
$$
而对于 $f(s)=s^t$（$0<t<1$）且 $A\succ0$，它为第24章加权几何平均 $B\#_t A$。

## 177.2 联合凸性的归一化证明

标量凸性本身不足以保证压缩 Jensen 不等式。本节采用如下假设：对所有等距嵌入 $V$ 与谱在 $I$ 内的 Hermitian 矩阵 $T$，有
$$
f(V^*TV)\preceq V^*f(T)V.
\tag{177.2}
$$
[第175章](175_operator_convexity_inverse_and_square.md)的命题175.2证明了 Hermitian 矩阵的平方满足 (177.2)，定理175.3证明了正定矩阵的逆也满足 (177.2)。[第176章](176_operator_concavity_logarithms_and_fractional_powers.md)的定理176.2和176.3分别证明半正定矩阵的分数幂（$0<p<1$）与正定矩阵的对数满足反向不等式。

**定理177.1。** 若 $f$ 满足 (177.2)，则 $\mathcal P_f$ 在定义域上联合凸：对定义域内的两组输入 $(A_1,B_1),(A_2,B_2)$ 及 $0\le t\le1$，
$$
\mathcal P_f(tA_1+(1-t)A_2,\ tB_1+(1-t)B_2)
\preceq t\mathcal P_f(A_1,B_1)+(1-t)\mathcal P_f(A_2,B_2).
\tag{177.3}
$$
若 $f$ 满足压缩 Jensen 的反向不等式，则透视联合凹。

**证明。** 当 $t=0,1$ 时等号成立。设 $0<t<1$，令
$$
A=tA_1+(1-t)A_2,\qquad B=tB_1+(1-t)B_2.
$$
由于两个 $B_i$ 正定，$B$ 正定。定义
$$
C_i=B_i^{-1/2}A_iB_i^{-1/2},\qquad
V_1=\sqrt t\,B_1^{1/2}B^{-1/2},
\quad
V_2=\sqrt{1-t}\,B_2^{1/2}B^{-1/2}.
$$
直接计算
$$
V_1^*V_1+V_2^*V_2
=B^{-1/2}(tB_1+(1-t)B_2)B^{-1/2}=I,
$$
所以由 $V_1,V_2$ 组成的块列矩阵为等距嵌入。此外
$$
V_1^*C_1V_1+V_2^*C_2V_2=B^{-1/2}AB^{-1/2}.
$$
由于 $C_1,C_2$ 的谱在 $I$ 内，该矩阵是分块对角 $\operatorname{diag}(C_1,C_2)$ 的等距压缩，故谱仍在 $I$ 内：任一单位向量的二次型值属于 $I$，因此其特征值均在该区间内。故左端矩阵透视有定义。

将条件 (177.2) 应用于这个分块对角矩阵及堆叠等距嵌入，得到
$$
f(B^{-1/2}AB^{-1/2})
\preceq V_1^*f(C_1)V_1+V_2^*f(C_2)V_2.
$$
对两边同时以 $B^{1/2}$ 作合同，左端为 $\mathcal P_f(A,B)$，右端等于
$$
t B_1^{1/2}f(C_1)B_1^{1/2}
+(1-t)B_2^{1/2}f(C_2)B_2^{1/2}
=t\mathcal P_f(A_1,B_1)+(1-t)\mathcal P_f(A_2,B_2).
$$
故联合凸性成立。若压缩 Jensen 不等式方向反转，其余恒等式及合同保持 Löwner 序的性质不变，即得联合凹性。$\square$

归一化映射 $V_i$ 中的因子 $B_i^{1/2}B^{-1/2}$，使两个归一化矩阵 $C_i$ 的加权压缩等于平均输入的归一化矩阵。若仅使用标量权重 $\sqrt t I$ 直接加权平均 $C_i$，一般不等于平均输入的归一化矩阵。

## 177.3 分式矩阵二次型

平方函数与逆函数的压缩 Jensen 不等式已由第175章证明，故定理177.1给出相应的联合凸性结论。

**推论177.2。** 当 $A$ Hermitian、$B\succ0$ 时，函数
$$
F(A,B)=AB^{-1}A
$$
关于 $(A,B)$ 在 Löwner 序意义下联合凸。对正定 $A,B$，函数 $BA^{-1}B$ 同样联合凸。

此外，$F$ 可定义于矩形矩阵 $A\in\mathbb C^{m\times n}$，$B\in\mathbb C^{n\times n}$ 正定，定义
$$
F(A,B)=AB^{-1}A^*.
$$

**命题177.3。** 对矩形情形，$F(A,B)$ 在 $A$ 与正定 $B$ 上同样联合凸。

**证明。** 对 Hermitian $T\in\mathbb C^{m\times m}$，由 Schur 补判据得
$$
T\succeq AB^{-1}A^*
\iff
\begin{pmatrix}T&A\\A^*&B\end{pmatrix}\succeq0.
\tag{177.4}
$$
由 $B\succ0$ 知两侧条件均等价于 $T-AB^{-1}A^*\succeq0$。对于两组数据 $(A_i,B_i)$，令 $T_i=F(A_i,B_i)$，则对应块矩阵半正定。将两个半正定块矩阵按给定权重相加仍为半正定矩阵，得到
$$
\begin{pmatrix}
tT_1+(1-t)T_2&tA_1+(1-t)A_2\\
tA_1^*+(1-t)A_2^*&tB_1+(1-t)B_2
\end{pmatrix}\succeq0.
$$
右下块正定，再应用 (177.4)，即推出 $F(tA_1+(1-t)A_2,tB_1+(1-t)B_2)\preceq tT_1+(1-t)T_2$。$\square$

上述证明用关于输入矩阵和辅助矩阵的仿射半正定约束建立矩形情形的联合凸性。区别于固定 $B$ 时关于 $A$ 的凸性，联合凸性允许 $B$ 与 $A$ 同时参与凸组合。

## 177.4 可逆合同下的透视等变性

**命题177.4。** 若 $S$ 同阶可逆，则
$$
\mathcal P_f(S^*AS,S^*BS)=S^*\mathcal P_f(A,B)S.
\tag{177.5}
$$

**证明。** 记 $\widehat B=S^*BS\succ0$，令 $U=B^{1/2}S\widehat B^{-1/2}$。有
$$
U^*U=\widehat B^{-1/2}S^*BS\widehat B^{-1/2}=I,
$$
且 $U$ 为方阵，故酉。再记 $C=B^{-1/2}AB^{-1/2}$，则
$$
\widehat B^{-1/2}S^*AS\widehat B^{-1/2}=U^*CU.
$$
酉共轭保持 Hermitian 矩阵的谱，且谱函数与酉共轭交换，$f(U^*CU)=U^*f(C)U$。将其代入透视定义，再用 $U\widehat B^{1/2}=B^{1/2}S$，得到
$$
\widehat B^{1/2}U^*f(C)U\widehat B^{1/2}
=S^*B^{1/2}f(C)B^{1/2}S,
$$
即 (177.5)。$\square$

等式 (177.5) 表明，输入矩阵同时作可逆合同变换时，矩阵透视按相同合同变换。

## 习题

<div data-mb-exercise="ch177-ex01">

**177.1** 取 $A=\operatorname{diag}(2,6)$、$B=\operatorname{diag}(1,3)$，分别计算平方函数与逆函数的矩阵透视，验证可交换情形的标量方向公式。

</div>

<div data-mb-exercise="ch177-ex02">

**177.2** 对一阶矩阵输入 $(A_1,B_1)=(2,1)$ 与 $(A_2,B_2)=(3,4)$、$t=1/2$，计算平方透视联合凸性 (177.3) 的两边。

</div>

<div data-mb-exercise="ch177-ex03">

**177.3** 设 $A=\begin{pmatrix}1&2\end{pmatrix}$、$B=\operatorname{diag}(1,2)$，求 $AB^{-1}A^*$，并确定实数 $T$ 使 (177.4) 中的块矩阵半正定的充要条件。

</div>

<div data-mb-exercise="ch177-ex04">

**177.4** 对矩形 $A$ 与正定 $B$，证明 $AB^{-1}A^*\succeq0$，且其秩等于 $\operatorname{rank}A$，用平方根分解证明上述结论。

</div>

<div data-mb-exercise="ch177-ex05">

**177.5** 在矩阵透视定义合法的条件下证明 $\mathcal P_f(cA,cB)=c\mathcal P_f(A,B)$（$c>0$），并说明联合凸性与正齐次性如何推出次可加性。

</div>
