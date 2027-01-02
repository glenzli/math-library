# 第六十八章　复空间的实化与实线性映射：怎样分开复线性和共轭线性作用

上一章讨论实向量空间的复化。复向量空间限制标量至实数域后，所得实向量空间的维数为原复维数的两倍。从而可将复矩阵表示为特定的实块矩阵，并比较相应的秩、范数和行列式。进一步，复空间之间的实线性映射可唯一分解为一个复线性部分和一个共轭线性部分。本章建立实化的基本公式，并给出判断实块矩阵是否表示复线性映射的交换判据。

## 68.1 复空间的实化和复结构算子

固定有限维复向量空间 $V$，$\dim_{\mathbb C}V=n$。将标量域限制为实数域，保留原来的加法与实数数乘，得到实化空间 $V_{\mathbb R}$。取 $V$ 的复基 $e_1,\ldots,e_n$，则
$$
e_1,\ldots,e_n,ie_1,\ldots,ie_n
$$
构成实化空间的一组实基：每个复坐标都有唯一的实部与虚部，故这些向量独立且生成全空间。因此 $\dim_{\mathbb R}V_{\mathbb R}=2n$。

定义实线性算子 $J_V:V_{\mathbb R}\to V_{\mathbb R}$ 为 $J_V(v)=iv$，则
$$
J_V^2=-I.
$$
该算子定义实化空间上的复结构。须与第六十七章记作 $J_V$ 的共轭映射区分：本章 $J_V$ 是乘以 $i$ 的实线性算子，满足 $J_V^2=-I$；第六十七章的共轭映射是共轭线性对合，满足平方为 $I$。本章各处的 $J_V$ 均指复结构算子。

**命题 68.1（复线性的交换判据）。** 设 $V,W$ 为复向量空间，$T:V_{\mathbb R}\to W_{\mathbb R}$ 是实线性映射。它是复线性映射当且仅当
$$
T J_V=J_W T.
$$

**证明。** 复线性保证 $T(iv)=iT(v)$，即所示交换关系。反之，若该关系成立，对任意 $a,b\in\mathbb R$，由实线性得到
$$
T((a+ib)v)=aT(v)+bT(J_Vv)
=aT(v)+bJ_W T(v)=(a+ib)T(v).
$$
又由实线性知 $T$ 保持加法，因此它是复线性映射。$\square$

例如复共轭 $T:\mathbb C\to\mathbb C,\ T(z)=\overline z$ 是实线性而非复线性，因为 $T(iz)=-iT(z)$，它与 $J$ 反交换，不满足交换判据。因此复向量空间之间的实线性映射不一定是复线性映射。

## 68.2 复矩阵的实化块结构

取标准复坐标 $V=\mathbb C^n,W=\mathbb C^m$。任意复矩阵 $A=B+iD\in\mathbb C^{m\times n}$（$B,D$ 为实矩阵）定义复线性映射。将 $z=x+iy$ 表示为实列 $\binom{x}{y}$，则
$$
Az=(Bx-Dy)+i(Dx+By).
$$
因此其在实化空间的所选实坐标下的矩阵为
$$
\mathcal R(A)=\begin{pmatrix}B&-D\\D&B\end{pmatrix}
\in\mathbb R^{2m\times2n}. \tag{68.1}
$$
该块结构由复数乘法展开得到。

复结构 $J$ 在 $\mathbb C^n$ 的实化坐标中为
$$
J_n=\begin{pmatrix}0&-I_n\\I_n&0\end{pmatrix}.
$$

**命题 68.2（实块矩阵的反向识别）。** 给定 $M\in\mathbb R^{2m\times2n}$。存在复矩阵 $A$ 使 $M=\mathcal R(A)$ 当且仅当 $M J_n=J_m M$。此时 $A$ 唯一。

**证明。** 将 $M$ 按相应尺寸分为 $\begin{pmatrix}P&Q\\R&S\end{pmatrix}$，则
$$
M J_n=\begin{pmatrix}Q&-P\\S&-R\end{pmatrix},
\qquad J_m M=\begin{pmatrix}-R&-S\\P&Q\end{pmatrix}.
$$
两矩阵相等当且仅当 $Q=-R,S=P$，即 $M=\begin{pmatrix}P&-R\\R&P\end{pmatrix}$。这正是 $A=P+iR$ 的实化公式，两个实块唯一确定 $A$。$\square$

实化保持映射的复合及加法：
$$
\mathcal R(A_1A_2)=\mathcal R(A_1)\mathcal R(A_2),\qquad
\mathcal R(A_1+A_2)=\mathcal R(A_1)+\mathcal R(A_2),
$$
其中矩阵尺寸分别满足乘积或和有定义的条件。对于可逆复方阵，$\mathcal R(A^{-1})=\mathcal R(A)^{-1}$。复标量数乘对应实化矩阵的特殊块运算，而非实标量数乘，例如 $\mathcal R(iA)=J_m\mathcal R(A)$；但对于实标量 $t$，$\mathcal R(tA)=t\mathcal R(A)$。

## 68.3 秩、范数与行列式

**命题 68.3（实化保留的数值结构）。** 对任意 $A\in\mathbb C^{m\times n}$，
$$
\operatorname{rank}_{\mathbb R}\mathcal R(A)=2\operatorname{rank}_{\mathbb C}A,
\qquad
\|\mathcal R(A)\|_{2,\mathbb R}=\|A\|_{2,\mathbb C}.
$$
对复方阵 $A\in\mathbb C^{n\times n}$，
$$
\det_{\mathbb R}\mathcal R(A)=|\det_{\mathbb C}A|^2,\qquad
\operatorname{tr}_{\mathbb R}\mathcal R(A)=2\operatorname{Re}\operatorname{tr}_{\mathbb C}A .
$$

**证明。** $A$ 的复核与实化映射的核具有相同的底层集合，因此实化后的核的实维数为原核复维数的两倍；对应像空间亦然。故实秩为复秩的两倍。对于范数，任意 $z=x+iy$ 满足
$$
\|z\|_{2,\mathbb C}^2=\|x\|_2^2+\|y\|_2^2
=\left\|\binom{x}{y}\right\|_{2,\mathbb R}^2.
$$
若 $n\ge1$，对输入向量与像向量均应用上述范数恒等式，两单位球面上的向量一一对应，取算子范数即得等式。若允许 $n=0$，则两个映射均为零映射，取零映射的诱导范数为零的约定，范数等式仍成立。

迹公式由块对角皆为 $\operatorname{Re}A=B$ 直接得到。行列式方面，将实矩阵 $\mathcal R(A)$ 通过标量扩张视为同阶复矩阵，在复空间 $\mathbb C^n\oplus\mathbb C^n$ 上作可逆坐标变换
$$
S(x,y)=(x+iy,x-iy).
$$
此处 $x,y$ 均可取复向量，逆变换为 $(u,v)\mapsto((u+v)/2,(u-v)/(2i))$。按 (68.1) 计算
$$
S\mathcal R(A)(x,y)=(A(x+iy),\overline A(x-iy)).
$$
故
$$
S\mathcal R(A)S^{-1}=\operatorname{diag}(A,\overline A).
$$
取复行列式得 $\det_{\mathbb C}\mathcal R(A)=\det_{\mathbb C}A\cdot\det_{\mathbb C}\overline A=|\det_{\mathbb C}A|^2$。因为 $\mathcal R(A)$ 的元素全实，复行列式与原实行列式相等，即得结论。$\square$

该相似关系还确定实化矩阵的特征多项式。对复方阵 $A$，令 $\chi_A(t)=\det(tI_n-A)$，则
$$
\chi_{\mathcal R(A)}(t)=\chi_A(t)\chi_{\overline A}(t).
$$
因此实化矩阵的复谱是原矩阵谱与共轭谱的多重集之并，按代数重数计。若 $A$ 为实矩阵，实化矩阵即为两个相同实矩阵的直和；其实化的行列式仍为原行列式的平方。

实化与伴随满足：
$$
\mathcal R(A^*)=\mathcal R(A)^\mathsf T.
$$
若 $A=B+iD$，则 $A^*=B^\mathsf T-iD^\mathsf T$，其块矩阵正是 (68.1) 的转置。故若 $A$ 为酉矩阵，即 $A^*A=I$，则
$\mathcal R(A)^\mathsf T\mathcal R(A)=I_{2n}$，其实化为正交矩阵。反之，若 $\mathcal R(A)$ 正交，则由实化的乘法保持性及单射性，$A^*A=I_n$，所以 $A$ 酉。一般实正交矩阵不一定是复酉矩阵的实化；还需与相应复结构算子交换。

## 68.4 任意实线性映射的复线性与共轭线性分解

设 $T:V_{\mathbb R}\to W_{\mathbb R}$ 为实线性。称实线性映射 $S$ 为共轭线性，如果对每个复标量 $c$ 与向量 $v$，有 $S(cv)=\overline c\,S(v)$。这等价于 $S J_V=-J_W S$：必要性取 $c=i$，充分性则将任意复标量表示为 $a+ib$ 并用实线性展开。

**定理 68.4（两个线性类型的唯一分解）。** 任意实线性映射 $T$ 可唯一写成 $T=T_++T_-$，其中 $T_+$ 复线性、$T_-$ 共轭线性。显式公式为
$$
T_+=\tfrac12(T-J_W T J_V),\qquad
T_-=\tfrac12(T+J_W T J_V).
$$

**证明。** 将两式相加得 $T$。由 $J_V^2=-I$、$J_W^2=-I$，
$$
\begin{aligned}
T_+J_V&=\tfrac12(TJ_V+J_W T)
=J_W T_+,\\
T_-J_V&=\tfrac12(TJ_V-J_W T)
=-J_W T_-.
\end{aligned}
$$
因此 $T_+$ 复线性，$T_-$ 共轭线性。若存在另一组分解，则二者的复线性部分之差等于共轭线性部分之差的负值；该差映射同时具有复线性和共轭线性。故它与 $J$ 既交换又反交换，从而 $J_W S=-J_W S$，且 $J_W$ 可逆，由于底域特征为零，得 $S=0$，两组分解相同。$\square$

在标准复坐标中，任意共轭线性映射 $T_-$ 都具有形式 $T_-(z)=D\overline z$，其中 $D$ 为复矩阵：与定义域上的标准共轭映射复合后，$z\mapsto T_-(\overline z)$ 为复线性，故由唯一复矩阵 $D$ 表示。因此任意实线性映射 $T:\mathbb C^n\to\mathbb C^m$ 可以唯一写成
$$
T(z)=Bz+D\overline z,\qquad B,D\in\mathbb C^{m\times n}.
$$

例如 $\mathbb C$ 上的实线性映射 $T(x+iy)=2x+3iy$，使用 $x=(z+\overline z)/2$、$iy=(z-\overline z)/2$，可写为
$$
T(z)=\tfrac52 z-\tfrac12\overline z.
$$
该映射沿两个坐标方向的伸缩率不同，故不复线性；上述表达式给出其复线性部分与共轭线性部分。

## 习题

<div data-mb-exercise="ch68-ex01">

**68.1** 将复数乘法 $z\mapsto(2+3i)z$ 写成 $\mathbb R^2$ 上的实化矩阵，求其实行列式与迹，并核对命题 68.3。

</div>

<div data-mb-exercise="ch68-ex02">

**68.2** 对复矩阵 $A=\begin{pmatrix}1&i\\0&2\end{pmatrix}$，写出其实化矩阵，并由复行列式与复迹计算其实行列式和迹。

</div>

<div data-mb-exercise="ch68-ex03">

**68.3** 对实矩阵 $M=\begin{pmatrix}2&1\\3&4\end{pmatrix}$，直接检验它与 $J_1=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ 是否交换，判断它是否为一个复数乘法的实化。

</div>

<div data-mb-exercise="ch68-ex04">

**68.4** 在 $\mathbb C$ 上令 $T(x+iy)=(2x-y)+i(x+3y)$。通过 $z,\overline z$ 的表达式求唯一复线性和共轭线性分解，并在 $z=1,i$ 上核对。

</div>

<div data-mb-exercise="ch68-ex05">

**68.5** 给 $A=\begin{pmatrix}1&0\\0&i\end{pmatrix}$，计算其实化矩阵，验证其正交、行列式为一，并指出其实化的复特征值（按重数计）。

</div>
