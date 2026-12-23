# 第十二章　不指定纤维，也能从基本群认出环面丛吗

第五章从一张整数矩阵算出环面丛的同调。但同调只保留差矩阵的 Smith 因子，很多不同的单值变换压成同一个答案。要得到真正的同胚判据，关键是反过来问：空间不再带有指定的投影时，基本群还能认出原来的纤维子群吗？对一次 Betti 数为一的情形，这个子群藏在每一个到整数群的同态核里。

## 12.1 基本群里的纤维怎样被认出

取 $A\in SL_2(\mathbb Z)$，沿用第五章的粘合
$$
T_A=(T^2\times[0,1])/((v,1)\sim(Av,0)).
$$
用第五章的负向圆周生成元写半直积，记
$$
G_A=\mathbb Z^2\rtimes_A\mathbb Z,\qquad
(v,m)(w,n)=(v+A^m w,m+n).
\tag{12.1}
$$
纤维类为 $F_A=\{(v,0):v\in\mathbb Z^2\}$，商的生成元由 $(0,1)$ 代表。

**引理 12.1。** 若 $\operatorname{tr}A\ne2$，则
$$
F_A=\bigcap_{\chi:G_A\to\mathbb Z}\ker\chi .
\tag{12.2}
$$
特别地，它是特征子群；在两个都满足此迹条件的基本群之间，任何群同构都将各自的纤维子群互相对应。

**证明。** 任一同态 $\chi$ 的目标阿贝尔，因此它对 $(0,1)$ 共轭前后的纤维元素取同值。由 (12.1)，$\chi$ 在 $F_A$ 上的限制是某个整数线性函数 $\ell$，必有 $\ell(Av)=\ell(v)$。矩阵 $A-I$ 由于 $\det(A-I)=2-\operatorname{tr}A\ne0$ 而在 $\mathbb Q$ 上可逆，故 $\ell=0$。这说明所有核都包含 $F_A$；另一方面到第二坐标的投影本身就是一个整数值同态，其核恰是 $F_A$。因此得到 (12.2)。这种取所有同态核的定义在任意同构下保持。$\square$

若 $G_A\cong G_B$ 且两者迹都不为二，等式 (12.2) 使群同构在纤维上成为一个整数换基 $P\in GL_2(\mathbb Z)$，在商 $\mathbb Z$ 上乘 $\epsilon\in\{1,-1\}$。$(0,1)$ 的像可为 $(w,\epsilon)$，但纤维子群交换，故 $w$ 不影响它在纤维上的共轭；由 (12.1) 得
$$
P A=B^\epsilon P .
\tag{12.3}
$$

## 12.2 迹等于二时，用剩余的挠元读剪切

若 $\operatorname{tr}A=2$、$A\ne I$，则 $(A-I)^2=0$、$A-I$ 秩一。选 $\ker(A-I)$ 中张成该有理直线的本原整数向量 $e$（坐标最大公因数为一）。由 Bézout 恒等式可选整数向量 $u$ 使 $e,u$ 成为整数基。此时 $(A-I)u=ke$，其中 $k\ne0$，因为像在核的有理直线上且 $e$ 本原。故 $A$ 整数共轭于
$$
U_k=\begin{pmatrix}1&k\\0&1\end{pmatrix}.
\tag{12.4}
$$
改变其中一个基方向的符号可把 $k$ 换为 $-k$。依 (5.7)，$H_1(T_A)\cong\mathbb Z^2\oplus\mathbb Z/|k|$，所以 $|k|$ 已可由一次同调确定。包括挠群平凡的 $|k|=1$ 情形。若 $A=I$，一次自由秩为三；若 $\operatorname{tr}A\ne2$，一次自由秩为一。因此这三类不会混淆。

## 12.3 由共轭关系构造同胚

**定理 12.2（环面丛的无取向同胚判据）。** 对 $A,B\in SL_2(\mathbb Z)$，以下条件等价：
1. $T_A,T_B$ 同胚（不要求保持取向或底圆方向）；
2. $G_A,G_B$ 同构；
3. 存在 $P\in GL_2(\mathbb Z)$ 与 $\epsilon=\pm1$，使 $PA=B^\epsilon P$。

**证明。** 同胚当然给基本群同构。反过来由基本群同构先得一次同调自由秩相同；由上一节，要么都为恒等，要么都为非平凡迹二，要么迹都不为二。第三种由 (12.2) 得 (12.3)，第一种平凡；第二种由同构的挠群得到相同 $|k|$，故都共轭于同一个 $U_{|k|}$，此时可取 $\epsilon=1$。

最后假定 (12.3) 成立。仍用第五章的无限循环覆盖 $T^2\times\mathbb R$，其生成元为 $d_A(v,t)=(A^{-1}v,t+1)$。定义 $F(v,t)=(Pv,\epsilon t)$；由于 $P$ 是整数可逆矩阵，它在环面坐标上良定且是同胚。由 $PA^{-1}=B^{-\epsilon}P$ 直接得 $Fd_A=d_B^\epsilon F$，故 $F$ 跟随覆盖取商而给 $T_A\to T_B$ 的同胚；逆映射同样下降。$\square$

限制“无取向”是有意义的：$P$ 可以改变纤维取向，$\epsilon$ 可以改变底圆取向。定理用这个自由度给普通同胚判据，不声称对有取向同胚也可把两个符号任意挑选。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 取 $A=\begin{pmatrix}2&1\\1&1\end{pmatrix}$。直接从群生成关系说明每个 $\chi:G_A\to\mathbb Z$ 都是第二坐标投影的整数倍，不引用引理 12.1。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 比较 $A=\begin{pmatrix}2&1\\1&1\end{pmatrix}$ 与 $B=\begin{pmatrix}0&-1\\1&1\end{pmatrix}$ 的整系数同调。它们的映射环面同胚吗？

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 对 $A=\begin{pmatrix}4&3\\-3&-2\end{pmatrix}$ 找出一个明确的整数基，使矩阵化成 (12.4)，并计算一次同调。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 对 $A=\begin{pmatrix}2&1\\1&1\end{pmatrix}$，验证 $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ 满足 $JAJ^{-1}=A^{-1}$。由此构造一个改变三维取向的自同胚。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 若 $|\operatorname{tr}A|>2$，证明对任意整数 $m\ge2$，第五章的 $m$ 层底圆覆盖 $T_{A^m}\to T_A$ 的两个空间不相同胚。

</div>
