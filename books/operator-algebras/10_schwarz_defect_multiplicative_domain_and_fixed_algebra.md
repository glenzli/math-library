# 第十章　Schwarz 缺陷、乘法域与固定代数

一个完全正映射允许我们先分开处理两个观测量，再在输出端把它们相乘。但这个结果一般不同于先相乘再输入。要分辨哪些条目没有这种误差，只验一条平方等式还不够；复矩阵有两种平方次序。把第三章的等距压缩重新展开，误差恰是一个平方范数，并能读出两个等号同时成立的意义。

## 10.1　亏掉的部分在等距像之外

令 $\Phi:M_n\to M_m$ 为含幺完全正映射。由第三章定理 3.6 的 Kraus 表示，可写
$$
\Phi(A)=\sum_{j=1}^s L_j^* A L_j,\qquad
L_j:\mathbb C^m\to\mathbb C^n,\qquad \sum_jL_j^*L_j=I_m .
$$
取环境的一组正交归一基 $f_j$，令 $Vx=\sum_j L_j x\otimes f_j$；$V$ 为等距映射。记 $\pi(A)=A\otimes I_s$、$P=VV^*$，于是 $\Phi(A)=V^*\pi(A)V$，而 $P$ 是到 $\operatorname{ran}V$ 的正交投影。

**引理 10.1（Schwarz 缺陷）。** 对所有 $A,B\in M_n$，
$$
\Phi(A^*B)-\Phi(A)^*\Phi(B)
=V^*\pi(A)^*(I-P)\pi(B)V .
\tag{10.1}
$$
特别地，$\Phi(A^*A)\ge \Phi(A)^*\Phi(A)$，并且等号当且仅当 $(I-P)\pi(A)V=0$。

**证明。** 用 $\pi(A^*B)=\pi(A)^*\pi(B)$ 将前项写为 $V^*\pi(A)^*\pi(B)V$；后项在中间多出 $VV^*=P$，相减就是 (10.1)。令 $B=A$，右边是 $T^*T$，其中 $T=(I-P)\pi(A)V$，因为 $I-P$ 是正交投影。$T^*T\ge0$，且它为零恰在 $T=0$ 时。$\square$

## 10.2　两个等号等价于两侧都能穿过映射

**定理 10.2（乘法域）。** 对 $A\in M_n$，下列条件等价：

1. $\Phi(A^*A)=\Phi(A)^*\Phi(A)$，且 $\Phi(AA^*)=\Phi(A)\Phi(A)^*$。
2. $\pi(A)$ 与 $P$ 交换。
3. 对每个 $B\in M_n$，$\Phi(AB)=\Phi(A)\Phi(B)$，且 $\Phi(BA)=\Phi(B)\Phi(A)$。

满足它们的全体 $A$ 构成含幺星子代数，称为 $\Phi$ 的**乘法域**。$\Phi$ 限制到该域是星同态，其值不一定等于 $A$ 自身。

**证明。** 第一个等号由引理 10.1 等价于 $\pi(A)$ 保持 $\operatorname{ran}V$，第二个等号等价于 $\pi(A)^*$ 也保持该空间。后一个保持性等价于 $\pi(A)$ 保持其正交补：对 $x\perp\operatorname{ran}V$ 和 $y\in\operatorname{ran}V$，$\langle\pi(A)x,y\rangle=\langle x,\pi(A)^*y\rangle=0$。两个空间均不变正是 $[P,\pi(A)]=0$。若交换，则在
$$
\Phi(AB)=V^*\pi(A)\pi(B)V,\qquad
\Phi(A)\Phi(B)=V^*\pi(A)P\pi(B)V
$$
中，可把 $P$ 移到左端用 $V^*P=V^*$ 消去；另一顺序同理，用 $PV=V$。最后，第三项分别取 $B=A^*$，便给两个等号（Kraus 形式保证保伴随）。与固定投影 $P$ 交换的算子对乘法和伴随封闭，取其在 $\pi$ 下的原像即得含幺星子代数；第三项给限制上的乘法性。$\square$

**例 10.3（含幺酉平均的乘法域）。** 若 $M_n$ 上的 $\Phi$ 有形式
$$
\Phi(A)=\sum_j p_j U_j^* A U_j,\qquad
p_j>0,\ \sum_j p_j=1,\ U_j\text{ 酉},
$$
则乘法域恰是与所有 $U_j U_1^*$ 交换的矩阵。确实，取 $L_j=\sqrt{p_j}U_j$；若 $(I-P)\pi(A)V=0$，则 $\pi(A)V=V\Phi(A)$，在各环境坐标上得到 $A U_j=U_j\Phi(A)$，故所有 $U_j^* A U_j$ 相等。反过来，若这些共轭值相等，它们的平均就是同一个值，故 $A$ 及 $A^*$ 均满足相应的等号。将相等条件与 $j=1$ 的值比较并移项，正是 $[A,U_jU_1^*]=0$。这也说明单个酉共轭的乘法域为何是整个矩阵代数，尽管它并不固定每个矩阵。

## 10.3　保迹为什么使固定空间成为代数

**定理 10.4（固定空间与 Kraus 交换子）。** 设 $\Phi:M_n\to M_n$ 含幺、完全正且保迹。则
$$
\operatorname{Fix}(\Phi)
=\{A:[A,L_j]=[A,L_j^*]=0\text{ 对每个 }j\},
\tag{10.2}
$$
其中 $L_j$ 是上面约定方向的任一 Kraus 族。因此固定空间是含幺星子代数，而且包含在乘法域中。

**证明。** 若 $\Phi(A)=A$，引理 10.1 给 $\Phi(A^*A)-A^*A\ge0$。保迹使这个正矩阵的迹为零，故它为零（逐个非负特征值相加）。对 $A^*$ 同理，故 $A$ 在乘法域。现在 $(I-P)\pi(A)V=0$ 且 $\Phi(A)=A$，合起来给
$$
\pi(A)V=V V^*\pi(A)V=V\Phi(A)=VA .
$$
逐环境坐标比较，得 $A L_j=L_j A$。对 $A^*$ 作同样比较再取伴随，得 $AL_j^*=L_j^*A$。反过来，若这些交换关系成立，则 $\Phi(A)=\sum_j L_j^*L_j A=A$。于是得到 (10.2)，且交换子对乘法与伴随封闭。$\square$

**反例 10.5（只含幺而不保迹时）。** 在 $M_3$ 取
$$
\Phi(A)=\operatorname{diag}\bigl(A_{11},A_{22},(A_{11}+A_{22})/2\bigr).
$$
用 $L_j=E_{11},E_{22},E_{13}/\sqrt2,E_{23}/\sqrt2$ 便看出它含幺、完全正。但 $E_{33}$ 被送到零，所以不保迹。它的固定空间是 $\operatorname{diag}(a,b,(a+b)/2)$ 的全体；例如 $\operatorname{diag}(1,0,1/2)$ 固定，其平方 $\operatorname{diag}(1,0,1/4)$ 却不固定。因此，单说「固定空间」不足以推出乘法封闭，定理中消去缺陷，靠的是一个在映射下不变、对每个非零正矩阵都取正值的泛函。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 对压缩 $\Phi:M_2\to\mathbb C$，$\Phi(A)=A_{11}$，用 $A=E_{12}$ 给出一条 Schwarz 等式成立、另一条不成立的反例。再求此映射的完整乘法域。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 在 $M_2$ 取
$$
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix},\qquad
\Phi(A)=\tfrac12(XAX+YAY).
$$
分别求乘法域和固定代数，并写出 $\Phi$ 在乘法域上的实际作用。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 回到第三章例 3.10 的对偶映射 $\Phi_p^\vee$。用它的两项 Kraus 矩阵，分别求 $p=0$、$0<p<1$、$p=1$ 时的乘法域。不要假设 $\Phi_p^\vee$ 保迹。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 若不要求 $\Phi$ 保迹，而要求存在正定密度矩阵 $H$ 使 $\omega_H(A)=\operatorname{Tr}(HA)$ 满足 $\omega_H\circ\Phi=\omega_H$，证明定理 10.4 的结论依然成立。再说明当 $p>0$ 时，练习 10.3 的映射不可能有这样的 $H$。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 对第九章的保迹条件期望 $E_{\mathcal B}$，证明仅一条等式 $E_{\mathcal B}(A^*A)=E_{\mathcal B}(A)^*E_{\mathcal B}(A)$ 就足以推出 $A\in\mathcal B$。说明其乘法域与固定代数为何相同。

</div>
