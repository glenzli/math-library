# 第五十四章　Ingleton 秩不等式：为什么线性表示的秩还要满足额外关系

拟阵的秩满足次模性，能解释两个集合合在一起时独立自由度为什么不会无限增加。然而，如果这些集合的元素真能用同一个向量空间中的列向量表示，就会产生比次模性更强的限制。关键是两个子空间的公共部分不只是一个维数，它本身还是一个子空间，可以同时与第三、第四个子空间取交。对这四份交叠仔细分解，便得到一个并非所有拟阵都满足的秩不等式。当差值为零时，还能逐项读出哪个公共空间已经被第三、第四个空间完全解释，以及哪些额外的商空间交叠实际上没有出现。

## 54.1 从子空间交写成秩表达式

设 $A,B,C,D$ 是同一个有限维向量空间中的子空间，允许互相重叠。定义
$$
 I(A;B)=\dim A+\dim B-\dim(A+B)=\dim(A\cap B).
$$
另定义条件交叠量
$$
 I(A;B\mid C)=\dim(A+C)+\dim(B+C)-\dim C-\dim(A+B+C).
$$
由维数公式，它等于 $\dim((A+C)\cap(B+C))-\dim C$，即在模掉 $C$ 的商空间中 $A,B$ 的像的交的维数。注意这个交未必就是原交 $A\cap B$ 在商空间中的像。

**定理（Ingleton 不等式）。** 对任意四个这样的子空间，
$$
 I(A;B)\le I(A;B\mid C)+I(A;B\mid D)+I(C;D).
$$

**证明。** 令 $U=A\cap B$。因为 $(U+C)\subseteq(A+C)\cap(B+C)$，得到
$$
 I(A;B\mid C)\ge\dim U-\dim(U\cap C).
$$
对 $D$ 同理。又有
$$
 \begin{aligned}
 \dim(U\cap C)+\dim(U\cap D)
 &=\dim((U\cap C)+(U\cap D))+\dim(U\cap C\cap D)\\
 &\le\dim U+\dim(C\cap D).
 \end{aligned}
$$
将前三条不等式合并，右侧三个交叠量之和至少为 $\dim U$，恰为 $I(A;B)$。整个证明只用线性空间维数公式，对任何底域都成立。

## 54.2 逐项写出非负的差与等号

可以将刚才证明再展开一步，使等号的含义完全可见。令
$$
 \begin{aligned}
 q_C&=\dim((A+C)\cap(B+C))-\dim(U+C),\\
 q_D&=\dim((A+D)\cap(B+D))-\dim(U+D).
 \end{aligned}
$$
二者都是非负整数，记录原交投影以外新出现的商空间交叠。Ingleton 不等式的右侧减左侧记为 $\Delta$，则
$$
 \begin{aligned}
 \Delta={}&q_C+q_D\\
 &+\big[\dim U-\dim((U\cap C)+(U\cap D))\big]\\
 &+\big[\dim(C\cap D)-\dim(U\cap C\cap D)\big].
 \end{aligned}
$$
由上一节的等式和不等式，四项都非负。故 $\Delta=0$ 当且仅当
$$
 \begin{gathered}
 (A+C)\cap(B+C)=U+C,\qquad
 (A+D)\cap(B+D)=U+D,\\
 U=(U\cap C)+(U\cap D),\qquad C\cap D\subseteq U.
 \end{gathered}
$$
前两条说商后没有额外的交，第三条说原交已经由落在 $C,D$ 中的部分生成，第四条说 $C,D$ 的公共部分没有超出原交。只检查其中一条并不足以断言等号成立。

例如在二维空间中取 $A=B$ 为整个空间，$C,D$ 为两条相互独立的坐标线，四条条件均成立，因而取等。反之，若 $A,B$ 分别为两条坐标线，$C$ 为它们的斜对角线而 $D=0$，则原交 $U=0$，但 $A+C=B+C$ 为整个空间，故 $q_C=1$、$\Delta=1$。这说明即使原来的交为零，模掉另一个空间以后仍可能出现额外交叠。

## 54.3 拟阵秩中的必要表示条件

若拟阵由向量列表示，给定任意元素子集 $A,B,C,D$，将它们分别换成所张成的子空间即可使用上述不等式。记 $AB=A\cup B$ 等，那么展开四份交叠量得到必须成立的秩条件
$$
 \begin{aligned}
 &r(AB)+r(AC)+r(AD)+r(BC)+r(BD)\\
 &\qquad\ge r(A)+r(B)+r(CD)+r(ABC)+r(ABD).
 \end{aligned}
$$
这个式子仅含拟阵秩，不需要预先知道表示矩阵。如果一个抽象拟阵在某四个子集上违反它，便不可能在任何域上有向量列表示。其作用是给出一个明确的否定证书；满足所有这类不等式本身，不被本章证明为足以构造表示。

下一章将直接构造一个满足全部拟阵秩公理、却违反这个不等式的八元素拟阵，从而区分线性独立结构与一般拟阵公理。

## 习题

<div data-mb-exercise="ch54-ex01">

在二维向量空间中，取 $A=\langle e_1\rangle$、$B=\langle e_2\rangle$、$C=\langle e_1+e_2\rangle$、$D=0$。分别计算四个交叠量及 Ingleton 差 $\Delta$。

</div>

<div data-mb-exercise="ch54-ex02">

取 $A=B$ 为二维全空间，$C,D$ 分别为两条坐标线。用四条等号条件及直接的维数计算两种办法核对 $\Delta=0$。

</div>

<div data-mb-exercise="ch54-ex03">

若 $C=D=0$，将 Ingleton 不等式及差值简化。解释在这种取值下什么时候等号成立。

</div>

<div data-mb-exercise="ch54-ex04">

设 $U=A\cap B$，且 $C,D\subseteq U$。证明 $\Delta=\dim U-\dim(C+D)$。由此给出此类情形下的完整等号条件。

</div>

<div data-mb-exercise="ch54-ex05">

若两个拟阵各自满足任意四子集的 Ingleton 秩不等式，证明它们的直和也满足。若其中一个拟阵有四子集违反不等式，说明这个违反怎样保留到直和。

</div>
