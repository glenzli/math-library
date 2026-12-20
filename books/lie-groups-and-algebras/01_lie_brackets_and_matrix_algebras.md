# 第一章　李括号与矩阵李代数

把两个矩阵依次作用在一个向量上，先做哪一步会不会影响结果？在实平面上，设一种变换把第二个坐标移到第一处，并把第二处置零；另一种变换把第一个坐标移到第二处，并把第一处置零。取第一条坐标轴上的一个非零向量。如果先做前一种变换，向量立刻变成零，第二步也救不回来。如果先做后一种变换，向量就先被送到另一条坐标轴，再被送回原处。两次用的是同样的变换，结果却不同。只说两种乘积不相等，还没有说明它们在各个向量上究竟差在哪里。这个差也可以用一个矩阵来记录。

**例题 1.1（两种次序，两种乘积）。** 设
$$
P=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
Q=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$
求 $PQ$、$QP$ 及其差，并比较两个乘积在列向量 $\binom{1}{0}$ 上的作用。

**解。** 对列向量，$PQ$ 表示先作用 $Q$，再作用 $P$。按行乘列得到
$$
PQ=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
QP=\begin{pmatrix}0&0\\0&1\end{pmatrix}.
$$
所以 $PQ$ 把 $\binom{1}{0}$ 送回自身，而 $QP$ 把它送到零向量。两种乘积的差为
$$
H:=PQ-QP=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$
在一般的列向量 $\binom{x}{y}$ 上，两个乘积给出 $\binom{x}{0}$ 和 $\binom{0}{y}$，它们的差正是 $H$ 给出的 $\binom{x}{-y}$。

## 从次序差到李括号

设 $\mathbb K$ 为 $\mathbb R$ 或 $\mathbb C$。对正整数 $n$，记 $M_n(\mathbb K)$ 为全体 $n\times n$ 的 $\mathbb K$ 矩阵组成的向量空间，加法与数乘逐项进行。

**定义 1.2（矩阵交换子）。** 对任意 $X,Y\in M_n(\mathbb K)$，称
$$
[X,Y]:=XY-YX
$$
为 $X$ 与 $Y$ 的交换子。

交换子为零，恰好表示 $XY=YX$。交换两个输入，差值就变号。还有一点同样重要：输出仍是一个同阶矩阵，所以可以拿它和第三个矩阵再取一次交换子。这样就有了嵌套的括号。三个矩阵可以按不同次序放进内层和外层，这些结果之间有什么关系？

李代数把括号本身当作基本运算。这样一来，即使一个向量空间里没有定义 $XY$ 这样的乘积，也仍然能问：括号能否按线性规则计算？交换输入会怎样？连续取括号又有什么规则？

**定义 1.3（实、复李代数）。** 设 $\mathfrak g$ 是 $\mathbb K$ 上的向量空间，其中 $\mathbb K=\mathbb R$ 或 $\mathbb C$。一个**李括号**是映射 $[\ ,\ ]:\mathfrak g\times\mathfrak g\to\mathfrak g$，对任意 $X,Y,Z\in\mathfrak g$ 和 $\alpha,\beta\in\mathbb K$ 满足以下条件：

**双线性。** 固定任一输入，括号对另一个输入是线性的：
$$
\begin{aligned}
[\alpha X+\beta Y,Z]&=\alpha[X,Z]+\beta[Y,Z],\\
[Z,\alpha X+\beta Y]&=\alpha[Z,X]+\beta[Z,Y].
\end{aligned}
$$

**反对称性。** $[X,Y]=-[Y,X]$。

**Jacobi 恒等式。**
$$
[X,[Y,Z]]+[Y,[Z,X]]+[Z,[X,Y]]=0.
$$

配有这样一个括号的 $\mathfrak g$ 称为实李代数或复李代数，分别对应 $\mathbb K=\mathbb R$ 或 $\mathbb C$。在复数情形，双线性要求从任一输入提出复标量时都不取共轭。

反对称性给出 $2[X,X]=0$。在这两个数域中都可以除以 $2$，因此 $[X,X]=0$。Jacobi 恒等式也有一种便于使用的写法：把第二项改写为 $-[Y,[X,Z]]$，第三项改写为 $-[[X,Y],Z]$，再移项得到
$$
[X,[Y,Z]]=[[X,Y],Z]+[Y,[X,Z]].
$$
固定 $X$ 后，左边是拿 $X$ 与整个内层括号配对；右边则分别处理内层的两个位置。特别地，如果 $[X,Y]$ 和 $[X,Z]$ 都为零，那么 $[X,[Y,Z]]$ 也为零。这不是把括号任意挪动的结合律，右边的两项都来自原来的恒等式。

## 矩阵交换子为什么是李括号

**命题 1.4（全矩阵的李代数）。** 对 $\mathbb K=\mathbb R$ 或 $\mathbb C$ 及任意正整数 $n$，$M_n(\mathbb K)$ 配上括号 $[X,Y]=XY-YX$，成为 $\mathbb K$ 上的李代数，记为 $\mathfrak{gl}_n(\mathbb K)$。

**证明。** 同阶方阵的乘积和差仍是同阶方阵，所以定义 1.2 的交换子确实取值于 $M_n(\mathbb K)$。下面逐条验证定义 1.3。用到的矩阵乘法规则是：乘法在两个因子的位置上都对加法分配、与数乘相容，并且满足 $(XY)Z=X(YZ)$。

任取 $X,Y,Z\in M_n(\mathbb K)$ 及 $\alpha,\beta\in\mathbb K$。展开两种线性组合：
$$
\begin{aligned}
[\alpha X+\beta Y,Z]
&=(\alpha X+\beta Y)Z-Z(\alpha X+\beta Y)\\
&=\alpha XZ+\beta YZ-\alpha ZX-\beta ZY\\
&=\alpha[X,Z]+\beta[Y,Z],\\[2pt]
[Z,\alpha X+\beta Y]
&=Z(\alpha X+\beta Y)-(\alpha X+\beta Y)Z\\
&=\alpha ZX+\beta ZY-\alpha XZ-\beta YZ\\
&=\alpha[Z,X]+\beta[Z,Y].
\end{aligned}
$$
这就给出双线性。反对称性来自
$$
[Y,X]=YX-XY=-(XY-YX)=-[X,Y].
$$

再展开 Jacobi 恒等式中的三个嵌套括号。由矩阵乘法的结合律，三个因子的乘积可以省去括号，但必须保留次序：
$$
\begin{aligned}
[X,[Y,Z]]
&=X(YZ-ZY)-(YZ-ZY)X\\
&=XYZ-XZY-YZX+ZYX,\\
[Y,[Z,X]]
&=Y(ZX-XZ)-(ZX-XZ)Y\\
&=YZX-YXZ-ZXY+XZY,\\
[Z,[X,Y]]
&=Z(XY-YX)-(XY-YX)Z\\
&=ZXY-ZYX-XYZ+YXZ.
\end{aligned}
$$
相加时，$XYZ$、$XZY$、$YZX$、$ZYX$、$YXZ$、$ZXY$ 这六种次序各出现一次正号、一次负号。同一次序的项逐对抵消，和为零。这里不要求不同次序的乘积彼此不同，也没有把任何两个因子交换位置。至此，定义 1.3 的三条条件都已验证。

当 $n=1$ 时，矩阵乘法就是标量乘法，所有交换子都为零。这仍然是李代数。定义要求括号遵守规则，并不要求存在一对元素使括号非零。

## 哪些子空间能沿用原来的括号

在全矩阵空间里，交换子总有地方可放。如果只允许某种形状的矩阵，例如左下角为零的二阶矩阵，就要再查一步：取完括号后，这种形状还在不在？线性子空间已经对加法和数乘封闭，但这两种运算都不涉及矩阵相乘，不能用它们替代这一步检查。

**定义 1.5（子代数）。** 设 $\mathfrak g$ 是 $\mathbb K$ 上的李代数，$\mathfrak h$ 是它的 $\mathbb K$-线性子空间。若对任意 $X,Y\in\mathfrak h$ 都有 $[X,Y]\in\mathfrak h$，就称 $\mathfrak h$ 为 $\mathfrak g$ 的**李子代数**，简称子代数。

不必在 $\mathfrak h$ 里重新展开一遍 Jacobi 恒等式。封闭性保证嵌套括号的中间结果和最终结果都在 $\mathfrak h$ 里；定义 1.3 的等式在 $\mathfrak g$ 中已经成立，而子空间沿用相同的线性运算和零向量，所以这些等式在 $\mathfrak h$ 中仍成立。反过来，如果不封闭，原括号就不能限制成一个从 $\mathfrak h\times\mathfrak h$ 到 $\mathfrak h$ 的运算。

**例题 1.6（二阶上三角矩阵）。** 设 $\mathfrak b$ 为全体实二阶上三角矩阵。求其中任意两个矩阵的括号，判断 $\mathfrak b$ 是否为 $\mathfrak{gl}_2(\mathbb R)$ 的子代数。

**解。** 左下角为零的条件在加法和数乘下保留，零矩阵也满足它，故 $\mathfrak b$ 是线性子空间。任取
$$
X=\begin{pmatrix}a&b\\0&d\end{pmatrix},\qquad
Y=\begin{pmatrix}p&q\\0&r\end{pmatrix}.
$$
两种乘法分别给出
$$
XY=\begin{pmatrix}ap&aq+br\\0&dr\end{pmatrix},\qquad
YX=\begin{pmatrix}pa&pb+qd\\0&rd\end{pmatrix}.
$$
对角项相减为零，右上角相减后得到
$$
[X,Y]=\bigl((a-d)q-(p-r)b\bigr)P,
$$
其中 $P$ 如例题 1.1。结果仍在 $\mathfrak b$ 中，故由定义 1.5，$\mathfrak b$ 是子代数。实际上，括号总落在更窄的直线 $\mathbb R P$ 上，但未必为零：取 $X=H$、$Y=P$，上式给出 $[H,P]=2P$。

**例题 1.7（两种不能省略的检查）。** 在 $\mathfrak{gl}_2(\mathbb R)$ 中，判断 $U=\operatorname{span}_{\mathbb R}\{P,Q\}$ 和 $S=\{0,I_2\}$ 是否为子代数。这里 $P,Q$ 如例题 1.1，$I_2$ 是二阶单位矩阵。

**解。** $U$ 是线性子空间，其中每个矩阵的对角项都为零。但例题 1.1 给出 $[P,Q]=H$，而 $H$ 的对角项不为零。所以 $U$ 不满足定义 1.5 的括号封闭条件。

$S$ 中任意两个元素的括号都为零，因为零矩阵和单位矩阵都与所有矩阵交换。所以 $S$ 对括号封闭。但 $2I_2\notin S$，它不是实线性子空间，也就不是子代数。

## 理想：允许一个输入来自整个空间

子代数的封闭性只检验内部的配对。如果把其中一个输入固定在小空间里，另一个输入却可以在大空间中任取，结果是否仍留在小空间？这就要求一种更强的封闭性。

**定义 1.8（理想）。** 设 $\mathfrak g$ 是 $\mathbb K$ 上的李代数，$\mathfrak i$ 是它的 $\mathbb K$-线性子空间。若对任意 $X\in\mathfrak g$、$Y\in\mathfrak i$ 都有 $[X,Y]\in\mathfrak i$，就称 $\mathfrak i$ 为 $\mathfrak g$ 的**理想**。

由定义 1.3 的反对称性，改为要求 $[Y,X]\in\mathfrak i$ 是等价的。定义 1.8 中取 $X\in\mathfrak i$，就得到定义 1.5 的条件，所以理想一定是子代数。这里不要求 $\mathfrak i$ 是真子空间：$\mathfrak g$ 本身是理想，$\{0\}$ 也是理想，因为双线性给出 $[X,0]=0$。

**例题 1.9（同一条直线，两种环境）。** 判断 $\mathfrak n=\mathbb R P$ 是否为 $\mathfrak b$ 的理想，是否为 $\mathfrak{gl}_2(\mathbb R)$ 的理想。其中 $\mathfrak b$ 如例题 1.6。

**解。** 对任意 $X=\begin{pmatrix}a&b\\0&d\end{pmatrix}\in\mathfrak b$ 和 $tP\in\mathfrak n$，例题 1.6 的公式给出
$$
[X,tP]=(a-d)tP\in\mathfrak n.
$$
因此按定义 1.8，$\mathfrak n$ 是 $\mathfrak b$ 的理想。换到全矩阵空间后，$\mathfrak n$ 仍是子代数，因为两边都取自 $\mathfrak n$ 时，括号并没有改变。但现在可以取第一个输入为 $Q$。由例题 1.1，$[Q,P]=-H\notin\mathfrak n$，所以 $\mathfrak n$ 不是 $\mathfrak{gl}_2(\mathbb R)$ 的理想。改变的是定义中第一个输入的取值范围，而不是直线本身。

## 迹零矩阵：不必算出整个交换子

对于高阶矩阵，逐项求出交换子再检查结果，往往多做了计算。如果子空间由一个标量条件给出，可以只检查那个条件。对 $X=(x_{ij})\in M_n(\mathbb K)$，迹是对角项之和 $\operatorname{tr}X=\sum_{i=1}^n x_{ii}$。从逐项加法和数乘可得
$$
\operatorname{tr}(\alpha X+\beta Y)
=\alpha\operatorname{tr}X+\beta\operatorname{tr}Y.
$$
迹为零不要求每个对角项都为零。例如，例题 1.1 的 $H$ 不在例题 1.7 的 $U$ 里，但它的迹是 $1+(-1)=0$。如果把条件从“每项为零”放宽到“和为零”，恰好能留下这个交换子。

**命题 1.10（迹零矩阵构成理想）。** 设 $\mathbb K=\mathbb R$ 或 $\mathbb C$，$n$ 为正整数。对任意 $X,Y\in M_n(\mathbb K)$，有 $\operatorname{tr}[X,Y]=0$。因此，迹零矩阵组成的子空间
$$
\mathfrak{sl}_n(\mathbb K)
=\{Y\in M_n(\mathbb K):\operatorname{tr}Y=0\}
$$
是 $\mathfrak{gl}_n(\mathbb K)$ 的理想，因而也是它的子代数。

**证明。** 任取 $X=(x_{ij})$、$Y=(y_{ij})\in M_n(\mathbb K)$。由矩阵乘法的分量公式 $(XY)_{ij}=\sum_{k=1}^n x_{ik}y_{kj}$，
$$
\begin{aligned}
\operatorname{tr}(XY)
&=\sum_{i=1}^n\sum_{j=1}^n x_{ij}y_{ji}\\
&=\sum_{j=1}^n\sum_{i=1}^n y_{ji}x_{ij}
=\operatorname{tr}(YX).
\end{aligned}
$$
中间一步只交换了有限求和的顺序和每个标量乘积中两个数的次序，并没有把 $XY$ 当成 $YX$。再用迹的线性，得到 $\operatorname{tr}(XY-YX)=0$。

迹零矩阵包含零矩阵，并由迹的线性对加法和数乘封闭，因而是线性子空间。命题 1.4 给出环境李代数 $\mathfrak{gl}_n(\mathbb K)$。现在任取 $X\in\mathfrak{gl}_n(\mathbb K)$ 和 $Y\in\mathfrak{sl}_n(\mathbb K)$，刚证明的等式给出 $[X,Y]\in\mathfrak{sl}_n(\mathbb K)$。由于这里没有要求 $X$ 也迹零，得到的是定义 1.8 的理想条件，而不只是定义 1.5 的子代数条件。

当 $n=1$ 时，迹就是矩阵的唯一条目，所以 $\mathfrak{sl}_1(\mathbb K)=\{0\}$。对每个 $n\ge 1$，$n$ 阶单位矩阵 $I_n$ 的迹是 $n$，在所取数域中不为零，因此迹零条件确实排除了一些矩阵。

**例题 1.11（补回缺少的方向）。** 在 $\mathfrak{gl}_2(\mathbb R)$ 中，找出包含 $P,Q$ 的最小子代数，也就是一个含有 $P,Q$、又包含于每个这类子代数的子代数。它是否对普通矩阵乘法也封闭？

**解。** 由例题 1.1 和定义 1.5，任何包含 $P,Q$ 的子代数都必须包含 $[P,Q]=H$，因此也包含所有线性组合
$$
aH+bP+cQ=\begin{pmatrix}a&b\\c&-a\end{pmatrix},
\qquad a,b,c\in\mathbb R.
$$
这些恰好是全部实二阶迹零矩阵。另一方面，命题 1.10 说明 $\mathfrak{sl}_2(\mathbb R)$ 本身就是子代数，且它含有 $P,Q$，所以它就是所求的最小子代数。

它不对普通矩阵乘法封闭：例题 1.1 中的 $PQ$ 和 $QP$ 的迹都是 $1$，两者都不在这个空间内。留下来的是两者的差，而不是两个乘积本身。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 设
$$
X=\begin{pmatrix}1&2\\0&3\end{pmatrix},\qquad
Y=\begin{pmatrix}2&0\\1&1\end{pmatrix}.
$$
计算 $XY$、$YX$ 及 $[X,Y]$，并判断 $\operatorname{span}_{\mathbb R}\{X,Y\}$ 是否为 $\mathfrak{gl}_2(\mathbb R)$ 的子代数。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 在实向量空间 $\mathbb R^3$ 的标准基 $e_1,e_2,e_3$ 上规定
$$
[e_1,e_2]=e_1,\qquad [e_2,e_3]=e_2,\qquad [e_3,e_1]=e_3.
$$
同一下标的括号规定为零，反序的括号规定为相应结果的负值，再将此运算双线性地延拓到所有向量。验证所得运算反对称，并判断它是否为李括号。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 设 $\mathfrak g$ 是 $\mathbb K$ 上的李代数，固定 $T\in\mathfrak g$。证明
$$
\mathfrak c_T=\{X\in\mathfrak g:[T,X]=0\}
$$
是 $\mathfrak g$ 的子代数。再取 $\mathfrak g=\mathfrak{gl}_2(\mathbb R)$、$T=P$，写出此时的 $\mathfrak c_P$，并判断它是否为理想。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 对例题 1.6 中的实上三角矩阵李代数 $\mathfrak b$，证明每个一维线性子空间都是子代数，并找出其中所有作为 $\mathfrak b$ 的理想的一维子空间。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 设 $\mathbb K=\mathbb R$ 或 $\mathbb C$，$n$ 是正整数。证明每个 $X\in M_n(\mathbb K)$ 都能唯一写成 $X=X_0+\lambda I_n$，其中 $X_0\in\mathfrak{sl}_n(\mathbb K)$、$\lambda\in\mathbb K$。若 $Y=Y_0+\mu I_n$ 是同样的分解，证明 $[X,Y]=[X_0,Y_0]$，并说明 $n=1$ 时两部分各是什么。

</div>
