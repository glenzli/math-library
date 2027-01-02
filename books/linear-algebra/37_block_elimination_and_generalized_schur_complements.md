# 第三十七章　分块消元与广义 Schur 补

分块消元将线性系统的一组变量整体消去，在剩余变量上建立等价方程，其系数矩阵称为 Schur 补。本章推导可逆主块情形下的基本消元恒等式、秩与行列式公式、块逆公式及 Hermitian 矩阵的惯性分解，并给出主块奇异时广义 Schur 补的半正定充要条件。

## 37.1 分块消元恒等式及其推论

固定 $\mathbb F=\mathbb R$ 或 $\mathbb C$，设矩阵
$$
M=\begin{pmatrix}A&B\\C&D\end{pmatrix},
\qquad A\in\mathbb F^{n\times n},\quad B\in\mathbb F^{n\times m},
\quad C\in\mathbb F^{m\times n},\quad D\in\mathbb F^{m\times m},
$$
其中 $n,m\ge1$。先假设 $A$ 可逆。定义相对于固定主块 $A$ 的 Schur 补为
$$
S=D-CA^{-1}B\in\mathbb F^{m\times m}.
$$
Schur 补一般不等于直接删除主块 $A$ 后所得的 $D$；其修正项来自分块消元时变量间的耦合。

**命题 37.1（分块消元恒等式）。** 有
$$
\begin{pmatrix}I_n&0\\-CA^{-1}&I_m\end{pmatrix}
M
\begin{pmatrix}I_n&-A^{-1}B\\0&I_m\end{pmatrix}
=\begin{pmatrix}A&0\\0&S\end{pmatrix}. \tag{37.1}
$$
特别地，$\operatorname{rank}M=n+\operatorname{rank}S$，$\det M=\det A\det S$，且 $M$ 可逆当且仅当 $S$ 可逆。

**证明。** 左乘消元矩阵使第二块行减去 $CA^{-1}$ 倍的第一块行，所得为 $\begin{pmatrix}A&B\\0&S\end{pmatrix}$；再右乘以消去右上块 $B$，得到 (37.1)。左右两个消元矩阵均可逆（其逆由相应非对角块取相反数得到），且行列式均为一。因此原矩阵的秩与行列式可由右端块对角矩阵计算。由于 $A$ 可逆，故原矩阵可逆等价于 $S$ 可逆。$\square$

**例 37.2（分块行列式公式）。** 对
$$
M=\begin{pmatrix}2&1\\3&4\end{pmatrix}
$$
取 $A=(2)$，得到 $S=4-3\cdot(1/2)\cdot1=5/2$。故 $\det M=2\cdot5/2=5$，与直接展开一致。若错误地仅保留 $D=4$，则会得到错误的行列式值八。改变先消去的块会改变 Schur 补本身，但只要对应主块可逆，行列式的分解公式仍然成立。

## 37.2 分块线性方程组与块逆公式

考虑块线性方程组
$$
\begin{pmatrix}A&B\\C&D\end{pmatrix}
\binom{x}{y}=\binom{u}{v},
\qquad x,u\in\mathbb F^n,\quad y,v\in\mathbb F^m.
$$
由第一块方程 $Ax+By=u$ 得 $x=A^{-1}(u-By)$，代入第二块方程，得到
$$
Sy=v-CA^{-1}u . \tag{37.2}
$$
该消元建立原方程组解集与降维方程组解集之间的双射：降维系统的任一解 $y$ 唯一确定 $x$，原系统的任一解的第二分量也必满足降维方程。因此即使 $S$ 奇异，也可据此判定原系统无解、唯一解或有无穷多解。若求解许多不同的右端，与右端无关的消元数据可预先计算并复用。

**命题 37.3（块逆矩阵）。** 在 $A,S$ 均可逆时，
$$
M^{-1}=
\begin{pmatrix}
A^{-1}+A^{-1}BS^{-1}CA^{-1}&-A^{-1}BS^{-1}\\
-S^{-1}CA^{-1}&S^{-1}
\end{pmatrix}. \tag{37.3}
$$

**证明。** 由 (37.2) 有 $y=-S^{-1}CA^{-1}u+S^{-1}v$。代入第一块方程得到
$$
x=(A^{-1}+A^{-1}BS^{-1}CA^{-1})u-A^{-1}BS^{-1}v.
$$
这是对任意右端 $(u,v)$ 的唯一解，两个线性表达式的系数矩阵即为 (37.3)。$\square$

在实际求解中，$A^{-1}B$ 等符号表示求解具有多个右端的线性方程组，公式的成立并不要求显式构造大逆矩阵。尤其当 $A$ 已有适当的矩阵分解时，通常应直接求解方程组；本章的结论是精确代数等式，不涉及特定数值实现的舍入误差估计。

## 37.3 Hermitian 矩阵的惯性分解

若 $\mathbb F=\mathbb C$，记 $*$ 为共轭转置，在实数情形表示普通转置。对原分块矩阵 $M$，当其为 Hermitian 矩阵时另记为
$$
H=\begin{pmatrix}A&B\\B^*&D\end{pmatrix},
\qquad A=A^*,\ D=D^*.
$$
先设 $A$ 可逆，令 $S=D-B^*A^{-1}B$，它也是 Hermitian。

**命题 37.4（惯性与正定判据）。** 若 $A$ 可逆，则
$$
\operatorname{In}(H)=\operatorname{In}(A)+\operatorname{In}(S),
$$
其中惯性三元组逐项计数正、负、零特征值。特别地，$H\succ0$ 当且仅当 $A\succ0$ 且 $S\succ0$；在 $A\succ0$ 的前提下，$H\succeq0$ 当且仅当 $S\succeq0$。

**证明。** 此时 (37.1) 的左消元矩阵恰为右消元矩阵的共轭转置，因此 (37.1) 是可逆合同变换，将 $H$ 化为 $\operatorname{diag}(A,S)$。Sylvester 惯性定律表明可逆合同保持正、负、零特征值的数量，块对角矩阵的惯性逐块相加。正定和半正定判据也由这一惯性结论得到。$\square$

上述结论亦可由二次型配方得到。对任意 $x\in\mathbb F^n,y\in\mathbb F^m$，
$$
\begin{pmatrix}x\\y\end{pmatrix}^{\!*}H
\begin{pmatrix}x\\y\end{pmatrix}
=(x+A^{-1}By)^*A(x+A^{-1}By)+y^*Sy.
$$
若 $A\succ0$，对固定 $y$ 关于 $x$ 取最小值，最小值为 $y^*Sy$，并在 $x=-A^{-1}By$ 时取得。因此 $S$ 也是消去第一组变量所得二次型的系数矩阵。若 $A$ 不正定，则可逆消元和惯性公式仍成立，但不能据此断定第一项的临界点为最小点。

## 37.4 奇异主块的广义 Schur 补

对半正定 Hermitian 块 $A\succeq0$，记 $A^\dagger$ 为其 Moore–Penrose 伪逆：在正特征值对应的谱子空间上取倒数，在零特征空间上取零。此时 $AA^\dagger=A^\dagger A$ 是到 $\operatorname{ran}A$ 上的正交投影，$\operatorname{ran}A=(\ker A)^\perp$。这些性质直接由谱定理或第八、九章的伪逆定义得到。

**定理 37.5（广义 Schur 补的半正定判据）。** 对 Hermitian 块矩阵
$$
H=\begin{pmatrix}A&B\\ B^*&D\end{pmatrix}
$$
有 $H\succeq0$ 当且仅当同时满足
$$
A\succeq0,\qquad
\operatorname{ran}B\subseteq\operatorname{ran}A,\qquad
S_\dagger=D-B^*A^\dagger B\succeq0. \tag{37.4}
$$
在前两项成立时，即使第三项不假设，也有
$$
\operatorname{rank}H=\operatorname{rank}A+\operatorname{rank}S_\dagger,
\qquad \operatorname{In}(H)=\operatorname{In}(A)+\operatorname{In}(S_\dagger).
$$

**证明。** 首先若 $H\succeq0$，考察向量 $(x,0)$ 上的二次型，得 $A\succeq0$。对任意 $z\in\ker A$，向量 $w=(z,0)$ 满足 $w^*Hw=z^*Az=0$。半正定 Hermitian 矩阵的谱分解说明，二次型取零的向量属于零特征空间，因而 $Hw=0$；由第二分块得 $B^*z=0$。于是 $B$ 的每个列向量与 $\ker A$ 正交，故 $\operatorname{ran}B\subseteq\operatorname{ran}A$。

现在假设前两项成立，用 $AA^\dagger B=B$，及其共轭转置 $B^*A^\dagger A=B^*$，直接验证
$$
\begin{pmatrix}I_n&0\\-B^*A^\dagger&I_m\end{pmatrix}
H
\begin{pmatrix}I_n&-A^\dagger B\\0&I_m\end{pmatrix}
=\operatorname{diag}(A,S_\dagger).
$$
这是可逆合同变换，其可逆性不要求 $A$ 本身可逆，因为消元矩阵是单位块三角矩阵。故惯性与秩均可由各对角块的对应量相加得到。半正定性等价于右端两个对角块都半正定。结合已经证明的必要值域条件，即得 (37.4) 的充要性。$\square$

值域条件必不可少。例如取 $A=(0),B=(1),D=(1)$。此时 $A^\dagger=0$，形式上的广义补为 $1$，半正定，但
$$
H=\begin{pmatrix}0&1\\1&1\end{pmatrix}
$$
的行列式为 $-1$，所以有一个正特征值与一个负特征值，因而不是半正定矩阵。该例不满足值域包含条件，因为 $B$ 的值域不包含于零矩阵的值域。

另一方面，若 $(37.4)$ 的前两项成立，配方法仍然有效：
$$
(x,y)^*H(x,y)
=(x+A^\dagger By)^*A(x+A^\dagger By)+y^*S_\dagger y .
$$
因为 $A\succeq0$，固定 $y$ 时最小值为 $y^*S_\dagger y$，全部最小点组成的集合是 $-A^\dagger By+\ker A$。由此可见，值域条件保证对任意固定剩余变量，关于被消去变量的二次型具有有限最小值。

## 习题

<div data-mb-exercise="ch37-ex01">

**37.1** 对实矩阵 $M=\begin{pmatrix}2&1&0\\1&3&2\\0&2&4\end{pmatrix}$，取左上 $2\times2$ 主块为 $A$，计算 Schur 补、行列式和秩。

</div>

<div data-mb-exercise="ch37-ex02">

**37.2** 对系数矩阵 $\begin{pmatrix}2&1\\3&4\end{pmatrix}$，右端为 $(5,10)^\mathsf T$，用方程 (37.2) 先求第二个变量，再求第一个变量，并代入原方程验证。

</div>

<div data-mb-exercise="ch37-ex03">

**37.3** 对实对称块矩阵 $H=\begin{pmatrix}-2&1\\1&3\end{pmatrix}$，取 $A=(-2)$。计算 Schur 补及整个矩阵惯性，说明该消元为何不等价于对第一组变量最小化。

</div>

<div data-mb-exercise="ch37-ex04">

**37.4** 设 $A=\operatorname{diag}(2,0)$、$B=(2,0)^\mathsf T$、$D=(3)$，计算 $A^\dagger,S_\dagger$，判断整个块矩阵是否半正定及其秩和核，并解释为什么奇异主块不妨碍合同消元。

</div>

<div data-mb-exercise="ch37-ex05">

**37.5** 保持 $A=\operatorname{diag}(2,0)$、$D=(3)$，将 $B$ 改为 $(0,1)^\mathsf T$。计算形式上的广义补，证明整个 Hermitian 矩阵仍不是半正定，固定 $y=1$，求二次型关于第一组变量的下确界，并说明其与半正定性的关系。

</div>
