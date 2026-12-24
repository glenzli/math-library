# 第三十七章　分块消元与 Schur 补：消去一部分变量后还剩什么

线性方程组常常自然分成两组变量。有时第一组变量的方程已经容易求解，我们只想在第二组变量上建立一个等价的小系统。与逐个元素进行高斯消元相比，分块消元将同一组变量整体消去，可以同时读出矩阵的秩、行列式和二次型的惯性。Schur 补正是消去后剩下的矩阵。本章先在可逆主块上直接推导全部基本恒等式，然后处理半正定矩阵中主块奇异的情况，说明为什么必须检查交叉块的值域，而不能简单把普通逆替换成伪逆。

## 37.1 一次分块消元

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
这里的补不是随便删掉 $A$ 这一块后的 $D$；第二项精确记录了被消去变量对剩余方程产生的反馈。

**命题 37.1（分块消元恒等式）。** 有
$$
\begin{pmatrix}I_n&0\\-CA^{-1}&I_m\end{pmatrix}
M
\begin{pmatrix}I_n&-A^{-1}B\\0&I_m\end{pmatrix}
=\begin{pmatrix}A&0\\0&S\end{pmatrix}. \tag{37.1}
$$
特别地，$\operatorname{rank}M=n+\operatorname{rank}S$，$\det M=\det A\det S$，且 $M$ 可逆当且仅当 $S$ 可逆。

**证明。** 左乘消元矩阵将第二块行减去 $CA^{-1}$ 倍的第一块行，所得为 $\begin{pmatrix}A&B\\0&S\end{pmatrix}$；右乘再用第一块列消去右上块 $B$，得到 (37.1)。左右两个消元矩阵均可逆（把唯一非对角块改为相反数即为逆），且行列式均为一。因此秩与行列式可以从右端块对角矩阵直接读取，对角主块 $A$ 已可逆，于是整体可逆等价于 $S$ 可逆。$\square$

**例 37.2。** 对
$$
M=\begin{pmatrix}2&1\\3&4\end{pmatrix}
$$
取 $A=(2)$，得到 $S=4-3\cdot(1/2)\cdot1=5/2$。故 $\det M=2\cdot5/2=5$，与直接展开一致。若只保留 $D=4$，则误得行列式八。改变先消去的块会改变 Schur 补本身，但只要对应主块可逆，恢复全矩阵行列式的积公式仍然一致。

## 37.2 线性方程组与逆矩阵的恢复

考虑块线性方程组
$$
\begin{pmatrix}A&B\\C&D\end{pmatrix}
\binom{x}{y}=\binom{u}{v},
\qquad x,u\in\mathbb F^n,\quad y,v\in\mathbb F^m.
$$
由第一块方程 $Ax+By=u$ 得 $x=A^{-1}(u-By)$，代入第二块，得到
$$
Sy=v-CA^{-1}u . \tag{37.2}
$$
这给出原方程组的全部解和小系统解之间的双射：每个小系统的解 $y$ 唯一恢复 $x$，每个原系统的解也必须满足小系统。因此即使 $S$ 奇异，也可用此法精确判断方程是相容、无解还是多解。若求解许多不同的右端，共用的消元结构只需计算一次。

**命题 37.3（块逆矩阵）。** 在 $A,S$ 均可逆时，
$$
M^{-1}=
\begin{pmatrix}
A^{-1}+A^{-1}BS^{-1}CA^{-1}&-A^{-1}BS^{-1}\\
-S^{-1}CA^{-1}&S^{-1}
\end{pmatrix}. \tag{37.3}
$$

**证明。** 由 (37.2) 有 $y=-S^{-1}CA^{-1}u+S^{-1}v$。代回第一块方程得到
$$
x=(A^{-1}+A^{-1}BS^{-1}CA^{-1})u-A^{-1}BS^{-1}v.
$$
这是对任意右端 $(u,v)$ 的唯一解，两个线性表达式组成的系数块即为 (37.3)。$\square$

在实际求解中，$A^{-1}B$ 等符号表示解决多个右端的线性方程，公式的成立并不要求显式构造大逆矩阵。尤其当 $A$ 允许方便的分解时，直接应用线性求解通常更可取；本章的结论是精确代数等式，不另外声称某种计算实现的舍入误差界。

## 37.3 Hermitian 二次型中的消元和惯性

若 $\mathbb F=\mathbb C$，记 $*$ 为共轭转置，实数情形它就是转置。设 $M$ 为 Hermitian 矩阵，其块形式为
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

**证明。** 此时 (37.1) 的左消元矩阵正好是右消元矩阵的共轭转置，因此 (37.1) 是可逆合同变换，将 $H$ 化为 $\operatorname{diag}(A,S)$。Sylvester 惯性定律说明合同保持正、负、零特征值的数量，块对角矩阵的惯性逐块相加。正定和半正定判据也由这一惯性结论得到。$\square$

也可直接用配方法读出同一结论。对任意 $x\in\mathbb F^n,y\in\mathbb F^m$，
$$
\begin{pmatrix}x\\y\end{pmatrix}^{\!*}H
\begin{pmatrix}x\\y\end{pmatrix}
=(x+A^{-1}By)^*A(x+A^{-1}By)+y^*Sy.
$$
若 $A\succ0$，固定 $y$ 后逐 $x$ 取最小值，该最小值恰为 $y^*Sy$，并在 $x=-A^{-1}By$ 时取得。因此 $S$ 还是“消去第一组变量后的有效二次型”。若 $A$ 不正定，则可逆消元和惯性公式仍成立，但不能把第一项的临界点未经检查当成最小值。

## 37.4 主块奇异时额外的值域条件

对半正定 Hermitian 块 $A\succeq0$，记 $A^\dagger$ 为其 Moore–Penrose 伪逆：在正特征值方向取倒数，在零特征值方向取零。此时 $AA^\dagger=A^\dagger A$ 是到 $\operatorname{ran}A$ 的正交投影，$\operatorname{ran}A=(\ker A)^\perp$。这些性质直接由谱定理或第八、九章的伪逆定义得到。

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

**证明。** 首先若 $H\succeq0$，限制到 $(x,0)$ 的二次型，得 $A\succeq0$。对任意 $z\in\ker A$，向量 $w=(z,0)$ 满足 $w^*Hw=z^*Az=0$。半正定 Hermitian 矩阵的谱分解说明，零二次型向量只含零特征值方向，因而 $Hw=0$；读取第二块即 $B^*z=0$。于是 $B$ 的每个列向量与 $\ker A$ 正交，故 $\operatorname{ran}B\subseteq\operatorname{ran}A$。

现在假设前两项成立，用 $AA^\dagger B=B$，及其共轭转置 $B^*A^\dagger A=B^*$，直接验证
$$
\begin{pmatrix}I_n&0\\-B^*A^\dagger&I_m\end{pmatrix}
H
\begin{pmatrix}I_n&-A^\dagger B\\0&I_m\end{pmatrix}
=\operatorname{diag}(A,S_\dagger).
$$
这是可逆合同变换，其可逆性不要求 $A$ 本身可逆，因为消元矩阵是单位块三角矩阵。故惯性逐块相加，并且秩也逐块相加。半正定性等价于右端两个对角块都半正定。结合已经证明的必要值域条件，即得 (37.4) 的充要性。$\square$

值域条件必不可少。例如取 $A=(0),B=(1),D=(1)$。此时 $A^\dagger=0$，形式上的广义补为 $1$，半正定，但
$$
H=\begin{pmatrix}0&1\\1&1\end{pmatrix}
$$
的行列式为 $-1$，所以有一个正特征值与一个负特征值，绝非半正定。失败的正是 $B$ 的值域不包含在零矩阵的值域里。

另一方面，若 $(37.4)$ 的前两项成立，配方法仍然有效：
$$
(x,y)^*H(x,y)
=(x+A^\dagger By)^*A(x+A^\dagger By)+y^*S_\dagger y .
$$
因为 $A\succeq0$，固定 $y$ 时最小值为 $y^*S_\dagger y$，最小点集合是 $-A^\dagger By+\ker A$。这说明值域条件还承担确保被消去变量的二次型确实有下界的角色。

## 习题

<div data-mb-exercise="ch37-ex01">

**37.1** 对实矩阵 $M=\begin{pmatrix}2&1&0\\1&3&2\\0&2&4\end{pmatrix}$，取左上 $2\times2$ 主块为 $A$，计算 Schur 补、行列式和秩。

</div>

<div data-mb-exercise="ch37-ex02">

**37.2** 对系数矩阵 $\begin{pmatrix}2&1\\3&4\end{pmatrix}$，右端为 $(5,10)^\mathsf T$，用方程 (37.2) 先求第二个变量，再恢复第一个变量，并直接代回检验。

</div>

<div data-mb-exercise="ch37-ex03">

**37.3** 对实对称块矩阵 $H=\begin{pmatrix}-2&1\\1&3\end{pmatrix}$，取 $A=(-2)$。计算 Schur 补及整个矩阵惯性，说明为什么此处不能把消元解释为最小化第一组变量。

</div>

<div data-mb-exercise="ch37-ex04">

**37.4** 设 $A=\operatorname{diag}(2,0)$、$B=(2,0)^\mathsf T$、$D=(3)$，计算 $A^\dagger,S_\dagger$，判断整个块矩阵是否半正定及其秩和核，并解释为什么奇异主块不妨碍合同消元。

</div>

<div data-mb-exercise="ch37-ex05">

**37.5** 保持 $A=\operatorname{diag}(2,0)$、$D=(3)$，将 $B$ 改为 $(0,1)^\mathsf T$。计算形式上的广义补，证明整个 Hermitian 矩阵仍不是半正定，并用固定 $y=1$ 的二次型说明为何对第一组变量取下确界时会出问题。

</div>
