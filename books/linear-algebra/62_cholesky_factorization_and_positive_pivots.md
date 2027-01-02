# 第六十二章　Cholesky 分解与正定枢轴

上一章说明半正定矩阵可表示为矩阵与其伴随的乘积。若矩阵正定，则可指定正实对角的三角因子，其分解唯一。这就是 Cholesky 分解。本章从正定 Schur 补出发，利用分块矩阵证明分解的存在性与唯一性，给出逐列递推算法，并解释主子式、正枢轴、$LDL^*$ 分解与最小二乘中的 QR 分解之间的关系。最后处理半正定边界上的零枢轴，刻画零枢轴情形的规范三角因子。

## 62.1 正定矩阵的 Schur 补

固定底域 $\mathbb F=\mathbb R$ 或 $\mathbb C$，$A$ 是 $n\times n$ 的 Hermitian 正定矩阵，即对每个非零 $x\in\mathbb F^n$，$x^*Ax>0$。若 $n>1$，按第一行和第一列作分块
$$
A=\begin{pmatrix}a&b^*\\b&B\end{pmatrix},
$$
其中 $a$ 为正实数、$b$ 为 $(n-1)$ 维列向量，$B$ Hermitian。$a>0$ 由标准基向量 $e_1$ 对应的二次型严格为正得到。

定义 Schur 补
$$
S=B-\frac1a bb^*.
$$
该矩阵正定。对任意非零 $y\in\mathbb F^{n-1}$，取 $x=(-b^*y/a,y)^\mathsf T$（此处将一个标量与列向量合并成列向量），有 $x\ne0$，且配方得到 $x^*Ax=y^*Sy>0$。因此第一步消元产生正枢轴，并将分解问题转化为较低阶的正定矩阵分解。

相应的分块恒等式为
$$
A=
\begin{pmatrix}\sqrt a&0\\b/\sqrt a&I\end{pmatrix}
\begin{pmatrix}1&0\\0&S\end{pmatrix}
\begin{pmatrix}\sqrt a&b^*/\sqrt a\\0&I\end{pmatrix}.
$$
中间矩阵的右下正定块用于后续递推。

## 62.2 Cholesky 分解的存在与唯一性

**定理 62.1（Cholesky 分解）。** 任意 Hermitian 正定矩阵 $A\in\mathbb F^{n\times n}$ 均存在唯一的下三角矩阵 $L$，其所有对角元素为正实数，并满足
$$
A=LL^*.
$$
反过来，任意具有正实对角元素的下三角矩阵 $L$ 均确定正定矩阵 $LL^*$。

**证明。** 对 $n$ 归纳。若允许零阶矩阵，则 $n=0$ 时唯一的空矩阵分解满足结论。$n=1$ 时，由 $A=(a)$ 且 $a>0$，唯一因子为 $\sqrt a>0$。若 $n>1$，按前节作分块并取 $S$。$S$ 正定，由归纳假设存在唯一满足相应条件的下三角矩阵 $L_1$ 使 $S=L_1L_1^*$。令
$$
L=\begin{pmatrix}\sqrt a&0\\b/\sqrt a&L_1\end{pmatrix}.
$$
该矩阵下三角且对角元素严格为正，分块相乘得到 $LL^*=A$，因为右下块为 $bb^*/a+S=B$，故存在。

若另有满足条件的 $\widetilde L$，由左上元素 $A_{11}=|\widetilde L_{11}|^2$ 及其正实性，得 $\widetilde L_{11}=\sqrt a$。第一列的其余元素由 $A_{i1}=\widetilde L_{i1}\sqrt a$ 唯一决定为 $b/\sqrt a$。再比较右下块，剩余三角因子必须分解同一个 $S$，由归纳唯一性必等于 $L_1$。因此 $\widetilde L=L$。

反之，$L$ 的对角全非零，故可逆。对任意非零 $x$，
$$
x^*LL^*x=\|L^*x\|^2>0,
$$
所以 $LL^*$ 为 Hermitian 正定。$\square$

写 $R=L^*$，也有唯一上三角正实对角因子 $A=R^*R$，两种分解的三角因子互为伴随。

## 62.3 Cholesky 递推与前导主子式

比较矩阵元素 $A_{ij}=\sum_k L_{ik}\overline{L_{jk}}$。由于 $L$ 下三角，对 $j=1,\ldots,n$，在前 $j-1$ 列已知时可由下列递推式求得第 $j$ 列：
$$
\begin{aligned}
L_{jj}&=\sqrt{A_{jj}-\sum_{k=1}^{j-1}|L_{jk}|^2},\\
L_{ij}&=\frac{A_{ij}-\sum_{k=1}^{j-1}L_{ik}\overline{L_{jk}}}{L_{jj}},
\qquad j<i\le n.
\end{aligned}
\tag{62.1}
$$
平方根取正实分支。在正定情形，各平方根的被开方数严格为正，因为它是依次进行正定 Schur 补后的第一个对角元素；也可利用定理 62.1 的存在性，验证该递推唯一确定所需的正对角分解。因此分母均非零。

定义固定顺序下的前导主块 $A_j=(A_{ik})_{1\le i,k\le j}$，其行列式记为 $\Delta_j$，并设 $\Delta_0=1$。

**命题 62.2（枢轴与前导主子式）。** 若 $A$ 正定、$A=LL^*$，则对每个 $1\le j\le n$，
$$
\Delta_j=\prod_{k=1}^{j}L_{kk}^2>0,\qquad
L_{jj}^2=\frac{\Delta_j}{\Delta_{j-1}}.
$$

**证明。** 由于 $L$ 下三角，$A$ 的前导 $j$ 阶主块等于 $L$ 的前导 $j$ 阶主块 $L_j$ 与其伴随的乘积 $L_jL_j^*$（在前 $j$ 行中，后面的列为零）。故 $\det A_j=|\det L_j|^2=\prod_{k=1}^j L_{kk}^2$。每个因子严格正，第一式及正性成立；与前一主子式相除即得第二式。$\square$

**定理 62.3（Sylvester 正定判据）。** 一个 Hermitian 矩阵 $A$ 正定，当且仅当所有前导主子式 $\Delta_j>0$。

**证明。** 正定推出正主子式已由命题 62.2 得到。反之，使用数学归纳法：$n=1$ 时，唯一主子式即唯一对角元素，严格为正等价于正定；若允许 $n=0$，则两条件均空真。以下设 $n>1$。第一个主子式严格为正意味着第一个枢轴 $a>0$。将 $A$ 写成前述分块形式，形成 $S=B-bb^*/a$。一般分块恒等式 $\begin{pmatrix}1&0\\-b/a&I\end{pmatrix}A\begin{pmatrix}1&-b^*/a\\0&I\end{pmatrix}=\operatorname{diag}(a,S)$ 中，左右消元因子的行列式均为一。对每个 $1\le k<n$，将此恒等式应用于前导 $(k+1)$ 阶主块（相应截取 $b,B$），得到
$$
\Delta_{k+1}=a\det S_k,
$$
其中 $S_k$ 是 $S$ 的前导 $k$ 阶主块。由假设，$\det S_k=\Delta_{k+1}/a>0$。由归纳假设可得 $S$ 正定。对于任意列向量 $(u,y)^\mathsf T$，配方得到
$$
(u,y)^*A(u,y)
=a\left|u+\frac{b^*y}{a}\right|^2+y^*Sy.
$$
若非零向量满足 $y\ne0$，第二项严格正；若 $y=0,u\ne0$，第一项严格正。故 $A$ 正定。$\square$

该判据适用于 Hermitian 矩阵；一般非 Hermitian 矩阵不能直接应用该判据。

## 62.4 LDL* 分解及与 QR 分解的关系

取 Cholesky 因子 $L$ 的对角矩阵 $D_0=\operatorname{diag}(L_{11},\ldots,L_{nn})$，令 $M=LD_0^{-1}$。于是 $M$ 是单位下三角矩阵（每个对角元素为一），并有
$$
A=M D M^*,\qquad D=D_0^2.
$$
$D$ 正实对角矩阵，其第 $j$ 个对角元素为枢轴 $L_{jj}^2=\Delta_j/\Delta_{j-1}$。这是正定情形的 $LDL^*$ 形式。虽然上述构造通过 Cholesky 因子得到 $M,D$，但可直接计算 $M,D$ 而不使用平方根。写 $d_j=D_{jj}$，从 $A=MDM^*$ 的矩阵元素逐列得到 $d_j=A_{jj}-\sum_{k<j}d_k|M_{jk}|^2$，以及 $M_{ij}=(A_{ij}-\sum_{k<j}d_k M_{ik}\overline{M_{jk}})/d_j$（$i>j$）。由于已证明存在唯一正对角分解，每一步的 $d_j>0$ 且前列已知，故该递推唯一确定同一分解，只需加、减、乘、除与复共轭。其唯一性由 Cholesky 唯一性得到：若另有 $A=M'D'(M')^*$，$M'$ 单位下三角、$D'$ 正实对角，则 $M'\sqrt{D'}$ 为正实对角的下三角因子，必须与 $L$ 相等，由其对角元素确定 $D'$，继而确定 $M'$。

另一方面，设 $V\in\mathbb F^{m\times n}$ 满列秩。Gram–Schmidt 给出唯一的正实对角薄 QR 分解
$$
V=QR,\qquad Q^*Q=I_n,\qquad R\text{ 为上三角矩阵}.
$$
其 Gram 矩阵 $V^*V$ 正定，且
$$
V^*V=R^*Q^*QR=R^*R.
$$
故 $R$ 为 Gram 矩阵的上三角 Cholesky 因子。在相同的正对角约定下，两种分解的三角因子一致。另一方面，任何满足所述条件的薄 QR 分解均给出同一个正对角 Cholesky 因子 $R$，且 $R$ 可逆，因此 $Q=VR^{-1}$ 也唯一。这同时证明了薄 QR 分解的唯一性。前者分解原矩阵，后者分解其 Gram 矩阵。这一代数等价性不能保证形成 Gram 矩阵与直接 QR 算法具有相同的有限精度稳定性。

## 62.5 半正定矩阵的规范三角分解

若 $A$ 仅半正定，第一枢轴 $a=A_{11}$ 可能为零。此时 $b$ 必为零。事实上，若 $a=0$ 而 $b\ne0$，取某个 $y$ 满足 $b^*y\ne0$（如 $y=b$），则对首坐标 $u$ 有
$$
(u,y)^*A(u,y)=2\operatorname{Re}(\overline u\, b^*y)+y^*By.
$$
令 $u=-t\, b^*y$，$t>0$，右侧第一项为 $-2t|b^*y|^2$，对充分大的 $t$，该二次型为负，矛盾。因此若 $a=0$，第一行与第一列均为零。

**命题 62.4（半正定的规范三角分解）。** 任意 Hermitian 半正定矩阵 $A$ 都有一个下三角分解 $A=LL^*$，其中每个对角元素为非负实数，并满足规范条件：若 $L_{jj}=0$，则该列的所有对角以下元素也为零。在此规范条件下，因子唯一。

**证明。** 对矩阵阶数归纳。若首枢轴 $a>0$，按之前的 Schur 补配方，$S=B-bb^*/a$ 半正定（非零 $y$ 所对应的二次型现在可以为零）。递归分解 $S$，再依定理 62.1 中的分块公式构造 $L$。若首枢轴 $a=0$，上述论证给 $b=0$、$B$ 半正定，取第一列为零并递归分解 $B$，即可构造所需因子。归纳基 $n=1$ 时取非负平方根即可；若允许 $n=0$，唯一的空矩阵因子满足约定。

唯一性同样由归纳得到：第一个对角元素必为 $\sqrt a$。若为正，第一列的其余元素由 $b/\sqrt a$ 唯一确定，且剩余块必须分解 $S$；若为零，按规范条件第一列全零，剩余块必须分解 $B$。两种情形下剩余三角因子均唯一，故整个因子唯一。$\square$

若只要求下三角、对角非负而不要求零对角对应的整列为零，则不一定唯一。例如取
$$
A=\begin{pmatrix}0&0\\0&1\end{pmatrix}.
$$
对任意 $s\in[-1,1]$，
$$
L_s=\begin{pmatrix}0&0\\s&\sqrt{1-s^2}\end{pmatrix}
$$
都是实下三角、对角非负，且 $L_sL_s^\mathsf T=A$。由规范零列条件必有 $s=0$，故唯一确定因子 $L_0$。因此在半正定情形中，规范零列条件恢复了三角因子的唯一性。

## 习题

<div data-mb-exercise="ch62-ex01">

**62.1** 对 $A=\begin{pmatrix}4&2\\2&5\end{pmatrix}$，用第一步 Schur 补求 Cholesky 下三角因子，并直接验证乘积。

</div>

<div data-mb-exercise="ch62-ex02">

**62.2** 对 $A=\begin{pmatrix}1&2&0\\2&5&2\\0&2&5\end{pmatrix}$，计算三个前导主子式，判断正定性，求三个 Cholesky 正枢轴及完整因子。

</div>

<div data-mb-exercise="ch62-ex03">

**62.3** 对上一题的正定矩阵，构造单位下三角 $M$ 与正对角 $D$ 使 $A=MDM^\mathsf T$，并说明为什么 $M,D$ 在这些约定下唯一。

</div>

<div data-mb-exercise="ch62-ex04">

**62.4** 令 $V=\begin{pmatrix}1&1\\0&2\\0&0\end{pmatrix}$。直接用 Gram–Schmidt 计算薄 QR 分解，再求 $V^\mathsf TV$ 的上三角 Cholesky 因子，验证二者三角因子一致。

</div>

<div data-mb-exercise="ch62-ex05">

**62.5** 对半正定矩阵 $A=\begin{pmatrix}0&0&0\\0&4&2\\0&2&1\end{pmatrix}$，按规范零列规则计算下三角因子，并验证它的零对角列及全体乘积都满足命题 62.4。

</div>
