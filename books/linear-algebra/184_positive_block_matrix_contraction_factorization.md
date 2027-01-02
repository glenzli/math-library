# 第一百八十四章　半正定块矩阵的收缩因子分解与秩公式

半正定块矩阵的对角块确定各分量的二次型，非对角块确定交叉项。第37章给出了允许主块奇异的广义 Schur 补判据；本章给出相应的收缩因子分解。通过交叉项的 Cauchy–Schwarz 型不等式建立分解，并由归一化交叉块的奇异值计算整体矩阵的秩。

## 184.1 块矩阵半正定性与交叉项不等式

设 $A\in\mathbb C^{n\times n}$、$D\in\mathbb C^{m\times m}$ 均为 Hermitian 半正定矩阵，$X\in\mathbb C^{n\times m}$，并定义
$$
H=\begin{pmatrix}A&X\\X^*&D\end{pmatrix}.
\tag{184.1}
$$
两个主块允许具有不同尺寸。若 $H\succeq0$，任意 $u\in\mathbb C^n$、$v\in\mathbb C^m$ 确定从 $\mathbb C^2$ 到直和空间的线性映射 $(\alpha,\beta)^{\mathsf T}\mapsto(\alpha u,\beta v)^{\mathsf T}$，由 $H$ 经该映射合同变换得到半正定的二阶矩阵
$$
\begin{pmatrix}
u^*Au&u^*Xv\\
v^*X^*u&v^*Dv
\end{pmatrix}.
$$
因此其行列式非负，即
$$
|u^*Xv|^2\le (u^*Au)(v^*Dv).
\tag{184.2}
$$

反过来，若 (184.2) 对所有 $u,v$ 都成立，则
$$
\begin{aligned}
\begin{pmatrix}u\\v\end{pmatrix}^{*}H\begin{pmatrix}u\\v\end{pmatrix}
&=u^*Au+v^*Dv+2\operatorname{Re}(u^*Xv)\\
&\ge u^*Au+v^*Dv-2\sqrt{u^*Au}\sqrt{v^*Dv}\\
&=(\sqrt{u^*Au}-\sqrt{v^*Dv})^2\ge0.
\end{aligned}
$$
所以 $H\succeq0$。这就是块矩阵半正定性与交叉 Cauchy–Schwarz 界的等价性。特别地，若 $u\in\ker A$，则 $u^*Xv=0$ 对所有 $v$ 成立，故 $\ker A\subseteq\ker X^*$、$\operatorname{im}X\subseteq\operatorname{im}A$。同理 $\ker D\subseteq\ker X$。这两项约束在对角块奇异时不可省略。

## 184.2 收缩因子与唯一的归一化交叉块

记 $A^{+1/2}=(A^{1/2})^+$，类似地定义 $D^{+1/2}$。由谱分解可知
$$
P_A=A^{1/2}A^{+1/2}=A^{+1/2}A^{1/2},\qquad
P_D=D^{1/2}D^{+1/2}
$$
分别是到 $\operatorname{im}A$ 与 $\operatorname{im}D$ 的正交投影。

**定理 184.1（半正定块矩阵的收缩因子判据）。** 对 (184.1) 所定义的矩阵，有
$$
H\succeq0\quad\Longleftrightarrow\quad
X=A^{1/2}K D^{1/2}\text{ 对某 }\|K\|_2\le1\text{ 成立}.
\tag{184.3}
$$
其中 $K$ 的尺寸为 $n\times m$。若存在此分解，则
$$
K_0=A^{+1/2} X D^{+1/2}
\tag{184.4}
$$
也是收缩因子，且为唯一满足 $P_A K_0 P_D=K_0$ 的因子。

**证明。** 若 $H\succeq0$，由上一节的结论，$\operatorname{im}X\subseteq\operatorname{im}A$ 且 $X$ 在 $\ker D$ 上取零值。故 $X=P_A X P_D$，所以 $A^{1/2}K_0D^{1/2}=X$。又由伪平方根的谱定义，$P_A A^{+1/2}=A^{+1/2}$ 及 $D^{+1/2}P_D=D^{+1/2}$，直接得到 $P_A K_0P_D=K_0$，即所需支持条件。对于任意 $a\in\mathbb C^n,b\in\mathbb C^m$，在 (184.2) 中代入 $u=A^{+1/2}a,v=D^{+1/2}b$，有
$$
|a^*K_0 b|^2\le(a^*P_A a)(b^*P_D b)\le\|a\|_2^2\|b\|_2^2.
$$
对固定 $b$，取 $a=K_0 b$（若该向量为零则结论已成立），可得 $\|K_0 b\|_2\le\|b\|_2$，故 $\|K_0\|_2\le1$。

反之，若 $X=A^{1/2}K D^{1/2}$ 且 $K$ 为收缩，则
$$
|u^*Xv|
\le\|A^{1/2}u\|_2\|K D^{1/2}v\|_2
\le\sqrt{u^*Au}\sqrt{v^*Dv}.
$$
故交叉项不等式 (184.2) 成立，由上一节的结论推出 $H\succeq0$。最后若某一因子 $K$ 还满足 $P_A K P_D=K$，在分解两侧分别乘相应伪平方根，得到 $A^{+1/2}X D^{+1/2}=P_A K P_D=K$，即唯一性。$\square$

例如 $A=D=I_n$ 时，这一定理说
$$
\begin{pmatrix}I_n&K\\K^*&I_n\end{pmatrix}\succeq0
\quad\Longleftrightarrow\quad
\|K\|_2\le1.
$$
也可直接由普通 Schur 补得到 $I_n-K^*K\succeq0$。定理184.1将判据推广到任意半正定主块，归一化因子在对应核方向上取零。

## 184.3 归一化交叉块的奇异值与秩公式

记 $r=\operatorname{rank}A$、$s=\operatorname{rank}D$，令 $H\succeq0$，并使用 (184.4) 的 $K_0$。其非零奇异值均至多1。设 $k$ 为其等于1的奇异值的个数，计入重数。

**定理 184.2（半正定块矩阵的秩公式）。** 有
$$
\operatorname{rank}H=r+s-k.
\tag{184.5}
$$
当 $r=0$ 或 $s=0$ 时，$X=0$、$k=0$，公式仍成立。

**证明。** 若某个主块为零，由 (184.2) 知 $X=0$，公式直接成立。否则按 $\operatorname{im}A\oplus\ker A$ 和 $\operatorname{im}D\oplus\ker D$ 选择正交基。$X=P_A X P_D$ 意味着与核方向相关的行、列全零；删去相应的零行、零列后，$H$ 的秩等于一个 $(r+s)$ 阶矩阵 $H_1$ 的秩。该矩阵的主块 $A_1,D_1$ 在各自值域中严格正定，非对角块为 $A_1^{1/2} K_1 D_1^{1/2}$，其中 $K_1$ 是 $K_0$ 在两个值域上的限制。以 $\operatorname{diag}(A_1^{-1/2},D_1^{-1/2})$ 作可逆合同，得到
$$
J=\begin{pmatrix}I_r&K_1\\K_1^*&I_s\end{pmatrix}.
$$
合同保持秩。由选取可逆块三角矩阵 $R=\begin{pmatrix}I_r&-K_1\\0&I_s\end{pmatrix}$，直接相乘得 $R^*JR=\operatorname{diag}(I_r,I_s-K_1^*K_1)$。故
$$
\operatorname{rank}J=r+s-\dim\ker(I_s-K_1^*K_1).
$$
$K_1^*K_1$ 的特征值是奇异值平方（包含必要的零值），因此该核的维数等于奇异值1的重数。而 $K_0$ 在核方向上为零，故其奇异值1的重数与 $K_1$ 相同，即得 (184.5)。还可显式辨认归一化块矩阵的核：$J(u,v)=0$ 等价于 $u=-K_1v$、$(I_s-K_1^*K_1)v=0$。因此每个属于奇异值1的右奇异方向对应一个独立的零方向，其余核方向来自两个原主块的核。$\square$

如果两个主块正定，则 $r=n,s=m$。在这种情况下，块矩阵严格正定当且仅当归一化因子满足 $\|K_0\|_2<1$。每个等于1的奇异值恰对应一个零空间维数；若主块本身奇异，还须计入主块的核维数。

## 184.4 交叉块的谱范数与核范数界

由分解 (184.3) 及范数次乘性，
$$
\|X\|_2\le \sqrt{\|A\|_2\|D\|_2}.
\tag{184.6}
$$
还可得到核范数（奇异值之和）估计
$$
\|X\|_*\le\sqrt{\operatorname{tr}A\operatorname{tr}D}.
\tag{184.7}
$$
由第170章的 Schatten Hölder 不等式，$\|UV\|_*\le\|U\|_F\|V\|_F$ 对可乘的矩形矩阵成立。取 $U=A^{1/2}$、$V=KD^{1/2}$，有
$$
\|U\|_F^2=\operatorname{tr}A,\qquad
\|V\|_F^2=\operatorname{tr}(D^{1/2}K^*K D^{1/2})
\le\operatorname{tr}D.
$$
最后一步利用 $K^*K\preceq I_m$ 以及半正定序下的迹单调性，因此推出 (184.7)。这两个估计分别控制交叉块的最大奇异值及奇异值总和。

## 习题

<div data-mb-exercise="ch184-ex01">

**184.1** 令标量主块 $A=4,D=9$，交叉块 $X=z\in\mathbb C$。求块矩阵半正定及正定的充要条件，并写出归一化收缩因子。

</div>

<div data-mb-exercise="ch184-ex02">

**184.2** 取 $A=\operatorname{diag}(1,0)$、$D=I_2$、$X=\operatorname{diag}(0,1)$。证明相应块矩阵不半正定，指出哪一个值域条件被破坏。

</div>

<div data-mb-exercise="ch184-ex03">

**184.3** 令 $A=\operatorname{diag}(4,0)$、$D=\operatorname{diag}(9,1)$、$X=\operatorname{diag}(6,0)$。计算归一化因子，判定半正定性并求整个块矩阵的秩。

</div>

<div data-mb-exercise="ch184-ex04">

**184.4** 取 $A=I_2,D=I_3$，$K$ 为 $2\times3$ 矩阵且奇异值为 $1,1/2$。令 $X=K$，求 $H$ 的秩及零空间维数，并说明改变第二奇异值为1时的结果。

</div>

<div data-mb-exercise="ch184-ex05">

**184.5** 给定同阶 $A=D=\operatorname{diag}(2,1)$ 及 $X=A$，验证块矩阵半正定，确定其秩，并计算式 (184.6)、(184.7) 两边，判断是否取等。

</div>
