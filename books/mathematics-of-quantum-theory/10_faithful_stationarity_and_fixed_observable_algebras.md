# 第十章　开放系统留下什么：满秩不变态与可观测量代数

把量子态在某个固定基底中的非对角元慢慢压到零，系统就忘掉了相位。然而对角元可以原封不动，初态信息并没有全部丢失。另一种耗散也可能保留一个旋转的子空间：每部分都被通道合法地演化，却不一定在长时间后停到一个固定值。面对一个给定生成元，能不能先不解整个时间方程，只看哪些量肯定不会变？

上一章写出了态的 Lindblad 生成元。本章转到可观测量一侧，追的是「对任何初态，哪些读数一直相同」。一条乘积求导式会告诉我们哪些不变矩阵必须和跃迁算子交换；满秩不变态正是这条推论所需的条件。随后再区别代数固定不动与长时真的收敛。

## 10.1 在期望值的另一侧看演化

用 $\mathcal L$ 表示 (9.1) 的态生成元，$\Phi_t=e^{t\mathcal L}$。定义 $\mathcal G$ 由迹配对
$$
\operatorname{tr}(\mathcal L(R)X)=\operatorname{tr}(R\mathcal G(X)),
\qquad
\operatorname{tr}(\Phi_t(R)X)=\operatorname{tr}(R T_t(X)),
$$
其中 $R,X$ 是任意同阶复矩阵。于是 $T_t=e^{t\mathcal G}$。对自伴 $X$，第二式说明把态往前演化与把可观测量作对偶演化，得到同一个期望。由迹的循环性，
$$
\mathcal G(X)=i[H,X]+\sum_j
\bigl(J_j^\dagger X J_j-\tfrac12 J_j^\dagger J_j X-\tfrac12 XJ_j^\dagger J_j\bigr).
\tag{10.1}
$$
$T_t(I)=I$，因为 $\Phi_t$ 保迹；$T_t$ 保正，因为对任意正矩阵 $R,X$，$\operatorname{tr}(\Phi_t(R)X)\ge0$，特别可用秩一的 $R$ 测试。

**命题 10.1（乘积偏差是平方和）。** 对任意复矩阵 $X$，
$$
\mathcal G(X^\dagger X)-\mathcal G(X^\dagger)X-X^\dagger\mathcal G(X)
=\sum_j [J_j,X]^\dagger[J_j,X].
\tag{10.2}
$$

**证明。** Hamilton 部分是导子，所以对 $X^\dagger X$ 使用乘积法则便完全消去。对一个 $J$，左边余下
$$
J^\dagger X^\dagger XJ-J^\dagger X^\dagger JX
-X^\dagger J^\dagger XJ+X^\dagger J^\dagger JX.
$$
这恰是 $(JX-XJ)^\dagger(JX-XJ)$。各跃迁项相加给结论。式 (10.2) 并没有断言 $\mathcal G$ 自身对所有乘积都服从普通导数法则。

## 10.2 满秩不变态读出了整个固定空间

若密度矩阵 $\rho_*$ 满足 $\mathcal L(\rho_*)=0$，则 $\Phi_t(\rho_*)=\rho_*$，称为不变态。它满秩当且仅当最小特征值严格为正。对任何正矩阵 $Y$，若 $\operatorname{tr}(\rho_*Y)=0$，满秩给出 $0\ge\lambda_{\min}(\rho_*)\operatorname{tr}Y$，故 $Y=0$。若 $\rho_*$ 只支撑在一小块空间上，它则可能完全看不见另外一块中的正矩阵。

**定理 10.2（固定可观测量的交换子刻画）。** 若存在满秩不变态 $\rho_*$，则
$$
\{X:T_t(X)=X\ \text{对所有 }t\ge0\}
=\{X:[X,H]=[X,J_j]=[X,J_j^\dagger]=0\ \text{对所有 }j\}.
\tag{10.3}
$$
右边是一个含单位矩阵、对乘法及共轭转置封闭的复线性子空间，即一个矩阵 $*$ 代数。

**证明。** 全时固定等价于 $\mathcal G(X)=0$，因为可以在零作右导数，或对核中的向量取指数。$\mathcal G$ 保持共轭转置，所以 $\mathcal G(X^\dagger)=0$。用 $\rho_*$ 对 (10.2) 取迹，左侧为 $\operatorname{tr}(\rho_*\mathcal G(X^\dagger X))=0$；右侧是正矩阵的迹配对，满秩于是推出平方和为零。对每一向量测试平方和可知每个 $[J_j,X]=0$。同样对 $X^\dagger$ 应用后取伴随，得 $[J_j^\dagger,X]=0$。原式的耗散项现在消失，剩下 $i[H,X]=0$。反过来，若全部交换关系满足，(10.1) 每一项都消去。最后，和固定矩阵交换的条件在相加和相乘时都保留，且这里同时列出了各自伴随的条件，故得到所说的代数。

比如 $J$ 是两个不同实本征值的对角阵、$H$ 也是同基底的对角阵，则固定矩阵恰是对角矩阵；它们区分不同的占据数。取不与该基底对角阵交换的 Hamilton 量，即使噪声本身只消相位，也可能打破这些额外不变量。更一般的有限维长时分解见 [Baumgartner 与 Narnhofer 的论文](https://arxiv.org/abs/0806.3164)。

## 10.3 只有标量不变量时，是否还可能永远转动

**命题 10.3（标量固定空间排除持久振荡）。** 若存在满秩不变态，且定理 10.2 的固定空间只有标量矩阵，则对每个 $X$，
$$
T_t(X)\longrightarrow \operatorname{tr}(\rho_*X)I
\quad(t\to\infty).
\tag{10.4}
$$
相应地，每个初态的 $\Phi_t$ 演化趋于同一 $\rho_*$。

**证明。** 先排除非零虚轴特征值。若 $\mathcal G(X)=i\omega X$，其中 $\omega\in\mathbb R$ 且 $X\ne0$，则 $\mathcal G(X^\dagger)=-i\omega X^\dagger$；式 (10.2) 的两个交叉项相抵消。用 $\rho_*$ 取迹如上，得到 $[J_j,X]=[J_j^\dagger,X]=0$，因此 $[H,X]=\omega X$。同一平方和等式还给 $\mathcal G(X^\dagger X)=0$，由假设得 $X^\dagger X=\alpha I$，其中 $\alpha>0$。$X$ 因而可逆；对 $X^{-1}[H,X]=\omega I$ 取迹，左边因迹循环性为零，故 $\omega=0$。

再看其他谱。由保正及保单位，对于自伴 $Y$，把 $-\|Y\|I\preceq Y\preceq\|Y\|I$ 送进 $T_t$，得 $\|T_tY\|\le\|Y\|$。对一般 $X$ 分成两个自伴部分，得 $\|T_tX\|\le2\|X\|$。因此矩阵指数一致有界，生成元没有实部正的特征值，虚轴特征值也没有非平凡 Jordan 块（否则出现时间的正幂增长）。零外的谱现都在左半平面，故各块指数趋零；剩下的零特征空间由假设只含标量。用 $\rho_*$ 的不变期望确定该标量为 $\operatorname{tr}(\rho_*X)$。最后用迹对偶对所有矩阵元测试，得到态的收敛。

反例方向要小心：若固定空间不是标量，不代表一定有持续振荡。纯退相干可收敛到随初态而变的不同对角态；没有噪声的相位转动才提供某些确不收敛的例子。

## 习题

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 取 $H=\operatorname{diag}(0,\nu)$，$J=\operatorname{diag}(1,-1)$。求固定可观测量空间，说明为什么不能用命题 10.3 宣称所有初态最后相同。直接给两个不同的不变态。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 在三维令 $H=0$、$J=\operatorname{diag}(1,1,0)$。写出固定代数的块形状、维数，指出一项仍能保留的非对角矩阵元。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 对 $H=\operatorname{diag}(0,1)$ 且无跃迁，读出可观测量 $E_{12}$ 的演化和长时间平均。存在满秩不变态为什么不足以保证逐时收敛？

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 对二能级取 $J=Z=\operatorname{diag}(1,-1)$、$H=\begin{pmatrix}0&1\\1&0\end{pmatrix}$。证明所有态最后都趋于 $I/2$。如果把 $H$ 去掉，结果在何处失效？

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 取三能级 $H=0$、$J_1=E_{13}$、$J_2=E_{23}$。找一个固定的对角矩阵 $X$ 使 $X^2$ 不固定，再证明不存在满秩不变态。这为何不与定理矛盾？

</div>

[本章习题解答](SOLUTIONS.md#第十章)
