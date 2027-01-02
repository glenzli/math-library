# 第九十二章　Daugavet 切片几何与紧算子范数等式

秩一 Daugavet 等式具有等价的单位球切片判据：任一非空切片内均存在与给定单位向量之和的范数任意接近二的向量。本章据此讨论切片的直径性质，并利用上述两个函数空间的结构将范数等式推广至紧算子。

## 92.1 单位球切片与等式的几何判据

设 $\varphi\in X^*$、$\|\varphi\|=1$，$0<\delta<1$，定义单位球的切片

$$
S(\varphi,\delta)=\{y\in B_X:\operatorname{Re}\varphi(y)>1-\delta\}.
$$

在实空间中实部可略去。由泛函范数的定义及标量相位的适当选择，切片非空。

**定理。** $X$ 具有 Daugavet 性质当且仅当，对每个单位向量 $x$、每个上述切片以及 $\epsilon>0$，存在 $y\in S(\varphi,\delta)$ 满足 $\|x+y\|>2-\epsilon$。

必要性：给定 $x,\varphi$，秩一算子 $T(y)=\varphi(y)x$ 范数为一。由等式，对足够小的 $\eta>0$ 可取 $y\in B_X$ 使 $\|y+\varphi(y)x\|>2-\eta$。由于 $\|y\|\le1$，必有 $|\varphi(y)|>1-\eta$。以模为一的标量乘 $y$，使 $\varphi(y)$ 为非负实数而不改变 $\|y+\varphi(y)x\|$。若 $\eta\le\delta$，就有 $y\in S(\varphi,\delta)$，且

$$
\|y+x\|\ge\|y+\varphi(y)x\|-(1-\varphi(y))>2-2\eta.
$$

取 $2\eta\le\epsilon$ 即可。

充分性：任何非零秩一算子可以写成 $T(y)=\tau\varphi(y)x$，其中 $\tau=\|T\|>0$，$\|\varphi\|=\|x\|=1$。由几何条件取 $\operatorname{Re}\varphi(y)>1-\delta$ 且 $\|x+y\|>2-\eta$。因此 $|\varphi(y)-1|\le\sqrt{2\delta}$。选范数为一的支持泛函 $\psi$，使 $\operatorname{Re}\psi(x+y)=\|x+y\|$，则 $\operatorname{Re}\psi(x),\operatorname{Re}\psi(y)>1-\eta$，故

$$
\|y+\tau\varphi(y)x\|
\ge \|y+\tau x\|-\tau\sqrt{2\delta}
>(1+\tau)(1-\eta)-\tau\sqrt{2\delta}.
$$

令 $\delta,\eta\downarrow0$ 即得 $\|I+T\|\ge1+\|T\|$，反向不等式由三角不等式成立。

## 92.2 切片直径必须为二

给定切片 $S(\varphi,\delta)$，选切片中一个单位向量 $u$（由近似达到泛函范数并归一化得到）。对 $x=-u$ 应用几何判据，对每个 $\epsilon>0$ 都有另一个 $y$ 在同一切片，满足 $\|y-u\|>2-\epsilon$。而单位球内任意两点的距离至多为二，因此所有这样的切片直径均为二。

称有界闭凸集可凹（dentable），若对每个 $\epsilon>0$ 它有某个非空切片直径小于 $\epsilon$。所以有 Daugavet 性质的非零空间单位球不可凹。这与 [第八十九章](89_dual_moduli_of_convexity_and_smoothness.md) 的一致凸性形成对比：若 $\|y-z\|\ge\epsilon$，单位球中两点的中点范数至多 $1-\delta_X(\epsilon)$。若二者均属于同一厚度 $\delta<\delta_X(\epsilon)$ 的切片，中点的泛函值的实部却大于 $1-\delta$，矛盾。故一致凸空间有任意小的切片。因此非零一致凸空间不具有 Daugavet 性质。

## 92.3 连续函数空间上的紧算子

继续令 $K$ 为无孤立点的非空紧度量空间，$T:C(K)\to C(K)$ 为紧算子。若 $T=0$ 等式显然；否则给定小的 $\epsilon>0$，取 $\|x\|_\infty\le1$ 使 $\|Tx\|_\infty>\|T\|-\epsilon$，并令

$$
U=\{t:|(Tx)(t)|>\|T\|-2\epsilon\}.
$$

取 $\epsilon<\|T\|/2$，该开集非空且 $Tx$ 在其中非零。可选择可数无穷个两两不交的非空开邻域并含于 $U$：例如逐次选择两个不同点的互不相交小邻域，递归地在其中一个邻域内继续选取，另一个作为当前邻域。按 [第九十一章](91_daugavet_rank_one_equations_and_nonatomic_spaces.md) 的连续局部修改，选 $t_j\in U$ 并构造单位球内 $x_j$，使 $x_j(t_j)=(Tx)(t_j)/|(Tx)(t_j)|$，而 $d_j=x_j-x$ 支撑两两不交且范数不超过二。

由上一章的相位调整与求和估计，对任意连续线性泛函 $\varphi$，$\sum_j|\varphi(d_j)|\le2\|\varphi\|$，因此 $d_j$ 弱收敛于零。紧线性算子将有界弱零序列映为范数零序列（若不然可取范数远离零的子列并由紧性进一步取范数收敛子列；弱收敛迫使其极限为零）。所以 $\|Td_j\|_\infty\to0$，在 $t_j$ 处有

$$
\|x_j+Tx_j\|_\infty\ge1+|(Tx)(t_j)|-\|Td_j\|_\infty
>1+\|T\|-2\epsilon-\|Td_j\|_\infty.
$$

令 $j\to\infty$ 再 $\epsilon\downarrow0$，得到紧算子的 Daugavet 范数等式。

## 92.4 无原子 $L^1$ 空间上的紧算子

令 $X=L^1(\mu)$，$\mu$ 非零、有限、无原子，$T:X\to X$ 紧。紧性意味着 $T(B_X)$ 在积分绝对连续性意义下一致：对任意 $\eta>0$，取有限个 $L^1$ 函数构成其 $\eta/2$ 网；由各函数积分的绝对连续性，存在 $\delta_0>0$，使对 $\mu(E)<\delta_0$ 的集合，所有网点的 $\int_E|g|<\eta/2$。用三角不等式便有 $\sup_{\|f\|_1\le1}\int_E|Tf|<\eta$。

设 $\epsilon>0$ 且 $\epsilon<\|T\|$。选 $f_0\in B_X$ 使 $\|Tf_0\|_1>\|T\|-\epsilon/2$，再选 $\psi\in B_{X^*}$ 使 $\psi(T f_0)=\|Tf_0\|_1$。于是 $T^*\psi$ 的范数大于 $\|T\|-\epsilon/2$。它可表示为 $L^\infty$ 函数 $h$。利用无原子性，可选正测度的可测集 $E$, $\mu(E)<\delta_0$，在其上有 $|h|>\|T^*\psi\|-\epsilon/2$。取 $f$ 为在 $E$ 上的归一化相位函数（见 91.3），则 $\|f\|_1=1$，$\|Tf\|_1\ge\operatorname{Re}\psi(Tf)>\|T\|-\epsilon$。由于支撑包含于 $E$，

$$
\|f+Tf\|_1\ge1+\|Tf\|_1-2\int_E|Tf|>1+\|T\|-\epsilon-2\eta.
$$

令 $\epsilon,\eta\downarrow0$，得到 $\|I+T\|=1+\|T\|$。上述证明依赖具体函数空间的结构，并不直接推广至任意有界算子或任意 Banach 空间。

## 92.5 习题

<div data-mb-exercise="ch92-ex01">

由 Daugavet 秩一等式推导切片几何判据，明确相位调整在复数空间中的作用。

</div>

<div data-mb-exercise="ch92-ex02">

证明几何判据推出秩一等式时所需的 $|\varphi(y)-1|\le\sqrt{2\delta}$ 与 $\operatorname{Re}\psi(x),\operatorname{Re}\psi(y)>1-\eta$。

</div>

<div data-mb-exercise="ch92-ex03">

证明 Hilbert 单位球中以单位向量 $u$ 定义的切片 $\operatorname{Re}\langle y,u\rangle>1-\delta$ 的直径不超过 $2\sqrt{2\delta}$，并与 Daugavet 空间的切片直径比较。

</div>

<div data-mb-exercise="ch92-ex04">

证明 $C(K)$ 中两两不交支撑的范数有界函数序列弱收敛于零，并证明其在紧算子作用下按范数收敛于零。

</div>

<div data-mb-exercise="ch92-ex05">

若 $T$ 是 $L^1$ 上的紧算子，用有限网证明其单位球像的积分一致绝对连续性，并说明该性质如何用于 92.4 的下界估计。

</div>

[本章习题解答](SOLUTIONS.md#第九十二章)
