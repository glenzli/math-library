# 第九十二章　Daugavet 切片几何与紧算子范数等式

秩一 Daugavet 等式具有等价的单位球切片判据：任一非空切片内均存在与给定单位向量之和的范数任意接近二的向量。本章据此讨论切片的直径性质，并利用上述两个函数空间的结构将范数等式推广至紧算子。

## 92.1 单位球切片与等式的几何判据

设 $X$ 为非零实或复 Banach 空间，$\varphi\in X^*$、$\|\varphi\|=1$，$0<\delta<1$，定义单位球的切片

$$
S(\varphi,\delta)=\{y\in B_X:\operatorname{Re}\varphi(y)>1-\delta\}.
$$

在实空间中实部可略去。由泛函范数的定义及标量相位的适当选择，切片非空。

**定理。** 对非零实或复 Banach 空间 $X$，Daugavet 性质等价于如下条件：对任意 $x\in S_X$、任意上述切片 $S(\varphi,\delta)$（$0<\delta<1$）及任意 $\epsilon>0$，存在 $y\in S(\varphi,\delta)$ 满足 $\|x+y\|>2-\epsilon$。

必要性：给定 $x,\varphi$，秩一算子 $T(y)=\varphi(y)x$ 的范数为一。由等式，取 $0<\eta<\min\{1,\delta,\epsilon/2\}$，可选 $y\in B_X$ 使 $\|y+\varphi(y)x\|>2-\eta$。由三角不等式及 $\|y\|\le1$，有 $|\varphi(y)|>1-\eta>0$。以标量 $\lambda=\overline{\varphi(y)}/|\varphi(y)|$ 乘 $y$，由于 $I+T$ 线性，左端范数不变，而替换后的 $\varphi(y)$ 为正实数且大于 $1-\eta$，故 $y\in S(\varphi,\delta)$。于是

$$
\|y+x\|\ge\|y+\varphi(y)x\|-(1-\varphi(y))>2-2\eta.
$$

取 $2\eta\le\epsilon$ 即可。

充分性：任一非零秩一算子可写成 $T(y)=\tau\varphi(y)x$，其中 $\tau=\|T\|>0$，$\|\varphi\|=\|x\|=1$。取 $0<\delta,\eta<1$，由几何条件选 $y\in B_X$ 使 $\operatorname{Re}\varphi(y)>1-\delta$ 且 $\|x+y\|>2-\eta$。因 $|\varphi(y)|\le1$，有 $|\varphi(y)-1|^2\le2(1-\operatorname{Re}\varphi(y))<2\delta$。由 Hahn–Banach 选单位支持泛函 $\psi$，使 $\operatorname{Re}\psi(x+y)=\|x+y\|$，则 $\operatorname{Re}\psi(x),\operatorname{Re}\psi(y)>1-\eta$，从而 $\|y+\tau x\|\ge\operatorname{Re}\psi(y+\tau x)>(1+\tau)(1-\eta)$。因此

$$
\|y+\tau\varphi(y)x\|
\ge \|y+\tau x\|-\tau\sqrt{2\delta}
>(1+\tau)(1-\eta)-\tau\sqrt{2\delta}.
$$

令 $\delta,\eta\downarrow0$ 即得 $\|I+T\|\ge1+\|T\|$，反向不等式由三角不等式成立。

## 92.2 切片直径必须为二

给定切片 $S(\varphi,\delta)$，选切片中一个单位向量 $u$（由近似达到泛函范数并归一化得到）。对 $x=-u$ 应用几何判据，对每个 $\epsilon>0$ 都有另一个 $y$ 在同一切片，满足 $\|y-u\|>2-\epsilon$。而单位球内任意两点的距离至多为二，因此所有这样的切片直径均为二。

称非空有界闭凸集 $C$ 可凹（dentable），若对任意 $\epsilon>0$，存在 $\varphi\in X^*$、$\alpha>0$，使切片 $\{y\in C:\operatorname{Re}\varphi(y)>\sup_{z\in C}\operatorname{Re}\varphi(z)-\alpha\}$ 的直径小于 $\epsilon$。对非零 Banach 空间的单位球，非零泛函及任意正厚度的切片皆包含规范化后某个厚度小于一的切片；零泛函所定义的非空切片为整个球。因此 Daugavet 空间的单位球不可凹。另一方面，由 [第八十九章](89_dual_moduli_of_convexity_and_smoothness.md) 的凸模量定义，对 $0<\epsilon<2$，若 $X$ 一致凸且 $\|y-z\|\ge\epsilon$、$y,z\in B_X$，则 $\|(y+z)/2\|\le1-\delta_X(\epsilon)$。若 $y,z$ 同属厚度 $\delta<\min\{1,\delta_X(\epsilon)\}$ 的切片，则中点的泛函值实部大于 $1-\delta$，矛盾。故该切片直径至多 $\epsilon$；令 $\epsilon$ 任意小，知一致凸空间的单位球可凹，从而非零一致凸空间不具有 Daugavet 性质。

## 92.3 连续函数空间上的紧算子

继续令 $K$ 为无孤立点的非空紧度量空间，$T:C(K)\to C(K)$ 为紧线性算子。若 $T=0$ 等式显然；否则给定小的 $\epsilon>0$，取 $\|x\|_\infty\le1$ 使 $\|Tx\|_\infty>\|T\|-\epsilon$，并令

$$
U=\{t:|(Tx)(t)|>\|T\|-2\epsilon\}.
$$

取 $\epsilon<\|T\|/2$，该开集非空且 $Tx$ 在其中非零。先令 $V_0=U$；对每个非空开集 $V_{j-1}$，因其含至少两个互异点，可在其中选取两个非空开集 $W_j,V_j$，二者闭包互不相交且均包含于 $V_{j-1}$。递归得 $W_j$ 两两不交。按 [第九十一章](91_daugavet_rank_one_equations_and_nonatomic_spaces.md) 的局部扰动构造，在每个 $W_j$ 选点 $t_j$ 及以 $W_j$ 为支撑范围的连续截断函数，从而得到单位球内 $x_j$，满足 $x_j(t_j)=(Tx)(t_j)/|(Tx)(t_j)|$，而 $d_j=x_j-x$ 支撑两两不交且范数不超过二。

由上一章的相位调整与求和估计，对任意连续线性泛函 $\varphi$，$\sum_j|\varphi(d_j)|\le2\|\varphi\|$，因此 $d_j$ 弱收敛于零。紧线性算子将有界弱零序列映为范数零序列（若不然可取范数远离零的子列并由紧性进一步取范数收敛子列；弱收敛迫使其极限为零）。所以 $\|Td_j\|_\infty\to0$，在 $t_j$ 处有

$$
\|x_j+Tx_j\|_\infty\ge1+|(Tx)(t_j)|-\|Td_j\|_\infty
>1+\|T\|-2\epsilon-\|Td_j\|_\infty.
$$

令 $j\to\infty$ 再 $\epsilon\downarrow0$，得到紧算子的 Daugavet 范数等式。

## 92.4 无原子 $L^1$ 空间上的紧算子

令 $X=L^1(\mu)$，$\mu$ 非零、有限、无原子，$T:X\to X$ 为紧线性算子。若 $T=0$ 等式显然，以下取 $T\ne0$。紧性意味着 $T(B_X)$ 在积分绝对连续性意义下一致：对任意 $\eta>0$，取有限个 $L^1$ 函数构成其 $\eta/2$ 网；由各函数积分的绝对连续性，存在 $\delta_0>0$，使对 $\mu(E)<\delta_0$ 的集合，所有网点的 $\int_E|g|<\eta/2$。用三角不等式便有 $\sup_{\|f\|_1\le1}\int_E|Tf|<\eta$。

设 $0<\epsilon<\|T\|$。选 $f_0\in B_X$ 使 $\|Tf_0\|_1>\|T\|-\epsilon/2$，再由 Hahn–Banach 选 $\psi\in B_{X^*}$ 使 $\psi(Tf_0)=\|Tf_0\|_1$。故 $\|T^*\psi\|>\|T\|-\epsilon/2>\epsilon/2$。设 $T^*\psi$ 由 $h\in L^\infty$ 表示，则 $\|h\|_\infty=\|T^*\psi\|$；其高值集 $\{|h|>\|h\|_\infty-\epsilon/2\}$ 有正测度，且 $h$ 在其上几乎处处非零。由无原子性可在其中选正测度子集 $E$ 使 $\mu(E)<\delta_0$。取 $f=\overline h/(|h|\mu(E))$ 于 $E$ 上、在补集上取零（见91.3），则 $\|f\|_1=1$，$\|Tf\|_1\ge\operatorname{Re}\psi(Tf)>\|T^*\psi\|-\epsilon/2>\|T\|-\epsilon$。分别在 $E$ 及其补集上应用三角不等式，得到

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
