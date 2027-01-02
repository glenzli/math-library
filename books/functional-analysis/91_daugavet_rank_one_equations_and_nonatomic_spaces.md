# 第九十一章　Daugavet 秩一等式与无原子空间

由三角不等式，对有界算子有估计 $\|I+T\|\le1+\|T\|$，某些空间上的任意秩一算子 $T$ 均使该估计取等。在函数空间中，可通过局部扰动或支撑集的选取建立这一性质。本章考察连续函数空间、无原子积分空间，并考察孤立点与原子构成的反例。

## 91.1 秩一算子中的范数等式

设 $X$ 为非零实或复 Banach 空间。任一秩一线性算子可写成下述形式，其中两因子均非零；允许零因子时也包含零算子。

$$
T(x)=\varphi(x)y,\qquad \varphi\in X^*,\quad y\in X.
$$

其范数为 $\|T\|=\|\varphi\|\|y\|$，这是由算子范数及泛函范数的定义导出的。若 $X$ 对每个秩一算子均满足

$$
\|I+T\|=1+\|T\|,
$$

称 $X$ 具有 Daugavet 性质。此等式指算子范数相等，并不要求上确界达到。证明时只需在单位球中构造向量，使其像的范数任意接近三角不等式给出的上界。

## 91.2 无孤立点的连续函数空间

设 $K$ 为非空紧度量空间且无孤立点，$X=C(K;\mathbb K)$（$\mathbb K=\mathbb R$ 或 $\mathbb C$），取上确界范数。若 $\varphi=0$ 或 $y=0$，则 $T=0$，范数等式直接成立。以下设二者均非零，取 $0<\epsilon<\min\{\|\varphi\|,\|y\|_\infty\}$，依据泛函范数的定义及相位调整可选 $\|x\|_\infty\le1$，使 $\varphi(x)$ 为正实数且 $\varphi(x)>\|\varphi\|-\epsilon$。

取开集 $U=\{t:|y(t)|>\|y\|_\infty-\epsilon\}$，由 $\epsilon<\|y\|_\infty$ 知 $U$ 非空且 $y$ 在其上非零。无孤立点的度量空间中非空开集不可能仅含有限点（否则其中的点可分离为孤立点）。故任给正整数 $N$，可在 $U$ 中选互异点 $t_1,\ldots,t_N$，并取半径 $r_j>0$ 使闭球 $\overline B(t_j,r_j)$ 两两不交且包含于 $U$。取连续函数 $\theta_j(t)=\max\{0,1-d(t,t_j)/r_j\}$，则 $0\le\theta_j\le1$、$\theta_j(t_j)=1$，支撑包含于相应闭球。令

$$
x_j=(1-\theta_j)x+\theta_j\frac{y(t_j)}{|y(t_j)|}.
$$

则 $\|x_j\|_\infty\le1$，并且 $d_j=x_j-x$ 的支撑两两不交、每个差的范数不超过二。选择模为一的标量 $\lambda_j$，使 $\lambda_j\varphi(d_j)=|\varphi(d_j)|$，由于支撑不交，

$$
\sum_{j=1}^N|\varphi(d_j)|
=\varphi\left(\sum_{j=1}^N\lambda_jd_j\right)
\le2\|\varphi\|.
$$

上式中的泛函值为非负实数。故至少存在一个 $j$ 满足 $|\varphi(x_j)-\varphi(x)|\le2\|\varphi\|/N$。在该点 $t_j$，局部修改使所得函数值与 $y$ 同相位，故

$$
\begin{aligned}
\|x_j+T x_j\|_\infty
&\ge \left|1+\varphi(x_j)|y(t_j)|\right|\\
&\ge 1+\varphi(x)|y(t_j)|-|\varphi(x_j)-\varphi(x)|\,|y(t_j)|.
\end{aligned}
$$

由于 $\varphi(x)>\|\varphi\|-\epsilon>0$ 及 $|y(t_j)|>\|y\|_\infty-\epsilon$，上式给出 $\|I+T\|\ge1+(\|\varphi\|-\epsilon)(\|y\|_\infty-\epsilon)-2\|\varphi\|\|y\|_\infty/N$。先令 $N\to\infty$，再令 $\epsilon\downarrow0$，即得 Daugavet 等式的下界；上界由三角不等式成立。

## 91.3 无原子的 $L^1$ 空间

设 $(\Omega,\mu)$ 是非零有限无原子测度空间，$X=L^1(\mu)$。由 $L^1$ 对偶表示，泛函可写成 $\varphi(f)=\int f h\,d\mu$，其中 $h\in L^\infty$，$\|\varphi\|=\|h\|_\infty$（复情形此处选取不带共轭的表示法）。

假设 $\varphi\ne0$（否则 Daugavet 等式立即成立）。给定 $0<\epsilon<\|h\|_\infty$，在集合 $U=\{|h|>\|h\|_\infty-\epsilon\}$ 中选取正测度子集 $E$，使 $\int_E|y|\,d\mu<\epsilon$。这是可行的：$U$ 有正测度，无原子性允许反复选取不超过原测度一半的正测度子集，直到测度充分小；$y$ 的绝对可积性再保证积分小。这个参数范围还保证 $E$ 上的 $h$ 几乎处处非零。

在 $E$ 上取 $f=\overline h/(|h|\mu(E))$，在其补集上取零，则 $\|f\|_1=1$，$\varphi(f)=\mu(E)^{-1}\int_E|h|>\|\varphi\|-\epsilon$ 且为正实数。在该集合及其补集上分别估计，

$$
\begin{aligned}
\|f+\varphi(f)y\|_1
&\ge\int_E(|f|-\varphi(f)|y|)+\int_{\Omega\setminus E}\varphi(f)|y|\\
&=1+\varphi(f)\left(\|y\|_1-2\int_E|y|\right).
\end{aligned}
$$

由 $\|\varphi\|-\epsilon<\varphi(f)\le\|\varphi\|$ 和 $0\le\int_E|y|\,d\mu<\epsilon$，可知上述右端下界随 $\epsilon\downarrow0$ 趋于 $1+\|\varphi\|\|y\|_1$。结合三角不等式，即得 Daugavet 等式。此证明并不要求 $\varphi$ 达到范数。

## 91.4 孤立点和原子为何破坏它

如果紧度量空间 $K$ 有孤立点 $t_0$，则单点集合开闭，其指示函数连续。定义 $Tf=-f(t_0)1_{\{t_0\}}$，这是范数为一的秩一算子，而 $I+T$ 是将函数在该点的值置零的投影。故 $\|I+T\|\le1<2=1+\|T\|$。

同样，若有限测度空间有正测度原子 $A$，则任何 $L^1$ 函数在 $A$ 上几乎处处为常数。事实上，对实值可测有限函数 $f$，每个有理数 $r$ 对应的水平集 $A\cap\{f<r\}$ 均为零测或满测；其测度随 $r$ 单调，从零变为 $\mu(A)$。令 $a$ 为满测水平集对应有理数的下确界，由有理数水平集的可列性与稠密性可知 $f=a$ 几乎处处于 $A$ 上。复值函数对实部及虚部分别应用此论证。因而 $Tf=-1_Af$ 的值域为 $\operatorname{span}\{1_A\}$，且由 $\|Tf\|_1\le\|f\|_1$ 及在归一化的 $1_A$ 上取等可知 $\|T\|=1$。而 $I+T$ 是保留 $A^c$ 上函数的收缩算子，故不满足 Daugavet 等式。

因此对于上述两种模型空间，无孤立点或无原子条件分别是 Daugavet 性质的必要条件。下一章建立该性质的切片判据及紧算子的相应等式。

## 91.5 习题

<div data-mb-exercise="ch91-ex01">

证明 $T(x)=\varphi(x)y$ 的算子范数等于 $\|\varphi\|\|y\|$，并说明即使泛函不达到范数，该等式仍成立。

</div>

<div data-mb-exercise="ch91-ex02">

在 $C(K)$ 中，若 $d_1,\ldots,d_N$ 有两两不交支撑且范数不超过二，证明 $\sum_j|\varphi(d_j)|\le2\|\varphi\|$。

</div>

<div data-mb-exercise="ch91-ex03">

设 $K$ 为无孤立点的非空紧度量空间。按91.2取 $\|\varphi\|,\|y\|>0$、$0<\epsilon<\min\{\|\varphi\|,\|y\|\}$、单位球中的 $x$，满足 $\varphi(x)>\|\varphi\|-\epsilon$ 且为正实数；对互异的 $N$ 个点 $t_j$ 满足 $|y(t_j)|>\|y\|-\epsilon$，按该节构造支撑两两不交的局部扰动 $d_j$。求 $\|I+T\|$ 关于 $N$ 及 $\epsilon$ 的显式下界，其中 $Tf=\varphi(f)y$。

</div>

<div data-mb-exercise="ch91-ex04">

在有限无原子测度空间中证明任意正测度集存在测度任意小的正测度子集。用此结论及积分的绝对连续性证明 $L^1$ 证明中 $E$ 的存在。

</div>

<div data-mb-exercise="ch91-ex05">

在 $K=\{1,2\}$ 的 $C(K)$ 中，写出 91.4 的秩一算子和 $I+T$ 的矩阵及其算子范数；再说明 $L^1$ 的正测度原子给同样反例的原因。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
