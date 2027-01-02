# 第九十一章　Daugavet 秩一等式与无原子空间

由三角不等式，对有界算子有估计 $\|I+T\|\le1+\|T\|$，某些空间上的任意秩一算子 $T$ 均使该估计取等。在函数空间中，可通过局部扰动或支撑集的选取建立这一性质。本章考察连续函数空间、无原子积分空间，并考察孤立点与原子构成的反例。

## 91.1 秩一算子中的范数等式

设 $X$ 为非零 Banach 空间，秩一算子可写成

$$
T(x)=\varphi(x)y,\qquad \varphi\in X^*,\quad y\in X.
$$

其范数为 $\|T\|=\|\varphi\|\|y\|$，这是由算子范数及泛函范数的定义导出的。若 $X$ 对每个秩一算子均满足

$$
\|I+T\|=1+\|T\|,
$$

称 $X$ 具有 Daugavet 性质。此等式指算子范数相等，并不要求上确界达到。证明时只需在单位球中构造向量，使其像的范数任意接近三角不等式给出的上界。

## 91.2 无孤立点的连续函数空间

设 $K$ 为非空紧度量空间且没有孤立点，$X=C(K)$，取上确界范数。给定非零 $\varphi$、$y$，任取充分小的 $\epsilon>0$，可选 $\|x\|_\infty\le1$，经相位调整使 $\varphi(x)$ 为非负实数且 $\varphi(x)>\|\varphi\|-\epsilon$。

取开集 $U=\{t:|y(t)|>\|y\|_\infty-\epsilon\}$，对 $\epsilon<\|y\|_\infty$ 它非空且 $y$ 在其中非零。因为没有孤立点，$U$ 包含任意多个互异点，记为 $t_1,\ldots,t_N$，可选两两不相交的开邻域与连续函数 $0\le\theta_j\le1$，$\theta_j(t_j)=1$，其支撑包含于相应邻域。令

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

取 $N$ 充分大、$\epsilon$ 足够小，右端的下界可任意接近 $1+\|\varphi\|\|y\|_\infty$。于是得到 Daugavet 等式。

## 91.3 无原子的 $L^1$ 空间

设 $(\Omega,\mu)$ 是非零有限无原子测度空间，$X=L^1(\mu)$。由 $L^1$ 对偶表示，泛函可写成 $\varphi(f)=\int f h\,d\mu$，其中 $h\in L^\infty$，$\|\varphi\|=\|h\|_\infty$（复情形此处选取不带共轭的表示法）。

给定 $\epsilon>0$，在集合 $U=\{|h|>\|h\|_\infty-\epsilon\}$ 中选取正测度子集 $E$，使 $\int_E|y|\,d\mu<\epsilon$。这是可行的：$U$ 有正测度，无原子性允许反复选取不超过原测度一半的正测度子集，直到测度充分小；$y$ 的绝对可积性再保证积分小。若泛函非零，可取 $\epsilon<\|h\|_\infty$。

在 $E$ 上取 $f=\overline h/(|h|\mu(E))$，在其补集上取零，则 $\|f\|_1=1$，$\varphi(f)=\mu(E)^{-1}\int_E|h|>\|\varphi\|-\epsilon$ 且为正实数。在该集合及其补集上分别估计，

$$
\begin{aligned}
\|f+\varphi(f)y\|_1
&\ge\int_E(|f|-\varphi(f)|y|)+\int_{\Omega\setminus E}\varphi(f)|y|\\
&=1+\varphi(f)\left(\|y\|_1-2\int_E|y|\right).
\end{aligned}
$$

令 $\epsilon\downarrow0$ 得到所需下界。结合三角不等式，即得 Daugavet 等式。此论证利用的是支撑集上泛函值的下界及 $y$ 的积分上界。

## 91.4 孤立点和原子为何破坏它

如果紧度量空间 $K$ 有孤立点 $t_0$，则单点集合开闭，其指示函数连续。定义 $Tf=-f(t_0)1_{\{t_0\}}$，这是范数为一的秩一算子，而 $I+T$ 是将函数在该点的值置零的投影。故 $\|I+T\|\le1<2=1+\|T\|$。

同样，若有限测度空间有正测度原子 $A$，则任何 $L^1$ 函数在 $A$ 上几乎处处为常数：对实函数可分别考察有理水平集，每个水平集在 $A$ 上只能是零测或满测，复函数分实虚部。因而 $Tf=-1_Af$ 是范数一的秩一算子，$I+T$ 是保留 $A^c$ 上函数的收缩算子，亦不满足 Daugavet 等式。

因此对于上述两种模型空间，无孤立点或无原子条件分别是 Daugavet 性质的必要条件。下一章建立该性质的切片判据及紧算子的相应等式。

## 91.5 习题

<div data-mb-exercise="ch91-ex01">

证明 $T(x)=\varphi(x)y$ 的算子范数等于 $\|\varphi\|\|y\|$，并说明即使泛函不达到范数，该等式仍成立。

</div>

<div data-mb-exercise="ch91-ex02">

在 $C(K)$ 中，若 $d_1,\ldots,d_N$ 有两两不交支撑且范数不超过二，证明 $\sum_j|\varphi(d_j)|\le2\|\varphi\|$。

</div>

<div data-mb-exercise="ch91-ex03">

对具有 Daugavet 性质的 $C(K)$，利用有限个局部扰动给出定量估计：若 $\varphi(x)>\|\varphi\|-\epsilon$ 且 $|y(t_j)|>\|y\|-\epsilon$，给出含 $N$ 的范数下界。

</div>

<div data-mb-exercise="ch91-ex04">

在有限无原子测度空间中证明任意正测度集存在测度任意小的正测度子集。用此结论及积分的绝对连续性证明 $L^1$ 证明中 $E$ 的存在。

</div>

<div data-mb-exercise="ch91-ex05">

在 $K=\{1,2\}$ 的 $C(K)$ 中，写出 91.4 的秩一算子和 $I+T$ 的矩阵及其算子范数；再说明 $L^1$ 的正测度原子给同样反例的原因。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
