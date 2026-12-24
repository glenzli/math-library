# 第九十一章　Daugavet 秩一等式与无原子空间

三角不等式总给有界算子的估计 $\|I+T\|\le1+\|T\|$，但对于某些空间，即使 $T$ 的取向可能与恒等算子抵消，这个估计在整个秩一算子类上仍恰好取等。这个性质并非源于内积几何，而是源于能够将一个函数的局部取值改变或集中，同时控制全局泛函的读数。本章考察连续函数空间、无原子积分空间，以及离散点如何破坏该性质。

## 91.1 秩一算子中的范数等式

设 $X$ 为非零 Banach 空间，秩一算子可写成

$$
T(x)=\varphi(x)y,\qquad \varphi\in X^*,\quad y\in X.
$$

其范数为 $\|T\|=\|\varphi\|\|y\|$，由范数的定义直接得到。一旦 $X$ 对每个秩一算子都满足

$$
\|I+T\|=1+\|T\|,
$$

称 $X$ 具有 Daugavet 性质。这不是说所有向量都取等，也不要求范数上确界一定由某个向量达到。我们的任务是，对任意给定误差预算，找出单位球中一个向量使其像尽可能接近三角不等式的上界。

## 91.2 无孤立点的连续函数空间

设 $K$ 为非空紧度量空间且没有孤立点，$X=C(K)$，取上确界范数。给定非零 $\varphi$、$y$，任取小数 $\epsilon>0$，可选 $\|x\|_\infty\le1$，经相位调整使 $\varphi(x)$ 为非负实数且 $\varphi(x)>\|\varphi\|-\epsilon$。

取开集 $U=\{t:|y(t)|>\|y\|_\infty-\epsilon\}$，对 $\epsilon<\|y\|_\infty$ 它非空且 $y$ 在其中非零。因为没有孤立点，$U$ 包含任意有限多个不同点，设为 $t_1,\ldots,t_N$，可选两两不相交的开邻域与连续函数 $0\le\theta_j\le1$，$\theta_j(t_j)=1$，支撑于相应邻域。令

$$
x_j=(1-\theta_j)x+\theta_j\frac{y(t_j)}{|y(t_j)|}.
$$

则 $\|x_j\|_\infty\le1$，并且 $d_j=x_j-x$ 的支撑两两不交、各自范数不超过二。选实符号或复相位 $\lambda_j$，使 $\lambda_j\varphi(d_j)=|\varphi(d_j)|$，由于支撑不交，

$$
\sum_{j=1}^N|\varphi(d_j)|
=\varphi\left(\sum_{j=1}^N\lambda_jd_j\right)
\le2\|\varphi\|.
$$

右边的写法以左边为非负实数为前提，亦可写绝对值。至少有一个 $j$ 满足 $|\varphi(x_j)-\varphi(x)|\le2\|\varphi\|/N$。在该点 $t_j$，调整后的函数与 $y$ 同相位，故

$$
\begin{aligned}
\|x_j+T x_j\|_\infty
&\ge \left|1+\varphi(x_j)|y(t_j)|\right|\\
&\ge 1+\varphi(x)|y(t_j)|-|\varphi(x_j)-\varphi(x)|\,|y(t_j)|.
\end{aligned}
$$

让 $N$ 足够大、$\epsilon$ 足够小，右边可以任意接近 $1+\|\varphi\|\|y\|_\infty$。于是得到 Daugavet 等式。

## 91.3 无原子的 $L^1$ 空间

设 $(\Omega,\mu)$ 是非零有限无原子测度空间，$X=L^1(\mu)$。由 $L^1$ 对偶表示，泛函可写成 $\varphi(f)=\int f h\,d\mu$，其中 $h\in L^\infty$，$\|\varphi\|=\|h\|_\infty$（复情形此处选取不带共轭的表示法）。

给定 $\epsilon>0$，在集合 $U=\{|h|>\|h\|_\infty-\epsilon\}$ 中选取正测度子集 $E$，使 $\int_E|y|\,d\mu<\epsilon$。这是可行的：$U$ 有正测度，无原子性允许反复选取不超过原测度一半的正测度子集，直到测度充分小；$y$ 的绝对可积性再保证积分小。若泛函非零，可取 $\epsilon<\|h\|_\infty$。

在 $E$ 上取 $f=\overline h/(|h|\mu(E))$，其余取零，则 $\|f\|_1=1$，$\varphi(f)=\mu(E)^{-1}\int_E|h|>\|\varphi\|-\epsilon$ 且为正实数。利用支撑的分离，

$$
\begin{aligned}
\|f+\varphi(f)y\|_1
&\ge\int_E(|f|-\varphi(f)|y|)+\int_{\Omega\setminus E}\varphi(f)|y|\\
&=1+\varphi(f)\left(\|y\|_1-2\int_E|y|\right).
\end{aligned}
$$

令 $\epsilon\downarrow0$ 得期望的下界，与三角不等式合并就是 Daugavet 等式。这里不是逐点修改而是把单位质量集中在一个使泛函大、使 $y$ 的积分小的集合上。

## 91.4 孤立点和原子为何破坏它

如果紧度量空间 $K$ 有孤立点 $t_0$，则单点集合开闭，其指示函数连续。定义 $Tf=-f(t_0)1_{\{t_0\}}$，这是范数为一的秩一算子，而 $I+T$ 将函数在该点的值置零，在其余点保持不变。故 $\|I+T\|\le1<2=1+\|T\|$。

同样，若有限测度空间有正测度原子 $A$，则任何 $L^1$ 函数在 $A$ 上几乎处处为常数：对实函数可分别考察有理水平集，每个水平集在 $A$ 上只能是零测或满测，复函数分实虚部。因而 $Tf=-1_Af$ 是范数一的秩一算子，$I+T$ 是保留 $A^c$ 上函数的收缩算子，亦不满足 Daugavet 等式。

因此对于上述两种模型空间，缺少孤立点或原子不是装饰性技术条件。下一章将把秩一等式转成单位球切片的几何性质，并进一步处理紧算子。

## 91.5 习题

<div data-mb-exercise="ch91-ex01">

证明 $T(x)=\varphi(x)y$ 的算子范数等于 $\|\varphi\|\|y\|$，并说明即使泛函不达到范数，该等式仍成立。

</div>

<div data-mb-exercise="ch91-ex02">

在 $C(K)$ 中，若 $d_1,\ldots,d_N$ 有两两不交支撑且范数不超过二，证明 $\sum_j|\varphi(d_j)|\le2\|\varphi\|$。

</div>

<div data-mb-exercise="ch91-ex03">

对具有 Daugavet 性质的 $C(K)$，将有限个局部扰动的证明重写为具体的误差估计：若 $\varphi(x)>\|\varphi\|-\epsilon$ 且 $|y(t_j)|>\|y\|-\epsilon$，求 $N$ 如何影响最终下界。

</div>

<div data-mb-exercise="ch91-ex04">

在有限无原子测度空间中证明任意正测度集可找到任意小的正测度子集。用它与绝对连续性解释 $L^1$ 证明中 $E$ 的存在。

</div>

<div data-mb-exercise="ch91-ex05">

在 $K=\{1,2\}$ 的 $C(K)$ 中，写出 91.4 的秩一算子和 $I+T$ 的矩阵及其算子范数；再说明 $L^1$ 的正测度原子给同样反例的原因。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
