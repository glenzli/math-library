# 第六十八章　Hilbert $C^*$ 模怎样把内积和矩阵同时推广

Hilbert 空间的内积给出数值，而矩阵代数中的列向量可以保留一个算子作为内积值。若希望把这种列向量思想推广到任意 $C^*$ 代数，正性依然有意义，内积的两个变量却必须服从乘法次序。我们将看到，模的范数、秩一算子以及带伴随的算子各自能够保留哪些 Hilbert 空间性质，并通过一个具体的函数模说明：有界模同态未必存在伴随，闭子模也不必有正交补分解。这里的区别将直接决定下一章怎样识别投影生成的代数角。

## 68.1　代数值内积与范数

设 $\mathcal A$ 是非零含幺 $C^*$ 代数。右预 Hilbert $\mathcal A$ 模是一个复线性右 $\mathcal A$ 模 $E$，满足 $x1=x$，并有内积 $\langle x,y\rangle\in\mathcal A$，对第二个变量复线性，满足
$$
\langle x,ya\rangle=\langle x,y\rangle a,\qquad
\langle y,x\rangle=\langle x,y\rangle^*,\qquad
\langle x,x\rangle\ge0,
$$
且 $\langle x,x\rangle=0$ 当且仅当 $x=0$。由对称性得到 $\langle xa,y\rangle=a^*\langle x,y\rangle$。

**命题 68.1（代数值 Cauchy–Schwarz 不等式）。** 对 $x,y\in E$，
$$
\langle y,x\rangle\langle x,y\rangle
\le \|\langle x,x\rangle\|\langle y,y\rangle.
$$

**证明。** 令 $a=\langle x,x\rangle$，$b=\langle x,y\rangle$，$\varepsilon>0$，$r=(a+\varepsilon1)^{-1}$。由连续函数演算，$r$ 正且与 $a$ 交换。将 $z=xrb-y$ 代入内积，得到
$$
0\le\langle z,z\rangle
=\langle y,y\rangle-b^*rb-\varepsilon b^*r^2b,
$$
这里用了 $rar=r-\varepsilon r^2$。另一方面，$r\ge(\|a\|+\varepsilon)^{-1}1$，所以
$$
\frac{b^*b}{\|a\|+\varepsilon}\le b^*rb\le\langle y,y\rangle.
$$
乘以正实数并令 $\varepsilon\downarrow0$，由正锥闭性即得结论。零向量时内积为零，不需要求逆 $a$ 本身。

令 $\|x\|=\|\langle x,x\rangle\|^{1/2}$。利用 $C^*$ 恒等式和上述序不等式的范数单调性，有 $\|\langle x,y\rangle\|\le\|x\|\|y\|$。展开 $\langle x+y,x+y\rangle$ 并用这个界就得到三角不等式；齐次性和正定性直接成立。此外，
$$
\|xa\|^2=\|a^*\langle x,x\rangle a\|\le\|x\|^2\|a\|^2.
$$
若 $E$ 对此范数完备，就称为 Hilbert $\mathcal A$ 模。

最典型的例子是列模 $\mathcal A^n$，$n\ge1$，内积为
$$
\langle x,y\rangle=\sum_{i=1}^n x_i^*y_i.
$$
这满足全部公理。正元素的序及范数三角不等式给出 $\max_i\|x_i\|\le\|x\|\le\sqrt n\max_i\|x_i\|$，于是由 $\mathcal A$ 完备可知列模完备。一般不能把这里的范数替换为坐标范数的欧氏和；例如坐标为作用在互相正交子空间上的非零投影时，二者分别读出 $1$ 和投影数目的平方根。

## 68.2　有伴随的模算子

给 Hilbert $\mathcal A$ 模 $E$，称有界右模线性算子 $T:E\to E$ 可伴随，若存在有界右模线性算子 $S:E\to E$ 使得对所有 $x,y$ 有
$$
\langle Tx,y\rangle=\langle x,Sy\rangle.
$$
若这样的 $S$ 存在，由内积的正定性可知它唯一，记作 $T^*$。用 $\mathcal L(E)$ 表示所有可伴随算子。

**定理 68.2（可伴随算子的 $C^*$ 结构）。** $\mathcal L(E)$ 在合成、伴随和算子范数下是 $C^*$ 代数；若 $E\ne0$，其单位为恒等算子。

**证明。** 伴随定义给出 $(ST)^*=T^*S^*$、$(T^*)^*=T$ 和线性组合的伴随规则。由命题 68.1 及取 $x=y/\|y\|$（$y\ne0$），有
$$
\|y\|=\sup_{\|x\|\le1}\|\langle x,y\rangle\|.
$$
所以 $\|T^*y\|\le\|T\|\|y\|$，应用同样的不等式于 $T^*$ 给出 $\|T^*\|=\|T\|$。而
$$
\|Tx\|^2=\|\langle x,T^*Tx\rangle\|
\le\|T^*T\|\|x\|^2
$$
蕴含 $\|T\|^2\le\|T^*T\|$，反向由范数次乘性得出。

若 $T_k$ 算子范数 Cauchy，则 $T_k^*$ 同样 Cauchy，分别在有界算子空间收敛到 $T,S$。极限保留右模线性，并因内积连续而保留伴随等式，故 $S=T^*$。由此 $\mathcal L(E)$ 完备。若 $E=0$，得到的是零代数。

## 68.3　秩一算子和标准有限列模

对 $x,y\in E$ 定义 $\theta_{x,y}(z)=x\langle y,z\rangle$。模作用的范数界和命题 68.1 给出 $\|\theta_{x,y}\|\le\|x\|\|y\|$，它右模线性且伴随为 $\theta_{y,x}$。直接展开乘积可得
$$
\theta_{x,y}\theta_{u,v}=\theta_{x\langle y,u\rangle,v}.
$$

**命题 68.3（模紧算子理想）。** 秩一算子的线性张成的范数闭包 $\mathcal K(E)$ 是 $\mathcal L(E)$ 的闭双边星理想。

**证明。** 上述乘积和伴随式说明有限线性张成对乘法与伴随封闭。对于 $T\in\mathcal L(E)$，逐向量计算得 $T\theta_{x,y}=\theta_{Tx,y}$，$\theta_{x,y}T=\theta_{x,T^*y}$。取范数闭包即可。

名称“模紧”不是指其作为 Banach 空间上的算子必然紧。例如 $E=\mathcal A$ 时，$\theta_{1,1}$ 就是恒等算子，无限维 $\mathcal A$ 上的恒等算子不是 Banach 空间意义的紧算子。

**命题 68.4（有限列模的矩阵算子）。** 对 $n\ge1$，存在自然等距星同构
$$
\mathcal L(\mathcal A^n)=\mathcal K(\mathcal A^n)\cong M_n(\mathcal A).
$$

**证明。** 设 $e_j$ 为第 $j$ 个标准列。任意右模线性 $T$ 都满足 $Tx=\sum_j (Te_j)x_j$，于是由元素 $t_{ij}=(Te_j)_i$ 组成矩阵。反过来，任何这样的矩阵都定义有界右模同态：按坐标取范数，使用前面的有限列范数等价即可给出有限常数界。逐项展开内积显示矩阵的共轭转置是伴随。矩阵作用映射是星同态，且由测试 $e_j$ 可知单射，故由 $C^*$ 代数的单射星同态等距性可知保持范数。最后，矩阵第 $(i,j)$ 个位置放 $a$、其余全零的作用恰为 $\theta_{e_i a,e_j}$。这些矩阵线性张成全部矩阵代数，所以甚至无需取闭包就已得到全部可伴随算子。

## 68.4　有界模同态不一定可伴随

令 $\mathcal A=C([0,1])$，闭理想 $I=\{f:f(0)=0\}$ 成为 Hilbert $\mathcal A$ 模，内积为 $\bar f g$。包含映射 $J:I\to\mathcal A$ 是等距模同态。若存在伴随 $R:\mathcal A\to I$，就有 $\bar f R(1)=\bar f$ 对全部 $f\in I$ 成立。取 $f(t)=t$ 可知 $R(1)(t)=1$ 对 $t>0$ 成立；连续性于是强制 $R(1)(0)=1$，与 $R(1)\in I$ 矛盾。

这个例子中不能用 Hilbert 空间上“所有有界算子都有伴随”的定理。模的定义仅要求代数值内积，不提供保证每个有界模泛函可由一个向量表示的 Riesz 定理。

## 习题

[查看本章题解](SOLUTIONS.md#第六十八章)

<div data-mb-exercise="ch68-ex01">

**练习 68.1（函数值正交）。** 在 $\mathcal A=C([0,1])$ 的列模 $\mathcal A^2$ 中，令 $x(t)=(1,t)$、$y(t)=(t,-1)$。计算 $\langle x,y\rangle$、$\|x\|$、$\|y\|$ 和 $\|x+y\|$。

</div>

<div data-mb-exercise="ch68-ex02">

**练习 68.2（两个秩一积的差异）。** 在 $\mathcal A=M_2(\mathbb C)$ 的模 $E=\mathcal A$ 中取 $x=E_{11}$、$y=E_{21}$、$u=E_{21}$、$v=E_{11}$，这里 $E_{ij}$ 是矩阵单位。计算 $\theta_{x,y}$、$\theta_{u,v}$ 及其两个次序的合成。

</div>

<div data-mb-exercise="ch68-ex03">

**练习 68.3（矩阵模算子范数）。** 任取 $b\in\mathcal A$，令 $T(x_1,x_2)=(bx_2,0)$。求 $T^*$、$T^*T$ 和 $\|T\|$，不借助具体 Hilbert 空间表示。

</div>

<div data-mb-exercise="ch68-ex04">

**练习 68.4（何时乘法后包含可伴随）。** 沿用 68.4 节的理想 $I$，对 $g\in C([0,1])$ 令 $J_g:I\to\mathcal A$，$J_g(f)=gf$。证明它可伴随当且仅当 $g(0)=0$，并写出存在时的伴随。

</div>

<div data-mb-exercise="ch68-ex05">

**练习 68.5（正交补可以无法分解）。** 在 $\mathcal A=C([0,1])$ 的标准模中，证明上述理想 $I$ 的正交补为零而 $I\ne\mathcal A$。推出不存在值域为 $I$ 的可伴随正交投影。

</div>
