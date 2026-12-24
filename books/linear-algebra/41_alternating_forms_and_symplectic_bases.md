# 第四十一章　交替双线性型与成对基：为什么反对称矩阵的秩总是偶数

实对称矩阵的合同分类可以通过逐个方向配方来进行。反对称矩阵却具有不同的性质：任何向量和自身配成的双线性型值都是零，因此没有一个非零的一维二次型方向可像对称情形那样直接消去。必须成对寻找两个向量，使它们之间的型值非零，然后沿所张成的二维子空间进行分解。本章证明这种配对过程能将任何交替双线性型化成若干相同的二维标准块与一个零块，从而解释秩的偶数性质。对于非退化情形，还能精确计算正交补的维数，并将各向同性子空间延拓到恰半维的极大子空间。

## 41.1 交替型、反对称矩阵与根空间

固定有限维向量空间 $V$，底域为 $\mathbb R$ 或 $\mathbb C$。本章的型 $\omega:V\times V\to\mathbb F$ 在两个变量上都线性，不是复内积那样对其中一个变量共轭线性。

**定义 41.1。** 若 $\omega(v,v)=0$ 对每个 $v\in V$ 成立，称 $\omega$ 为交替双线性型。由双线性展开，
$$
0=\omega(v+w,v+w)=\omega(v,w)+\omega(w,v),
$$
故 $\omega(v,w)=-\omega(w,v)$。反过来，在实数或复数域上，后一式意味着 $2\omega(v,v)=0$，即交替性。这也是只讨论特征不等于二的底域时两种定义等价的原因。

在一组基 $(e_1,\dots,e_n)$ 下，定义矩阵 $A$ 的元素 $a_{ij}=\omega(e_i,e_j)$，则 $\omega(v,w)=v^{\mathsf T}Aw$、$A^{\mathsf T}=-A$。这里即使在复数域也用普通转置，而非共轭转置。更换基的矩阵设为 $S$（新基向量作为列），则新矩阵是 $S^{\mathsf T}AS$，即合同变换。

定义根空间
$$
R_\omega=\{v\in V:\omega(v,w)=0\text{ 对每个 }w\in V\}.
$$
由反对称性它也等于右侧的根，因此矩阵表示下就是 $\ker A$。若 $R_\omega=\{0\}$，称 $\omega$ 非退化。对任何子空间 $W\le V$，定义
$$
W^\omega=\{v\in V:\omega(w,v)=0\text{ 对每个 }w\in W\}.
$$
这叫交替型下的正交补，与通常正定内积中的正交补是不同概念。例如任意一维子空间都包含在自己的 $W^\omega$ 内，因为交替性使每个向量和自身的型值为零。

## 41.2 一个非退化二维块足以消去两个方向

**引理 41.2（配对消元）。** 若交替型 $\omega$ 不恒为零，则存在 $e,f\in V$ 使 $\omega(e,f)=1$。令 $H=\operatorname{span}(e,f)$，则 $\dim H=2$，其限制型非退化，且
$$
V=H\oplus H^\omega .
$$

**证明。** 因 $\omega$ 不恒零，存在向量 $e,f_0$ 使 $\omega(e,f_0)\ne0$，将 $f_0$ 除以该标量得到 $f$。因为 $\omega(e,e)=0$，两向量不可能成比例，故 $H$ 为二维。它在基 $(e,f)$ 下的矩阵为
$$
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
$$
其行列式为一，故限制型非退化。固定任意 $v\in V$，定义
$$
v_0=v-\omega(v,f)e-\omega(e,v)f.
$$
直接计算 $\omega(v_0,f)=\omega(v,f)-\omega(v,f)=0$ 与 $\omega(e,v_0)=\omega(e,v)-\omega(e,v)=0$，于是 $v_0\in H^\omega$。这说明每个向量都可写为 $H$ 中向量与 $H^\omega$ 中向量之和。二者交为零，因为若 $h\in H\cap H^\omega$，则 $h$ 与整个 $H$ 的型值均为零，由在 $H$ 上的非退化性得 $h=0$。故为直和。$\square$

注意这是关于交替型的正交直和，两个子空间之间的型值为零；并非说在某个预先固定的 Euclidean 内积下，二者一定正交。

**定理 41.3（交替型标准形）。** 任意有限维交替双线性型 $\omega$ 都有一组基使其矩阵化为
$$
J^{\oplus r}\oplus 0_{n-2r}
=\operatorname{diag}(\underbrace{J,\dots,J}_{r\text{ 个}},0),
\qquad 0\le 2r\le n=\dim V.
$$
因此 $\operatorname{rank}A=2r$ 为偶数；两交替型在相同维数的空间上合同等价当且仅当秩相同。

**证明。** 对 $n$ 归纳。若型恒为零，任取基即得零矩阵。否则由引理 41.2，非退化二维块 $H$ 和其正交补构成直和，交叉型值全为零。因此在 $H$ 上使用 $(e,f)$，只需对低二维的 $H^\omega$ 的交替型使用归纳。将所得基与 $(e,f)$ 合并，得到标准形。每个 $J$ 可逆且其秩为二，零块的秩为零，因此全秩为 $2r$。合同保持秩；反过来，维数和秩确定标准形中的 $J$ 块数与零块大小，所以秩相同的两型可通过标准基互相合同。$\square$

特别地，奇数维上的交替型一定退化；这也可由 $\det A=\det A^{\mathsf T}=\det(-A)=(-1)^n\det A$ 直接看出。但标准形比奇数维行列式为零更强，因为它给出任何维数下秩的偶数性质以及合同分类。

## 41.3 非退化情形中的正交补与半维方向

现在假设 $V$ 上的交替型非退化，故 $n=2r$。此时常称 $(V,\omega)$ 为辛向量空间；这里只涉及有限维线性代数结构，不需要任何流形或微分形式理论。

**命题 41.4（正交补维数）。** 对任意子空间 $W\le V$，有
$$
\dim W^\omega=2r-\dim W,\qquad (W^\omega)^\omega=W.
$$

**证明。** 非退化性保证线性映射 $\Phi:V\to V^*$，定义为 $\Phi(v)(w)=\omega(w,v)$，核为零；两侧维数相等，故为同构。将函数限制到 $W$ 给满射 $V^*\to W^*$（任意 $W$ 上的线性泛函可通过扩展一组基延拓至 $V$）。复合 $V\to W^*$ 因而满射，核正是 $W^\omega$，秩零化度公式给第一个维数等式。

由于反对称性，$W\subseteq(W^\omega)^\omega$。再用已证公式得
$$
\dim (W^\omega)^\omega=2r-\dim W^\omega=\dim W.
$$
涵盖且维数相同，两个子空间相等。$\square$

**定义 41.5。** 若对所有 $w,w'\in W$ 均有 $\omega(w,w')=0$，称 $W$ 为各向同性子空间（isotropic subspace）。这等价于 $W\subseteq W^\omega$。若 $W=W^\omega$，则称其为 Lagrangian 子空间，由命题 41.4 可知，此时 $\dim W=r$。

**定理 41.6。** 各向同性子空间的维数至多 $r$；每个各向同性子空间都包含于某个 $r$ 维各向同性子空间。因而各向同性的极大子空间、$r$ 维各向同性子空间与满足 $W=W^\omega$ 的子空间是同一类。

**证明。** 由 $W\subseteq W^\omega$ 及命题 41.4，
$$
\dim W\le 2r-\dim W,
$$
故 $\dim W\le r$。若 $\dim W<r$，则 $\dim W^\omega>\dim W$，可从 $W^\omega\setminus W$ 取一个向量 $z$。新空间 $W'=W+\mathbb F z$ 仍各向同性：原空间内部型值为零，$z$ 与其中每个向量之间型值也为零，且 $\omega(z,z)=0$。因此可增加一维。反复有限次，直到得到 $r$ 维空间。若 $W$ 已有维数 $r$，则包含 $W\subseteq W^\omega$ 以及两者维数相同给 $W=W^\omega$，无法再扩张为更大的各向同性空间。反之维数较小的总可扩张，故三种刻画等价。$\square$

在标准块基中，所有 $e_i$ 张成的 $r$ 维空间与所有 $f_i$ 张成的另一个 $r$ 维空间均为 Lagrangian；二者之间存在交替型的非退化配对。这与通常正定内积中“向量和自身内积为零就只能是零向量”完全不同。

## 41.4 给指定的半维方向补齐成辛基

**命题 41.7。** 若 $L$ 是 Lagrangian 子空间，并预给任意一组基 $e_1,\ldots,e_r$，则存在 $f_1,\ldots,f_r$ 使
$$
\omega(e_i,e_j)=0,\qquad \omega(f_i,f_j)=0,\qquad \omega(e_i,f_j)=\delta_{ij}
\quad(1\le i,j\le r).
$$
特别地，$(e_1,f_1,\ldots,e_r,f_r)$ 是 $V$ 的一组交替型标准块基。

**证明。** 由命题 41.4 的证明，映射 $V\to L^*$，$v\mapsto \omega(\,\cdot\,,v)|_L$ 满射。对每个固定的 $j\in\{1,\ldots,r\}$，选 $g_j$ 实现与 $e_j$ 对应的对偶泛函，即 $\omega(e_i,g_j)=\delta_{ij}$。这些 $g_j$ 与 $e_i$ 合在一起已经线性无关：若 $\sum a_i e_i+\sum b_jg_j=0$，对每个 $e_k$ 取作为左变量的型值，得 $b_k=0$；再由 $e_i$ 为基得所有 $a_i=0$。但 $\omega(g_i,g_j)$ 未必为零。

令 $c_{ij}=\tfrac12\omega(g_i,g_j)$，并定义
$$
f_j=g_j+\sum_{i=1}^r c_{ij}e_i .
$$
因为 $L$ 各向同性，仍有 $\omega(e_i,f_j)=\delta_{ij}$。对两个新向量直接展开，
$$
\omega(f_i,f_j)
=\omega(g_i,g_j)-c_{ij}+c_{ji}=0,
$$
最后一步用 $\omega(g_j,g_i)=-\omega(g_i,g_j)$。系数二分之一在实数或复数域中有意义。于是全部所需配对关系成立；依相同的线性无关论证，这 $2r$ 个向量为基。在成对排序下，型矩阵正是 $J^{\oplus r}$。$\square$

这给出从指定半维方向出发的构造，而不是先任意做标准化再要求已有的 Lagrangian 基和某组标准坐标巧合一致。

## 习题

<div data-mb-exercise="ch41-ex01">

**41.1** 对矩阵 $A=\begin{pmatrix}0&2&0\\-2&0&3\\0&-3&0\end{pmatrix}$，验证交替性，计算秩与根空间，并找一对满足 $\omega(e,f)=1$ 的向量。

</div>

<div data-mb-exercise="ch41-ex02">

**41.2** 在二维标准交替型 $\omega(v,w)=v^{\mathsf T}Jw$ 中，取 $e=(1,1)^\mathsf T,f=(0,1)^\mathsf T$，检验配对关系。对 $v=(3,4)^\mathsf T$ 用引理 41.2 写成 $e,f$ 的线性组合。

</div>

<div data-mb-exercise="ch41-ex03">

**41.3** 在四维标准块基 $(e_1,f_1,e_2,f_2)$ 下，取 $W=\operatorname{span}(e_1)$。计算 $W^\omega$、$(W^\omega)^\omega$ 并给出一个包含 $W$ 的 Lagrangian 子空间。

</div>

<div data-mb-exercise="ch41-ex04">

**41.4** 在同一个四维辛空间中，令 $L=\operatorname{span}(e_1,e_2)$，判断它是否 Lagrangian；令 $H=\operatorname{span}(e_1,f_1)$，判断它是否各向同性，计算其正交补，并比较两个二维子空间为何性质不同。

</div>

<div data-mb-exercise="ch41-ex05">

**41.5** 在四维标准块基中，预给 $L$ 的基 $(e_1,e_2)$，先选 $g_1=f_1+e_2,g_2=f_2$。计算 $\omega(g_1,g_2)$，按命题 41.7 的修正公式得到新的一对补向量，并核对它们的相互型值为零。

</div>
