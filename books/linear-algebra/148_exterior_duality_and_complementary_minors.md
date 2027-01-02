# 第一百四十八章　外幂对偶与 Jacobi 互补子式恒等式

外幂矩阵的元素为原线性变换的各阶子式。若原矩阵可逆，则原矩阵的子式与其逆矩阵中对应的互补子式存在恒等关系。这一关系通常称为 Jacobi 互补子式恒等式。借助上一章的 Hodge 星算子，它可以从有向体积在一般线性变换下的缩放性质直接推出。本章讨论可逆变换的互补次数外幂之间的对偶关系、余子式的无逆定义，以及由外幂秩公式得到的子式矩阵秩。

## 148.1 互补次数外幂的配对及对偶公式

设 $V=\mathbb R^n$ 配备标准内积和固定取向，$A:V\to V$ 是可逆线性变换。对每个 $0\le k\le n$，记 $A_k=\bigwedge^k A$，且 $A_0=1$。由外幂及其内积的定义，$A_k^*=\bigwedge^k(A^{\mathsf T})$，这是因为纯外积间的内积是原内积矩阵的行列式，将 $A$ 从内积的一个位置移至另一个位置等价于取转置。

对 $\alpha\in\bigwedge^k V$、$\beta\in\bigwedge^{n-k}V$，由 Hodge 星的基定义，有
$$
\alpha\wedge\beta=\langle *_k\alpha,\beta\rangle\Omega.
\tag{148.1}
$$
只需在外幂基上验证：当指标集互补时，两边的系数都是对应的排列符号；当不互补时两边都是零，再由双线性性得到一般结论。由于顶次外幂的作用为 $\det A$，又有
$$
(A_k\alpha)\wedge(A_{n-k}\beta)
=(\det A)\alpha\wedge\beta.
\tag{148.2}
$$

**定理 148.1（可逆变换的外幂对偶）。** 对任意可逆实矩阵 $A$ 及 $0\le k\le n$，有
$$
*_k(\bigwedge^kA)
=(\det A)\bigl(\bigwedge^{n-k}A^{-\mathsf T}\bigr)*_k,
\tag{148.3}
$$
其中 $A^{-\mathsf T}=(A^{-1})^{\mathsf T}$。

**证明。** 将 (148.1) 代入 (148.2)，对所有 $\alpha,\beta$ 得
$$
\langle *_k A_k\alpha,A_{n-k}\beta\rangle
=(\det A)\langle *_k\alpha,\beta\rangle.
$$
将 $A_{n-k}$ 通过其伴随移至内积的第一位置，有
$$
\langle A_{n-k}^* *_k A_k\alpha,\beta\rangle
=(\det A)\langle *_k\alpha,\beta\rangle.
$$
由于 $\beta$ 遍历整个补次数外幂空间，内积非退化，故
$$
A_{n-k}^* *_k A_k=(\det A)*_k.
$$
可逆性保证 $A_{n-k}^*$ 可逆，且其逆为 $\bigwedge^{n-k}A^{-\mathsf T}$，从左侧乘以该逆算子即得 (148.3)。$\square$

当 $A$ 正交时 $A^{-\mathsf T}=A$，(148.3) 退化为上一章的正交变换星恒等式。一般可逆矩阵中额外出现逆转置，体现非等距变换对互补方向的内积关系的影响。

## 148.2 Jacobi 互补子式恒等式

设 $I,J$ 为 $\{1,\ldots,n\}$ 中各含 $k$ 个元素的递增指标集。令 $A[I,J]$ 表示取行集 $I$ 和列集 $J$ 按递增顺序得到的 $k\times k$ 子矩阵。按上一章的体积取向，$\varepsilon_I,\varepsilon_J$ 为对应补集的排列符号。外幂的坐标公式给
$$
(\bigwedge^kA)e_J=\sum_{|I|=k}\det A[I,J]\,e_I.
\tag{148.4}
$$

**推论 148.2（Jacobi 互补子式）。** 对可逆矩阵 $A$，有
$$
\det A[I,J]
=\varepsilon_I\varepsilon_J\det A\,
\det(A^{-1}[J^c,I^c]).
\tag{148.5}
$$
当 $k=0$ 或 $k=n$ 时，空子式的行列式按约定取一。

**证明。** 将 (148.3) 作用于固定的外幂基向量 $e_J$。由 (148.4)，左端的 $e_{I^c}$ 坐标为 $\varepsilon_I\det A[I,J]$。右端先作用 $*_k$，得到 $\varepsilon_J e_{J^c}$，再作用 $\bigwedge^{n-k}A^{-\mathsf T}$，所以同一 $e_{I^c}$ 坐标为
$$
\varepsilon_J\det A\,\det(A^{-\mathsf T}[I^c,J^c]).
$$
后一子矩阵为 $A^{-1}[J^c,I^c]$ 的转置，行列式相等。比较坐标并乘以 $\varepsilon_I$，即得 (148.5)。$\square$

符号可写成更显式的指标和形式：
$$
\varepsilon_I=(-1)^{\sum_{i\in I} i-k(k+1)/2},
$$
因为对于递增序列中第 $\ell$ 个元素 $i_\ell$，排在它之前而不在 $I$ 中的元素恰有 $i_\ell-\ell$ 个，计算这些逆序对总数即可。故两个符号的乘积也等于 $(-1)^{\sum_{i\in I}i+\sum_{j\in J}j}$。在逆矩阵中互补行、列指标对调；对非对称矩阵不能忽略此对调。

## 148.3 余子式矩阵的外幂表示

取 $k=n-1$，各补集只包含一个指标。对每个固定 $1\le i,j\le n$，取 $I=\{1,\ldots,n\}\setminus\{i\}$、$J=\{1,\ldots,n\}\setminus\{j\}$。由 (148.5) 得
$$
(-1)^{i+j}\det A[I,J]=(\det A)(A^{-1})_{ji}.
$$
左侧就是 $A$ 的 $(i,j)$ 代数余子式。因此余子式矩阵 $\operatorname{cof} A$ 和伴随矩阵满足
$$
\operatorname{cof} A=(\det A)A^{-\mathsf T},\qquad
\operatorname{adj}A=(\operatorname{cof} A)^{\mathsf T}=(\det A)A^{-1}.
\tag{148.6}
$$
当 $A$ 奇异时，含逆矩阵的表达式无定义，但是按子式定义的 $\operatorname{cof}A$ 和 $\operatorname{adj}A$ 仍然存在。特别地，星算子给出适用于任意实方阵的恒等式。

**命题 148.3（余子式矩阵的 Hodge 表示）。** 对任意实方阵 $A$，
$$
*_{n-1}(\bigwedge^{n-1}A)(*_{n-1})^{-1}
=\operatorname{cof}A
\tag{148.7}
$$
（右侧在标准基下表示，$*_{n-1}$ 识别 $\bigwedge^{n-1}V$ 与 $V$）。

**证明。** 对可逆 $A$，(148.3) 在 $k=n-1$ 时直接给出左侧等于 $(\det A)A^{-\mathsf T}$，由 (148.6) 即等于余子式矩阵。对奇异 $A$，取趋于零的实数 $t\to0$ 且避开 $\det(A+tI)=0$ 的有限个实根；矩阵 $A+tI$ 可逆并趋近 $A$。左侧各元素是固定次数的子式线性组合，右侧各元素也是子式，因此两边都连续。故可逆矩阵上的等式在极限矩阵上仍成立。$\square$

这说明余子式变换可以内在地解释为补维数外积的普通变换，其定义不依赖矩阵可逆性。

## 148.4 外幂矩阵与余子式矩阵的秩

对任意线性变换 $A$（不要求可逆），设 $\operatorname{rank}A=r$。其第 $k$ 次外幂的像为 $\bigwedge^k(\operatorname{im}A)$。事实上，任何经 $\bigwedge^kA$ 所得的纯外积都由 $A$ 的像中向量构成，故像包含于该空间；反之任意像中向量的外积均可分别选取原像，再由相应的纯外积映得，而这类纯外积张成 $\bigwedge^k(\operatorname{im}A)$。所以
$$
\operatorname{rank}(\bigwedge^k A)=\binom r k,
\tag{148.8}
$$
当 $k>r$ 时二项式系数约定为零。结合 (148.4)，这也就是由所有 $k$ 阶子式排列成的矩阵的秩。特别地，当 $n\ge2$，由 (148.7) 得
$$
\operatorname{rank}(\operatorname{cof}A)=
\begin{cases}
n,&r=n,\\
1,&r=n-1,\\
0,&r\le n-2.
\end{cases}
$$
由此可以直接判定奇异矩阵的余子式矩阵的秩，无须逐一计算全部 $(n-1)$ 阶子式。

## 习题

<div data-mb-exercise="ch148-ex01">

**148.1** 对可逆矩阵 $A=\begin{pmatrix}1&2&0\\0&3&1\\0&0&2\end{pmatrix}$，取 $I=(1,2),J=(2,3)$。分别计算原矩阵子式与逆矩阵的互补子式，核对 (148.5) 的符号和数值。

</div>

<div data-mb-exercise="ch148-ex02">

**148.2** 沿用习题 148.1 的矩阵，改取 $I=(1,3),J=(2,3)$，验证互补子式恒等式在符号为负的情形仍正确。

</div>

<div data-mb-exercise="ch148-ex03">

**148.3** 对三阶实对角矩阵 $A=\operatorname{diag}(2,3,0)$，通过二次外幂和 Hodge 星计算余子式矩阵，并解释为什么公式 $(\det A)A^{-\mathsf T}$ 在该例不能直接使用。

</div>

<div data-mb-exercise="ch148-ex04">

**148.4** 假设五阶线性变换 $A$ 的秩等于三。求其第零到第五次外幂的秩，并根据这些结果判断四阶和五阶子式是否全部为零。

</div>

<div data-mb-exercise="ch148-ex05">

**148.5** 对任意可逆实矩阵 $A$ 与任意一对相同大小的互补指标数据 $I,J$，由 (148.5) 证明原子式 $\det A[I,J]$ 等于零，当且仅当逆矩阵对应的互补子式为零，并说明忽略逆矩阵中的行列交换可能造成什么错误。

</div>
