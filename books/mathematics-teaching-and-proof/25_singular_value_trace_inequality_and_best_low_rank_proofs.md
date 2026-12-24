# 第二十五章　奇异值迹不等式与低秩逼近的最优证书

实对称矩阵的谱变分依赖一套正交特征向量。对一个一般的矩形矩阵，合适的替代物是两侧的奇异向量和非负的奇异值。若要比较两个矩阵的 Frobenius 内积，就必须同时处理行方向和列方向的变化；只将两个矩阵各自的奇异值乘起来求和，并不能得到实际内积。但是这个和值确实给出一个锐的上界，本章将它化为一个非负权重矩阵的容量约束问题，再用这个上界证明常用的低秩逼近误差界，明确区分证明的下界与构造达到下界的候选。

## 25.1 两侧正交方向与非负权矩阵

设实矩阵 $A,B$ 均为 $m\times n$，令 $p=\min(m,n)$。取奇异值分解的紧写法

$$
A=\sum_{i=1}^p a_i u_i v_i^\mathsf T,\qquad
B=\sum_{j=1}^p b_j s_j t_j^\mathsf T,
$$

其中 $a_1\ge\cdots\ge a_p\ge0$、$b_1\ge\cdots\ge b_p\ge0$ 是两者奇异值（允许为零），$u_i,s_j$ 分别为 $\mathbb R^m$ 中的标准正交向量组，$v_i,t_j$ 分别为 $\mathbb R^n$ 中的标准正交向量组。Frobenius 内积为

$$
\langle A,B\rangle_{\mathrm F}=\operatorname{tr}(A^\mathsf TB)
=\sum_{i,j} a_i b_j (u_i^\mathsf T s_j)(v_i^\mathsf Tt_j).
$$

上述两个方向的内积可以是负数；只对其中一侧取平方，并不能直接表示真实的矩阵内积。为建立上界，定义

$$
w_{ij}=\tfrac12[(u_i^\mathsf T s_j)^2+(v_i^\mathsf Tt_j)^2].
$$

由 $2|xy|\le x^2+y^2$，有
$|(u_i^\mathsf T s_j)(v_i^\mathsf Tt_j)|\le w_{ij}$。同时 $w_{ij}\ge0$，且由 Bessel 不等式对每个固定的 $i,j$ 分别给出

$$
\sum_j w_{ij}\le1,\qquad \sum_i w_{ij}\le1.
$$

这里两套向量可能只张成环境空间的一部分，因此不应误把这些和都写成等号。我们真正需要的只是行列上界。

## 25.2 用所有前缀矩形的容量证明迹不等式

**引理 25.1（行列受限非负权的加权界）。** 设 $a,b$ 是两个按非增序排列的非负 $p$ 维实向量，$W=(w_{ij})$ 非负且每行、每列和至多为一，则

$$
\sum_{i,j}a_i b_j w_{ij}\le\sum_{i=1}^p a_i b_i.
$$

**证明。** 前 $k$ 行与前 $l$ 列构成的矩形和不大于 $k$，也不大于 $l$，所以

$$
\sum_{i\le k,j\le l}w_{ij}\le\min(k,l).
$$

记 $a_{p+1}=b_{p+1}=0$，差分 $d_k=a_k-a_{k+1}\ge0$、$e_l=b_l-b_{l+1}\ge0$。于是 $a_i=\sum_{k=i}^p d_k$，$b_j=\sum_{l=j}^p e_l$。交换四个有限求和，得到

$$
\begin{aligned}
\sum_{i,j}a_i b_j w_{ij}
&=\sum_{k,l}d_k e_l\sum_{i\le k,j\le l}w_{ij}\\
&\le\sum_{k,l}d_k e_l\min(k,l)
=\sum_i a_i b_i.
\end{aligned}
$$

最后一个等号因为 $\min(k,l)=\sum_{i\le k,i\le l}1$，再次交换求和即得。全部差分系数非负，所以前缀矩形的容量比较可以逐项相加。$\square$

这是一个有用的证明构造：按权值差分重新组织目标，使所有权值非负，也就把难以直接判断的全矩阵加权式化为若干简单的非负计数约束。

**定理 25.2（von Neumann 奇异值迹不等式）。** 对任意同型实矩阵 $A,B$，

$$
|\operatorname{tr}(A^\mathsf TB)|
\le\sum_{i=1}^p\sigma_i(A)\sigma_i(B).
$$

**证明。** 使用第25.1节的内积展开，取绝对值并逐项用 $w_{ij}$ 控制。因奇异值均非负，

$$
|\langle A,B\rangle_{\mathrm F}|
\le\sum_{i,j}a_i b_j w_{ij}\le\sum_i a_i b_i,
$$

第二个不等式由引理25.1 得出。如果给定 $A$ 及 $B$ 的目标奇异值，把 $B$ 选为 $\sum_i b_i u_i v_i^\mathsf T$，其奇异值按原给定值排列，且内积恰为 $\sum_i a_i b_i$。故上界可达到。将整矩阵取负则达到相反号的边界。$\square$

证明展示了为何“对齐奇异方向”有效：两侧正交匹配均变成同样的对角配对，而非负权前缀容量的上界也随之达到。这给出了一份明确的达到上界的证书，但不应直接宣称所有取等矩阵都有完全同一个唯一奇异向量基，因为重奇异值和零奇异值可能带来自由选择。

## 25.3 谱范数与核范数的对偶

定义谱范数和核范数分别为

$$
\|A\|_{\rm op}=\sigma_1(A),\qquad
\|A\|_*=\sum_{i=1}^p\sigma_i(A).
$$

谱范数等于最大单位向量伸长率，核范数则是所有奇异值之和。

**推论 25.3（矩阵范数对偶）。** 有

$$
\|A\|_*=\max_{\|B\|_{\rm op}\le1}\langle A,B\rangle_{\mathrm F},
\qquad
\|A\|_{\rm op}=\max_{\|B\|_*\le1}\langle A,B\rangle_{\mathrm F}.
$$

**证明。** 若 $\|B\|_{\rm op}\le1$，所有 $b_i\le1$，迹不等式给出内积不超过 $\sum_i a_i$。选择 $B=\sum_i u_iv_i^\mathsf T$，它的 $p$ 个奇异值均为一，故谱范数为一且内积达到 $\sum_i a_i$。若 $\|B\|_*\le1$，则 $\sum_i b_i\le1$，迹不等式使内积不超过 $a_1\sum_i b_i\le a_1$，取 $B=u_1v_1^\mathsf T$ 就达到该值，且核范数为一。当 $A=0$ 时同样成立，或直接选零矩阵。$\square$

这两个公式也可用于证明核范数确是范数：齐次性和非退化性来自奇异值定义，三角不等式来自它作为一族线性泛函最大值的对偶表达。一个范数最大值式既可用于理论上界，也能由选定的奇异向量证书验证具体最大值。

## 25.4 最佳低秩逼近的误差下界

设 $0\le k<p$，希望在所有 $\operatorname{rank}(B)\le k$ 的同型矩阵中寻找与 $A$ 接近的矩阵。记奇异值截断

$$
A_k=\sum_{i=1}^k a_i u_i v_i^\mathsf T
$$

（$k=0$ 时取零矩阵）。

**定理 25.4（Frobenius 最佳低秩逼近）。** 有

$$
\min_{\operatorname{rank}(B)\le k}\|A-B\|_{\mathrm F}
=\left(\sum_{i>k}a_i^2\right)^{1/2},
$$

而 $A_k$ 是达到最小值的一种构造。

**证明。** 对任意矩阵 $B$ 的奇异值 $b_i$，由迹不等式，

$$
\begin{aligned}
\|A-B\|_{\mathrm F}^2
&=\sum_i a_i^2+\sum_i b_i^2-2\langle A,B\rangle_{\mathrm F}\\
&\ge\sum_i(a_i-b_i)^2.
\end{aligned}
$$

若秩至多为 $k$，则 $b_i=0$ 于 $i>k$，所以上式不小于 $\sum_{i>k}a_i^2$。另一方面，$A-A_k=\sum_{i>k}a_i u_i v_i^\mathsf T$，这些秩一矩阵相互 Frobenius 正交，故其范数平方恰为 $\sum_{i>k}a_i^2$。因此下界被具体的秩至多 $k$ 的候选恰好达到，最小值及存在性都得到证明。$\square$

**定理 25.5（谱范数最佳低秩逼近）。** 有

$$
\min_{\operatorname{rank}(B)\le k}\|A-B\|_{\rm op}=a_{k+1},
$$

同样可由 $A_k$ 达到。

**证明。** 由秩-零度关系，$\ker B$ 在 $\mathbb R^n$ 中的维数至少为 $n-k$。令 $V=\operatorname{span}(v_1,\ldots,v_{k+1})$，维数为 $k+1$，所以与 $\ker B$ 的交集非零。从中取单位向量 $x=\sum_{i\le k+1}c_i v_i$。因为 $Bx=0$ 且 $Ax=\sum_{i\le k+1}a_i c_i u_i$，

$$
\|(A-B)x\|_2^2=\sum_{i\le k+1}a_i^2 c_i^2
\ge a_{k+1}^2\sum_i c_i^2=a_{k+1}^2.
$$

故任何秩至多 $k$ 的 $B$ 的谱误差至少为 $a_{k+1}$。对 $B=A_k$，剩余矩阵的最大奇异值恰为 $a_{k+1}$，达到该界。$\square$

两种范数的下界证明并不相同：Frobenius 范数可通过迹不等式，将所有未保留的奇异值逐项平方相加；谱范数通过维数相交找出一个未被任何秩 $k$ 矩阵同时捕捉的单位向量。它们最后共享同一截断构造，但不能因此把两种误差解释为同一个数。

## 习题

<div data-mb-exercise="ch25-ex01">

令 $A=\operatorname{diag}(3,1)$，$B=\begin{pmatrix}0&2\\1&0\end{pmatrix}$。求迹内积和由 von Neumann 不等式给出的上界，再给出一个具有 $B$ 相同奇异值且对 $A$ 达到上界的矩阵。

</div>

<div data-mb-exercise="ch25-ex02">

设 $A$ 是 $3\times2$ 矩阵，前两行分别为 $(3,0),(0,1)$，最后一行零。给出谱范数与核范数，以及各自对偶公式中达到最大值的矩阵。

</div>

<div data-mb-exercise="ch25-ex03">

若 $a=(5,2,1)$，$b=(4,3,0)$，取非负矩阵 $W=\begin{pmatrix}1/2&1/2&0\\1/2&0&1/2\\0&1/2&1/2\end{pmatrix}$。直接求 $\sum_{ij}a_i b_j w_{ij}$ 与 $\sum_i a_i b_i$，指出在哪个前缀矩形上出现严格容量亏量。

</div>

<div data-mb-exercise="ch25-ex04">

设 $A=\operatorname{diag}(5,3,1)$。求其最佳秩至多一的 Frobenius 与谱范数逼近误差，并给出同时达到两种最小值的矩阵。说明谱误差下界对应的交空间维数论证。

</div>

<div data-mb-exercise="ch25-ex05">

设 $A=\operatorname{diag}(4,2,2)$，求最佳秩至多二的两种范数误差，并构造两个不同的最小解。讨论为什么仅从截断构造不能推出唯一性。

</div>
