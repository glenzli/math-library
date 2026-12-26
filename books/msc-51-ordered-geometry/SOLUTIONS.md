# 习题解答

## 第一章　从仿射直线的介于关系读出方向

<div data-mb-solution="og-line-parameter-answer" data-mb-for="og-line-parameter">

**解答 1.1。** $t=5$ 对应点 $(11,3)$，而新方向 $(-4,-2)$ 是旧方向 $(2,1)$ 的 $-2$ 倍。所以 $t=5-2s$，从而 $S,P,Q,R$ 的新参数依次为 $7/2,5/2,1,0$。$7/2>5/2>1$ 给出 $\mathrm B(S,P,Q)$ 为真，$5/2>1>0$ 给出 $\mathrm B(P,Q,R)$ 为真。对 $\mathrm B(Q,R,S)$，新坐标 $0$ 小于另两个坐标 $1$ 和 $7/2$，所以该关系为假。

</div>

<div data-mb-solution="og-affine-invariance-answer" data-mb-for="og-affine-invariance">

**解答 1.2。** 对 $A,C\in F^d$ 和 $u\in F$，直接代入得到

$$
T((1-u)A+uC)=(1-u)T(A)+uT(C).
$$

若 $\mathrm B(A,B,C)$，则 $A\ne C$ 且存在 $0<u<1$ 使左边等于 $T(B)$。因 $M$ 单射，$T(A)\ne T(C)$，所以 $\mathrm B(T(A),T(B),T(C))$。反过来，若这个像上的介于关系成立，由公式知 $T(B)=T((1-u)A+uC)$ 对某个 $0<u<1$ 成立。根据单射性，原来的点相等，且 $A\ne C$，故 $\mathrm B(A,B,C)$。

取非单射映射 $T:F^2\to F,\ T(x,y)=x$，以及 $A=(0,0),B=(1,1),C=(2,0)$。三个像为 $0,1,2$，满足严格介于关系。点 $B$ 的第二坐标为一，而线段 $[A,C]$ 上所有点的第二坐标为零，故原来的三点不满足该关系。

</div>

<div data-mb-solution="og-split-segment-answer" data-mb-for="og-split-segment">

**解答 1.3。** 用 $A+t(C-A)$ 给 $AC$ 参数化。$A,C$ 的参数是 $0,1$，$B$ 的参数为某个 $b\in(0,1)$。$[A,B]$ 上的点用这个参数表示为 $t=ub$，其中 $0\le u\le1$。由于 $b>0$，正好得到 $0\le t\le b$。$[B,C]$ 上的点用这个参数表示为 $t=b+u(1-b)$，其中 $0\le u\le1$。由于 $1-b>0$，正好得到 $b\le t\le1$。在 $0\le t\le1$ 内，这两个参数段的并是全段、交为 $t=b$，故原命题成立。参数的严格不等式给出

$$
(A,C)=(A,B)\ \cup\ \{B\}\ \cup\ (B,C),
$$

三部分互不相交。

</div>

<div data-mb-solution="og-two-field-orders-answer" data-mb-for="og-two-field-orders">

**解答 1.4。** $\sigma$ 是域自同构，逆映射是它自身。用 $\sigma$ 拉回一个全序仍得到全序。加同一个元素和正数相乘的条件分别由 $\sigma$ 保持加法与乘法得到，所以 $<_{\sigma}$ 是域序。因为 $\sigma$ 固定每个 $k$ 中的元素，拉回的序仍延伸 $k$。在终值序中 $0<1<T$，因此 $1$ 在 $0,T$ 之间。在新序中 $\sigma(T)=-T<0$、$\sigma(1)=1$，于是 $T<_{\sigma}0<_{\sigma}1$，中间点改为 $0$。同一个域的这两种序给出了不同的介于关系。

</div>

<div data-mb-solution="og-no-least-bound-answer" data-mb-for="og-no-least-bound">

**解答 1.5。** 由定理 1.3，$T$ 是点列的上界。若 $b$ 为任一个上界，则对每个正整数 $n$，$b\geq n+1$，所以 $b-1\geq n$。$b-1$ 也是上界，且严格小于 $b$，故没有最小上界。再取正有理数 $q$。由于 $T>1/q$，有 $1/T<q$，所以没有正有理数位于 $(0,1/T)$。对每个整数 $m\geq2$，$1/(mT)$ 在这一开线段内。不同的 $m$ 给出不同的点，因为 $T\ne 0$，且正整数的像在有序域中彼此不同。

</div>

## 第二章　直线怎样截过三角形

<div data-mb-solution="og-determinant-side-answer" data-mb-for="og-determinant-side">

**解答 2.1。** $Q-P=(2,1)$，对 $X=(x,y)$ 有 $h(X)=2y-(x-1)$，故直线为 $2y-x+1=0$。交换 $P,Q$ 后，

$$
\det(P-Q,X-Q)=\det(-(Q-P),X-P-(Q-P))=-h(X).
$$

因此两个开半平面的符号互换。给定两端点上 $h(A)=3$、$h(B)=-3$。由命题 2.1，严格相交，参数为 $3/(3-(-3))=1/2$，交点就是 $(2,1/2)$。它使 $2y-x+1=0$，且参数确在 $(0,1)$ 内。

</div>

<div data-mb-solution="og-strict-chord-answer" data-mb-for="og-strict-chord">

**解答 2.2。** 取 $h(x,y)=2x-y-1$，在 $A,B,C$ 上分别取值 $-1,5,-4$，因此截开 $AB$ 与 $BC$。在 $AB$ 上令 $y=0$，解得 $P=(1/2,0)$。在 $BC$ 上有 $x+y=3$，由 $y=2x-1$ 解得 $Q=(4/3,5/3)$。两点分别处于相应开边，所以闭三角形内的截集为 $[P,Q]$。其中点

$$
M=\frac{P+Q}{2}=(11/12,5/6)
$$

的重心坐标满足 $\lambda_B=x_M/3=11/36$、$\lambda_C=y_M/3=5/18$、$\lambda_A=1-\lambda_B-\lambda_C=5/12$。三者严格为正，故 $M$ 位于严格内部。

</div>

<div data-mb-solution="og-vertex-sections-answer" data-mb-for="og-vertex-sections">

**解答 2.3。** 设 $A=(0,0),B=(1,0),C=(0,1)$，取 $h(x,y)=y-sx$，其三个值为 $0,-s,1$。若 $s<0$，后两个值同为正，故交集只有 $A$。若 $s=0$，$A,B$ 在截线上，交集是 $[A,B]$。若 $s>0$，$B,C$ 的符号相反，故交集是 $[A,P]$，其中 $P\in(B,C)$。联立 $y=sx$ 与 $x+y=1$ 得

$$
P=\left(\frac{1}{1+s},\frac{s}{1+s}\right).
$$

两个坐标均正且和为一，所以交点确在开边中。这三种情形覆盖 $F$ 中的所有 $s$。

</div>

<div data-mb-solution="og-nonarchimedean-pasch-answer" data-mb-for="og-nonarchimedean-pasch">

**解答 2.4。** 记三点为 $A=(0,0),B=(T,0),C=(0,1)$，令 $h(x,y)=x+Ty-(T-1)$。顶点值依次为 $1-T,1,1$，因 $T>1$，截开 $AB$ 和 $AC$。以 $A$ 为参数零点，$B$ 或 $C$ 为参数一的点，命题 2.1 给出两边上的参数同为

$$
t=\frac{1-T}{(1-T)-1}=1-\frac1T.
$$

因此交点分别是 $(T-1,0)$ 和 $(0,1-1/T)$。由于 $T>1$，$t\in(0,1)$，两个交点都在开边上。与参数 $1$ 的差同为 $1/T$。任给正有理数 $q$，有 $T>1/q\in k$，因此 $0<1/T<q$。

</div>

<div data-mb-solution="og-finite-hull-section-answer" data-mb-for="og-finite-hull-section">

**解答 2.5。** $W$ 中的每一点都是 $V$ 的凸组合且满足 $h=0$。再取它们的凸组合，组合权的乘积仍非负，总权仍为一。仿射函数保留总权为一的组合，故 $\operatorname{conv}W\subseteq\operatorname{conv}V\cap\{h=0\}$。

反过来，设 $X=\sum_i\lambda_i v_i$，其中 $\lambda_i\geq0$、$\sum_i\lambda_i=1$，且 $h(X)=0$。记 $I_+,I_-,I_0$ 分别为正、负、零三类指标。对 $i\in I_+$ 置 $a_i=h(v_i)>0$，对 $j\in I_-$ 置 $b_j=-h(v_j)>0$。由 $0=h(X)=\sum_i\lambda_i h(v_i)$，有

$$
M=\sum_{i\in I_+}\lambda_i a_i=\sum_{j\in I_-}\lambda_j b_j.
$$

若 $M=0$，各项非负，且 $a_i,b_j$ 严格正，所以 $\lambda_i$ 只可能在 $I_0$ 上非零，于是 $X\in\operatorname{conv}W$。若 $M>0$，两侧均有指标。对每对 $i\in I_+,j\in I_-$，记

$$
P_{ij}=\frac{b_j}{a_i+b_j}v_i+\frac{a_i}{a_i+b_j}v_j,\qquad
s_{ij}=\frac{(\lambda_i a_i)(\lambda_j b_j)}{M}.
$$

$P_{ij}$ 是该开线段上 $h=0$ 的交点。矩阵 $(s_{ij})$ 的行和为 $\lambda_i a_i$，列和为 $\lambda_j b_j$。给 $P_{ij}$ 赋权 $w_{ij}=s_{ij}(1/a_i+1/b_j)$，则 $w_{ij}P_{ij}$ 对 $v_i$、$v_j$ 的贡献分别为 $s_{ij}/a_i$、$s_{ij}/b_j$。于是对所有交点求和，恰好恢复正、负两类顶点的原有组合。保留 $I_0$ 上的原权，就得到

$$
X=\sum_{i\in I_+,\,j\in I_-} w_{ij}P_{ij}+\sum_{i\in I_0}\lambda_i v_i.
$$

各权非负。行和与列和说明 $\sum_{i,j}w_{ij}=\sum_{i\in I_+}\lambda_i+\sum_{j\in I_-}\lambda_j$，因此加上零类权后总权为一。故 $X\in\operatorname{conv}W$，证得相等。证明也覆盖 $W$ 为空，因为若存在 $X$，上述任一构造都会产生总权为一的点列表示。

</div>
