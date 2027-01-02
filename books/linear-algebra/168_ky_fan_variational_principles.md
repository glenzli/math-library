# 第一百六十八章　Ky Fan 范数、变分原理与弱优序

最大奇异值为矩阵的算子范数。若考察一组正交方向上的变分总量，可以引入前若干个奇异值之和。本章从上一章的迹不等式得到这类部分和的精确变分公式，证明它们定义矩阵范数，并推导矩阵相加与扰动时的弱优序关系。通过这些部分和可研究奇异值向量的弱优序与稳定性。

## 168.1 正交标架上的迹变分公式

设 $A\in\mathbb C^{m\times n}$，$m,n\ge1$，$r=\min(m,n)$。对任意整数 $1\le k\le r$，定义 Ky Fan $k$-范数候选量
$$
\|A\|_{(k)}=\sum_{i=1}^k\sigma_i(A).
$$
其中奇异值按非增次序排列。

**定理 168.1（Ky Fan 奇异值变分原理）。** 有
$$
\|A\|_{(k)}
=\max_{\substack{P\in\mathbb C^{m\times k},\,P^*P=I_k\\
Q\in\mathbb C^{n\times k},\,Q^*Q=I_k}}
\operatorname{Re}\operatorname{tr}(P^*AQ).
\tag{168.1}
$$
同一最大值在将迹的实部换成绝对值时仍成立。

**证明。** 对任意满足约束的 $P,Q$，令 $B=PQ^*$。则
$$
B^*B=QP^*PQ^*=QQ^*
$$
为到 $Q$ 列空间的正交投影，秩为 $k$，故 $B$ 有恰好 $k$ 个奇异值等于1，其余为零。因此由定理167.2，
$$
\operatorname{Re}\operatorname{tr}(P^*AQ)
\le|\operatorname{tr}(P^*AQ)|
=|\operatorname{tr}(B^*A)|
\le\sum_{i=1}^k\sigma_i(A).
$$
这里使用矩形乘积的迹恒等式：若 $X\in\mathbb C^{n\times k}$、$Y\in\mathbb C^{k\times n}$，则 $\operatorname{tr}(XY)=\sum_{i=1}^{n}\sum_{j=1}^{k}X_{ij}Y_{ji}=\operatorname{tr}(YX)$。取 $X=Q$、$Y=P^*A$ 即得 $\operatorname{tr}(B^*A)=\operatorname{tr}(P^*AQ)$。

反过来取 $A$ 的前 $k$ 个左奇异向量作为 $P$ 的列，前 $k$ 个对应右奇异向量作为 $Q$ 的列，则
$$
P^*AQ=\operatorname{diag}(\sigma_1(A),\ldots,\sigma_k(A)),
$$
故其迹实且非负，恰等于所求部分和。故迹的实部与绝对值均达到同一上界。$\square$

当 $A$ 为方阵时，若要求 $P=Q$，则
$$
\operatorname{Re}\operatorname{tr}(P^*AP)
=\operatorname{tr}(P^*HP),
\qquad H=\frac{A+A^*}{2}.
$$
此时最大值是 Hermitian 矩阵 $H$ 的最大 $k$ 个特征值之和（见定理173.1）。习题168.1 的 $k=2$ 说明二者的差异：取同一标架时最大值为 $6+2=8$，独立选择标架时最大值为 $6+4=10$。

两种最大值也可能相等。取 $A=\begin{pmatrix}2&0&0\\0&0&1\\0&0&0\end{pmatrix}$，则 $A^*A=\operatorname{diag}(4,0,1)$，所以 $\sigma_1(A)=2$。虽然 $A$ 非自伴，$k=1$ 时同取 $P=Q=e_1$ 便达到 (168.1) 的最大值 $2$。

## 168.2 Ky Fan 范数与扰动界

**定理 168.2（Ky Fan 范数及扰动界）。** 对任意合法的 $k$，$\|\cdot\|_{(k)}$ 是 $m\times n$ 矩阵空间上的范数，并且
$$
\big|\|A\|_{(k)}-\|B\|_{(k)}\big|
\le \|A-B\|_{(k)}
\le k\|A-B\|_{\mathrm{op}},
\tag{168.2}
$$
其中 $\|\cdot\|_{\mathrm{op}}=\sigma_1(\cdot)$。

**证明。** 非负性显然，若 $\|A\|_{(k)}=0$，则最大的奇异值为零，故矩阵为零。而对任意复数 $c$，矩阵 $cA$ 的奇异值为 $|c|\sigma_i(A)$（由 $(cA)^*(cA)=|c|^2 A^*A$），即有绝对齐次性。

三角不等式由 (168.1) 直接得到。对任意同型 $A,B$ 和固定标架 $P,Q$，
$$
\begin{aligned}
\operatorname{Re}\operatorname{tr}(P^*(A+B)Q)
&=\operatorname{Re}\operatorname{tr}(P^*AQ)
+\operatorname{Re}\operatorname{tr}(P^*BQ)\\
&\le \|A\|_{(k)}+\|B\|_{(k)}.
\end{aligned}
$$
对全部允许的标架取最大值，得 $\|A+B\|_{(k)}\le\|A\|_{(k)}+\|B\|_{(k)}$，从而三角不等式成立。对 $A=(A-B)+B$ 与 $B=(B-A)+A$ 两次使用三角不等式，得 (168.2) 第一个不等式。最后因为每个奇异值均不大于最大奇异值，$\|A-B\|_{(k)}\le k\sigma_1(A-B)$。$\square$

若 $U,V$ 分别为相容维数的酉矩阵，$UAV$ 与 $A$ 奇异值相同，故此范数酉不变。这与矩阵表示所选正交坐标无关。

## 168.3 奇异值向量的弱优序

沿用第25章的优序记号。对两个已按非增序排列的长度 $r$ 的非负向量 $x,y$，若
$$
\sum_{i=1}^k x_i\le\sum_{i=1}^k y_i
\qquad(1\le k\le r)
$$
则称 $x$ 被 $y$ 弱优序（weak majorization），记 $x\preceq_w y$。与通常优序不同，这里不要求总和相等。

**推论 168.3（矩阵和的奇异值弱优序）。** 若 $A,B$ 同型，奇异值向量分别记为 $\sigma(A),\sigma(B),\sigma(A+B)$，则
$$
\sigma(A+B)\preceq_w\sigma(A)+\sigma(B).
\tag{168.3}
$$

**证明。** 两个非增数列相加仍非增；定理168.2的三角不等式对每个 $k$ 给出
$$
\sum_{i=1}^k\sigma_i(A+B)
\le\sum_{i=1}^k\sigma_i(A)+\sum_{i=1}^k\sigma_i(B).
$$
这恰是弱优序的定义。$\square$

弱优序并非逐项不等式。例如取 $A=\operatorname{diag}(1,0)$、$B=\operatorname{diag}(0,1)$，两者奇异值向量均为 $(1,0)$；其和矩阵为 $I_2$，奇异值向量 $(1,1)$，第二项 $1>0+0$。但前1项和为 $1\le2$，前2项和为 $2\le2$，所以弱优序仍成立。仅凭部分和结论不能推出每个固定编号奇异值的直接相加上界。

## 168.4 双侧压缩的奇异值部分和

**命题 168.4（左右压缩下的奇异值部分和）。** 若 $L$、$R$ 是与 $A$ 左右相容的矩阵，$\|L\|_{\mathrm{op}}\le1$、$\|R\|_{\mathrm{op}}\le1$，则在合法的前 $k$ 项范围内
$$
\|LAR\|_{(k)}\le \|A\|_{(k)}.
\tag{168.4}
$$
若内外维数不同，可将奇异值序列在末尾补零，使两边的序列具有相同长度。

**证明。** 对任意相容矩阵 $T$，奇异值的极小极大原理（第20章）可写成
$$
\sigma_i(T)=
\min_{\substack{S\subseteq\text{定义域}\\
\dim S=\dim(\text{定义域})-i+1}}
\ \max_{\substack{x\in S\\\|x\|=1}}\|Tx\|.
$$
对于 $LA$ 与 $A$，定义域相同；因为 $\|L A x\|\le\|A x\|$，各子空间上的最大值均不增，所以 $\sigma_i(LA)\le\sigma_i(A)$ 对所有定义域维数以内的编号成立，其中超过通常奇异值列表长度的项由定义域上的 Gram 矩阵的零特征值补足。由于 $LA$ 与 $A$ 具有相同的定义域维数，对其余更大的编号再同时补零，逐项不等式仍成立。

另一方面 $AR$ 的伴随为 $R^*A^*$，而 $R^*$ 的算子范数等于 $R$，同样不超过1。因此上面的左乘论证给 $\sigma_i(AR)=\sigma_i(R^*A^*)\le\sigma_i(A^*)=\sigma_i(A)$；此处所有序列在末尾补零到共同长度，矩阵与其伴随的非零奇异值及其重数相同，故这些等号对补零序列也成立。逐次应用得 $\sigma_i(LAR)\le\sigma_i(A)$，取前 $k$ 项求和便得 (168.4)。$\square$

当 $L$、$R$ 是正交投影，或从正交标架得到的坐标压缩时，这一结论说明舍去若干正交方向不可能增加任何前 $k$ 个奇异值的总和。该结论依赖算子范数不大于1的假设；若允许放大方向，结论需要相应乘上两侧算子范数。

## 习题

<div data-mb-exercise="ch168-ex01">

**168.1** 对对角矩阵 $A=\operatorname{diag}(6,-4,2)$，求三个合法的 Ky Fan 部分和，并构造达到前两项变分最大值的标架对 $P,Q$。

</div>

<div data-mb-exercise="ch168-ex02">

**168.2** 设 $A=\operatorname{diag}(3,0,0)$，$B=\operatorname{diag}(0,2,0)$，计算两矩阵及其和的前1、2、3项奇异值和，核对 (168.3) 并指出哪些前缀取等。

</div>

<div data-mb-exercise="ch168-ex03">

**168.3** 若两个同型矩阵满足 $\|A-B\|_{\mathrm{op}}\le 1/20$，求前四项奇异值和之差的统一绝对上界（假设四项均存在），并构造达到该上界的例子。

</div>

<div data-mb-exercise="ch168-ex04">

**168.4** 设 $A=\operatorname{diag}(5,3,1)$，$L=\operatorname{diag}(1,0,1)$、$R=\operatorname{diag}(1/2,1,1)$，计算 $LAR$ 的奇异值及全部 Ky Fan 部分和，核对 (168.4)。

</div>

<div data-mb-exercise="ch168-ex05">

**168.5** 证明对于任意秩不超过 $k$ 的矩阵 $A$，其所有合法的编号 $\ell\ge k$ 满足 $\|A\|_{(\ell)}=\|A\|_{(k)}$，并说明当秩恰大于 $k$ 时这一等式是否必然延伸到 $\ell=k+1$。

</div>
