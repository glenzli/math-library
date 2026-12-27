# 第一百六十八章　Ky Fan 变分原理与奇异值部分和

最大奇异值衡量矩阵能够造成的最大单方向伸缩，但当我们同时观察多个正交方向时，需要考虑最大的若干个奇异值之和。本章从上一章的迹不等式得到这类部分和的精确变分公式，证明它们定义矩阵范数，并推导矩阵相加与扰动时的弱优序关系。该结果提供了一种不必逐个比较所有奇异值的方法：可以先控制排序后最大的若干项之和，再得到整体谱分布的稳定性信息。

## 168.1 正交标架的迹最大值

设 $A\in\mathbb C^{m\times n}$，$m,n\ge1$，$r=\min(m,n)$。对任意整数 $1\le k\le r$，定义 Ky Fan $k$-范数候选量
$$
\|A\|_{(k)}=\sum_{i=1}^k\sigma_i(A).
$$
其中奇异值按非增序列出。

**定理168.1（Ky Fan 奇异值变分原理）。** 有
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
这里使用迹的循环换位性质，虽然 $B^*A$ 为 $n\times n$ 矩阵而 $P^*AQ$ 为 $k\times k$ 矩阵，迹仍相等（可逐指标求和验证）。

反过来取 $A$ 的前 $k$ 个左奇异向量作为 $P$ 的列，前 $k$ 个对应右奇异向量作为 $Q$ 的列，则
$$
P^*AQ=\operatorname{diag}(\sigma_1(A),\ldots,\sigma_k(A)),
$$
故其迹实且非负，恰等于所求部分和。这样实部和绝对值两种最大值都达到相同上界。$\square$

当 $A$ 为方阵时，若要求 $P=Q$，则
$$
\operatorname{Re}\operatorname{tr}(P^*AP)
=\operatorname{tr}(P^*HP),
\qquad H=\frac{A+A^*}{2}.
$$
此时最大值是 Hermitian 矩阵 $H$ 的最大 $k$ 个特征值之和（见定理173.1）。习题168.1 的 $k=2$ 给出差别：取同一标架时最大值为 $6+2=8$，独立选择标架时最大值为 $6+4=10$。

两种最大值也可能相等。取 $A=\begin{pmatrix}2&0&0\\0&0&1\\0&0&0\end{pmatrix}$，则 $A^*A=\operatorname{diag}(4,0,1)$，所以 $\sigma_1(A)=2$。虽然 $A$ 非自伴，$k=1$ 时同取 $P=Q=e_1$ 便达到 (168.1) 的最大值 $2$。

## 168.2 范数与扰动界

**定理168.2。** 对任意合法的 $k$，$\|\cdot\|_{(k)}$ 是 $m\times n$ 矩阵空间上的范数，并且
$$
\big|\|A\|_{(k)}-\|B\|_{(k)}\big|
\le \|A-B\|_{(k)}
\le k\|A-B\|_{\mathrm{op}},
\tag{168.2}
$$
其中 $\|\cdot\|_{\mathrm{op}}=\sigma_1(\cdot)$。

**证明。** 非负性显然，若 $\|A\|_{(k)}=0$，则最大的奇异值为零，故矩阵为零。而对任意复数 $c$，矩阵 $cA$ 的奇异值为 $|c|\sigma_i(A)$（由 $(cA)^*(cA)=|c|^2 A^*A$），给齐次性。

三角不等式由 (168.1) 直接得到。对任意同型 $A,B$ 和固定标架 $P,Q$，
$$
\begin{aligned}
\operatorname{Re}\operatorname{tr}(P^*(A+B)Q)
&=\operatorname{Re}\operatorname{tr}(P^*AQ)
+\operatorname{Re}\operatorname{tr}(P^*BQ)\\
&\le \|A\|_{(k)}+\|B\|_{(k)}.
\end{aligned}
$$
对标架取最大值，得 $\|A+B\|_{(k)}\le\|A\|_{(k)}+\|B\|_{(k)}$，所以范数成立。对 $A=(A-B)+B$ 与 $B=(B-A)+A$ 两次使用三角不等式，得 (168.2) 第一个不等式。最后因为每个奇异值均不大于最大奇异值，$\|A-B\|_{(k)}\le k\sigma_1(A-B)$。$\square$

若 $U,V$ 分别为相容维数的酉矩阵，$UAV$ 与 $A$ 奇异值相同，故此范数酉不变。这与矩阵表示所选正交坐标无关。

## 168.3 奇异值向量的弱优序

回顾第25章的优序思想。对两个已按非增序排列的长度 $r$ 的非负向量 $x,y$，若
$$
\sum_{i=1}^k x_i\le\sum_{i=1}^k y_i
\qquad(1\le k\le r)
$$
则称 $x$ 被 $y$ 弱优序（weak majorization），记 $x\preceq_w y$。与通常优序不同，这里不要求总和相等。

**推论168.3。** 若 $A,B$ 同型，奇异值向量分别记为 $\sigma(A),\sigma(B),\sigma(A+B)$，则
$$
\sigma(A+B)\preceq_w\sigma(A)+\sigma(B).
\tag{168.3}
$$

**证明。** 两个非增数列相加仍非增；定理168.2的三角不等式对每一个 $k$ 给
$$
\sum_{i=1}^k\sigma_i(A+B)
\le\sum_{i=1}^k\sigma_i(A)+\sum_{i=1}^k\sigma_i(B).
$$
这恰是弱优序的定义。$\square$

它不同于逐项不等式。例如取 $A=\operatorname{diag}(1,0)$、$B=\operatorname{diag}(0,1)$，两者奇异值向量均为 $(1,0)$；其和矩阵为 $I_2$，奇异值向量 $(1,1)$，第二项 $1>0+0$。但前1项和为 $1\le2$，前2项和为 $2\le2$，所以弱优序仍成立。仅凭部分和结论不能推出每个固定编号奇异值的直接相加上界。

## 168.4 单侧压缩的奇异值部分和

**命题168.4。** 若 $L$、$R$ 是与 $A$ 左右相容的矩阵，$\|L\|_{\mathrm{op}}\le1$、$\|R\|_{\mathrm{op}}\le1$，则在合法的前 $k$ 项范围内
$$
\|LAR\|_{(k)}\le \|A\|_{(k)}.
\tag{168.4}
$$
若内外维数不同，可将奇异值序列在末尾补零，让两边共同按长度最大者比较。

**证明。** 对任意相容矩阵 $T$，奇异值的极小极大原理（第20章）可写成
$$
\sigma_i(T)=
\min_{\substack{S\subseteq\text{定义域}\\
\dim S=\dim(\text{定义域})-i+1}}
\ \max_{\substack{x\in S\\\|x\|=1}}\|Tx\|.
$$
对于 $LA$ 与 $A$，定义域相同；因为 $\|L A x\|\le\|A x\|$，以上每个子空间的最大值都不增，所以 $\sigma_i(LA)\le\sigma_i(A)$ 对所有从定义域计算的编号成立，其中超过奇异值列表长度的项理解为零（可从 $A^*A$ 的非负谱定义）。

另一方面 $AR$ 的伴随为 $R^*A^*$，而 $R^*$ 的算子范数等于 $R$，同样不超过1。因此上面的左乘论证给 $\sigma_i(AR)=\sigma_i(R^*A^*)\le\sigma_i(A^*)=\sigma_i(A)$（按必要长度补零）。逐次应用得 $\sigma_i(LAR)\le\sigma_i(A)$，取前 $k$ 项求和便得 (168.4)。$\square$

当 $L$、$R$ 是正交投影，或从正交标架得到的坐标压缩时，这一结论说明丢掉某些观察方向不可能增加任何前 $k$ 个奇异值的总和。这里使用了算子范数不大于1的假设；若允许放大方向，结论需要相应乘上两侧算子范数。

## 习题

<div data-mb-exercise="ch168-ex01">

**168.1** 对对角矩阵 $A=\operatorname{diag}(6,-4,2)$，求三个合法的 Ky Fan 部分和，并给前两项变分最大值的一个显式标架对 $P,Q$。

</div>

<div data-mb-exercise="ch168-ex02">

**168.2** 设 $A=\operatorname{diag}(3,0,0)$，$B=\operatorname{diag}(0,2,0)$，计算两矩阵及其和的前1、2、3项奇异值和，核对 (168.3) 并指出哪些前缀取等。

</div>

<div data-mb-exercise="ch168-ex03">

**168.3** 若两个同型矩阵满足 $\|A-B\|_{\mathrm{op}}\le 1/20$，给前四个奇异值的和之差一个统一绝对上界（假设四项均存在），并给说明这个上界可达到的例子。

</div>

<div data-mb-exercise="ch168-ex04">

**168.4** 设 $A=\operatorname{diag}(5,3,1)$，$L=\operatorname{diag}(1,0,1)$、$R=\operatorname{diag}(1/2,1,1)$，计算 $LAR$ 的奇异值及全部 Ky Fan 部分和，核对 (168.4)。

</div>

<div data-mb-exercise="ch168-ex05">

**168.5** 证明对于任意秩不超过 $k$ 的矩阵 $A$，其所有合法的编号 $\ell\ge k$ 满足 $\|A\|_{(\ell)}=\|A\|_{(k)}$，并说明当秩恰大于 $k$ 时这一等式是否必然延伸到 $\ell=k+1$。

</div>
