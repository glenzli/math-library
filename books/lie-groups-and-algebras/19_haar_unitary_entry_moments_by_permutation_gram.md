# 第十九章　酉矩阵元的 Haar 平均：从置换 Gram 矩阵读出矩

均匀取一个酉矩阵，每一行和每一列都被正交条件绑在一起，矩阵元不能当成独立变量。我们要计算的并非特征值的迹矩，而是指定行、列的若干矩阵元及其共轭的乘积平均。关键做法是把这些矩放进张量幂的共轭平均里：平均是到上一章交换代数的正交投影。投影不需要猜随机矩阵的分布密度，只需知道置换算子两两的内积；即使这些算子线性相关，用同一公式也可精确算出答案。

## 19.1 Haar 平均为什么是投影

记 \(U\) 服从 \(\mathrm U(n)\) 的归一化 Haar 测度，\(W=(\mathbb C^n)^{\otimes r}\)，\(r\ge1\)。在 \(\operatorname{End}(W)\) 上用 Hilbert–Schmidt 内积 \(\langle A,B\rangle=\operatorname{Tr}(A^*B)\)，第二个变量线性。定义
\[
 \mathcal E(A)=\mathbb E\bigl[U^{\otimes r}A(U^{\otimes r})^*\bigr].
\]
因 Haar 测度左不变，\(\mathcal E(A)\) 与每个 \(U^{\otimes r}\) 交换；反过来，若 \(B\) 有此交换性质，则任一共轭都固定 \(B\)，而酉共轭保持内积，所以 \(\langle B,\mathcal E(A)\rangle=\langle B,A\rangle\)。这说明 \(\mathcal E\) 是到交换代数的正交投影。上一章给出，该代数是所有 \(P_\sigma\) 的线性张成。

对矩阵元而言，还有一个先于投影公式的消零条件。若一个单项式含 \(p\) 个矩阵元和 \(q\) 个共轭矩阵元，将 \(U\) 乘任意模一标量会使它乘 \(z^{p-q}\)，但不改变 Haar 平均。故 \(p\ne q\) 时平均为零。下文只处理 \(p=q=r\)，且允许每一处的行列和出现次数各不相同。

## 19.2 Gram 矩阵只看循环数

设 \(\mathbf i=(i_1,\ldots,i_r)\)，写 \(e_{\mathbf i}=e_{i_1}\otimes\cdots\otimes e_{i_r}\)，并令
\[
 \delta_\sigma(\mathbf i,\mathbf j)
   = e_{\mathbf i}^* P_\sigma e_{\mathbf j}
   = \prod_{h=1}^r {\bf1}_{i_h=j_{\sigma^{-1}(h)}}.
\]
置换算子的 Gram 矩阵为
\[
 G_{\sigma\tau}=\operatorname{Tr}(P_\sigma^*P_\tau)
              =n^{c(\sigma^{-1}\tau)},
\]
其中 \(c\) 数含不动点在内的全部循环。因为迹数的是置换固定的基张量，一个循环内的索引必须一致，不同循环可以独立选 \(n\) 种值。

这是实对称半正定矩阵。记 \(G^\dagger\) 为它的伪逆：在正特征值的方向取倒数，在零特征值方向取零。当 \(n\ge r\) 时置换算子线性无关，故 \(G^\dagger=G^{-1}\)；当 \(n<r\) 时不能用普通逆。

**定理（等次数矩阵元的 Haar 积分）。** 对四个长度为 \(r\) 的多重索引 \(\mathbf i,\mathbf j,\mathbf a,\mathbf b\)，有
\[
 \mathbb E\prod_{h=1}^r U_{i_h a_h}\overline{U_{j_h b_h}}
   = \sum_{\sigma,\tau\in S_r}
         \delta_\sigma(\mathbf i,\mathbf j)
           (G^\dagger)_{\sigma\tau}\,
         \delta_\tau(\mathbf a,\mathbf b).
\]

**证明。** 令 \(D:\mathbb C^{S_r}\to\operatorname{End}(W)\) 把系数列送到置换算子线性组合，则 \(D^*D=G\)。因为 \(\|Dc\|^2=\langle c,Gc\rangle\)，有 \(\ker G=\ker D\)。算子 \(DG^\dagger D^*\) 自伴、值域包含在 \(\operatorname{im}D\) 中，并在该空间上恒等：若输入为 \(Dc\)，先得到 \(DG^\dagger Gc\)，而 \(G^\dagger G\) 只从 \(c\) 中去掉其在 \(\ker D\) 的分量。故 \(DG^\dagger D^*\) 正是 \(\mathcal E\)。

取 \(A=e_{\mathbf a}e_{\mathbf b}^*\)。左式就是 \(\mathcal E(A)\) 的 \((\mathbf i,\mathbf j)\) 元。另一方面，\((D^*A)_\tau=\operatorname{Tr}(P_\tau^*e_{\mathbf a}e_{\mathbf b}^*)=\delta_\tau(\mathbf a,\mathbf b)\)（数值为实），输出处的 \(D\) 贡献 \(\delta_\sigma(\mathbf i,\mathbf j)\)。代入便得到公式。

这个证明解释了伪逆的作用：置换系数可能不唯一，但沿 \(\ker D\) 改动系数，不会改动任何矩。Collins 与 Śniady 的[经典群 Haar 积分论文](https://arxiv.org/abs/math-ph/0402073)给出了这一积分方法及推广。

## 19.3 一阶和二阶的小矩阵

\(r=1\) 时 \(G=(n)\)，于是
\[
 \mathbb E[U_{ia}\overline{U_{jb}}]=\frac{{\bf1}_{i=j}{\bf1}_{a=b}}{n}.
\]
这只给出两两正交，并不意味着独立。比如 \(r=2,n\ge2\)，在恒等置换 \(1\) 和对换 \(s=(12)\) 的顺序下，
\[
 G=\begin{pmatrix} n^2&n\\ n&n^2\end{pmatrix},\qquad
 G^{-1}=\frac1{n^2-1}
         \begin{pmatrix}1&-1/n\\-1/n&1\end{pmatrix}.
\]
取所有指标皆为 \(1\)，两头的 \(\delta\) 列都等于 \((1,1)^\mathsf T\)，故
\[
 \mathbb E|U_{11}|^4=\frac{2}{n(n+1)}.
\]
取 \(\mathbf i=\mathbf j=(1,2)\)，\(\mathbf a=(1,2)\)，\(\mathbf b=(2,1)\)，则行端只接受恒等，列端只接受对换，于是
\[
 \mathbb E[U_{11}U_{22}\overline{U_{12}}\overline{U_{21}}]
     =-\frac{1}{n(n^2-1)}.
\]
这里负号来自正交约束，不可忽略。若 \(n=1\)，二阶 Gram 矩阵已奇异，但上节公式仍给 \(\mathbb E|U_{11}|^4=1\)：启用伪逆，不要在含 \(n^2-1\) 的逆公式中代入 \(n=1\)。

## 习题

<div data-mb-exercise="ch19-ex01">

对 \(n\ge2\)，分别求 \(\mathbb E|U_{11}|^2|U_{12}|^2\) 和 \(\mathbb E|U_{11}|^2|U_{22}|^2\)，明确哪些行、列置换进入公式。

</div>

<div data-mb-exercise="ch19-ex02">

不用 Gram 逆再算一次 \(\mathbb E[U_{11}U_{22}\overline{U_{12}}\overline{U_{21}}]\)。只用前一题的同一列矩、列置换不变性和第一、二行正交。

</div>

<div data-mb-exercise="ch19-ex03">

在 \(n=1\) 时对任意 \(r\) 写出 \(G^\dagger\)，并用完整积分公式复核 \(\mathbb E|U_{11}|^{2r}=1\)。

</div>

<div data-mb-exercise="ch19-ex04">

\(n=2,r=3\) 时，用 \(S_3\) 中偶、奇置换的符号列和全一列分解 \(G\)，分别求三个正交块上的特征值和 \(G^\dagger\)。据此计算 \(\mathbb E|U_{11}|^6\)。

</div>

<div data-mb-exercise="ch19-ex05">

对任意 \(n,r\ge1\)，直接从 Gram 矩阵所有行和相同，导出 \(\mathbb E|U_{11}|^{2r}\)。用把新字母插入已有循环的方法求行和。

</div>

[查看本章题解](SOLUTIONS.md#第十九章)
