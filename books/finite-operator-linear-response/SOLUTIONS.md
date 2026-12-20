# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** $K(0)=\operatorname{diag}(2,1)$，故 $Z(0)=3$，$\rho(0)=\operatorname{diag}(2/3,1/3)$。由命题 1.3，两个对角元分别乘 $2$ 和 $1$，非对角元乘 $(2-1)/\log 2$。因此
$$
K'(0)=\begin{pmatrix}
6&\mathrm{i}/\log 2\\
-\mathrm{i}/\log 2&0
\end{pmatrix},\qquad Z'(0)=6.
$$
命题 1.6 中的修正项是 $(Z'(0)/Z(0))\rho(0)=2\rho(0)$，所以
$$
\rho'(0)=
\begin{pmatrix}
2/3&\mathrm{i}/(3\log 2)\\
-\mathrm{i}/(3\log 2)&-2/3
\end{pmatrix}.
$$
两个对角元相加为零。计算 $\operatorname{Tr}(C\rho'(0))$ 时，$\rho'(0)$ 的对角部分与 $C$ 相乘只产生非对角元，对迹没有贡献；非对角部分等于 $C/(3\log 2)$。由 $C^2=I_2$，得 $\chi_C=2/(3\log 2)$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 由命题 1.2，$L_A(B)$ 自伴。若 $L_A(B)=e^AB$，对右端取共轭转置便得到 $e^AB=Be^A$。在 $A$ 的标准正交特征基中，这意味着对每个 $i,j$，
$$
(e^{a_i}-e^{a_j})b_{ij}=0.
$$
实指数函数严格递增，所以 $a_i\ne a_j$ 时必有 $b_{ij}=0$。因此所有 $(a_i-a_j)b_{ij}$ 都为零，即 $AB=BA$。

反过来，若 $AB=BA$，非零的 $b_{ij}$ 只能出现在 $a_i=a_j$ 的位置。命题 1.3 在这些位置给出 $[L_A(B)]_{ij}=e^{a_i}b_{ij}=[e^AB]_{ij}$，其余位置两边都是零。故 $L_A(B)=e^AB$。

重特征值只要求 $B$ 不把对应的特征空间送到别的特征空间，并不要求 $B$ 在该空间任意选定的基中对角。例如 $A=0$ 为二阶零矩阵时，$B=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 与 $A$ 交换，却不在标准基中对角。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 因为 $AC=CA$，$C$ 与 $A$ 的每个幂都交换，也与定义 1.1 给出的 $e^{uA}$ 交换，其中 $u$ 为任意实数。由命题 1.2 和迹的循环性，积分中有
$$
\operatorname{Tr}(C e^{(1-s)A}B e^{sA})
=\operatorname{Tr}(e^{sA}C e^{(1-s)A}B)
=\operatorname{Tr}(e^A CB).
$$
第二个等号使用了 $C e^{(1-s)A}=e^{(1-s)A}C$，没有移动 $B$。除以 $Z(0)$，再用命题 1.6，得到所求公式。

若 $Av=av$，则 $A(Cv)=C(Av)=aCv$，故 $C$ 保持 $A$ 的每个特征空间。$C$ 限制在每个这样的空间上仍自伴，可以在其中各取一组标准正交特征基；合起来就是所需的共同特征基。在这组基下，$\rho(0)=\operatorname{diag}(p_1,\ldots,p_n)$，于是
$$
\chi_C=\sum_{i=1}^n p_i c_i b_i
-\left(\sum_{i=1}^n p_i c_i\right)\left(\sum_{i=1}^n p_i b_i\right).
$$
左乘对角矩阵 $\rho(0)C$ 只给 $B$ 的各行乘上系数，随后取迹只读出对角元。这就是非对角元没有进入答案的原因。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 记 $\mu=\langle B\rangle_0$，它是实数。若 $\rho'(0)=0$，由命题 1.6 乘回 $Z(0)>0$，得到 $L_A(B)=\mu e^A$。取 $A$ 的标准正交特征基，按命题 1.3 逐项比较。右端非对角元为零，而每个 $m(a_i,a_j)>0$，所以 $b_{ij}=0$ 对所有 $i\ne j$ 成立，即使相应特征值重合也一样。对角元满足 $e^{a_i}b_{ii}=\mu e^{a_i}$，故所有 $b_{ii}$ 都等于 $\mu$。于是 $B=\mu I_n$。

反之，若 $B=bI_n$，例题 1.7 已证明 $\rho(t)$ 对所有 $t$ 都不变，所以 $\rho'(0)=0$。当 $n=1$ 时，每个自伴矩阵本来就是实标量矩阵，而且归一化态恒为 $[1]$，故两边的条件总是同时成立。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 在 $A$ 的标准正交特征基中写 $A=\operatorname{diag}(a_1,\ldots,a_n)$、$B=(b_{ij})$。令 $Z_0=\sum_i e^{a_i}$，$p_i=e^{a_i}/Z_0$，$\mu=\sum_i p_i b_{ii}=\langle B\rangle_0$。由自伴性，$b_{ji}=\overline{b_{ij}}$，且每个 $b_{ii}$ 都是实数。将命题 1.3 代入命题 1.6，迹中的乘积逐项给出
$$
\chi_B
=\frac{1}{Z_0}\sum_{i,j}m(a_j,a_i)|b_{ij}|^2-\mu^2
=\sum_i p_i(b_{ii}-\mu)^2
  +\frac{1}{Z_0}\sum_{i\ne j}m(a_j,a_i)|b_{ij}|^2 .
$$
第二个等号使用 $m(a_i,a_i)=e^{a_i}$、$\sum_i p_i=1$ 和 $\sum_i p_i b_{ii}=\mu$。所有权重都严格为正，故两部分均非负。若总和为零，第一部分要求每个 $b_{ii}=\mu$，第二部分要求每个非对角元为零，所以 $B=\mu I_n$。反过来，实标量矩阵使这两部分都为零，故等号成立。

</div>
