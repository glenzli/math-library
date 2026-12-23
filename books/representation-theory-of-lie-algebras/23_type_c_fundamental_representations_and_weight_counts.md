# 第二十三章　原始外幂怎么成为 C 型基本表示

上一章能从外幂里逐次去掉由低次楔来的部分。剩下的原始空间不小：四阶辛李代数的二次原始空间已经有五维。光靠维数不能说它没有更小的子模；要盯住每个子模都必须包含的最高方向。用标准基的「单取、成对取、都不取」三种状态，可以计算所有正根同时消去的向量，最后只留下原始空间的一条最高线。

## 23.1　先把权写到坐标上

沿用[第二十二章](22_symplectic_contraction_and_lefschetz_strings.md)的辛空间和 $\Omega,\mathsf C,L,P^k$。取 $\mathfrak g=\mathfrak{sp}_{2r}(\mathbb C)$。将 $X^{\mathsf T}J+JX=0$ 按块展开，得到
$$
 X=\begin{pmatrix}A&B\\D&-A^{\mathsf T}\end{pmatrix},
 \qquad B^{\mathsf T}=B,\quad D^{\mathsf T}=D .
\tag{23.1}
$$
对角子代数由 $H(t)=\operatorname{diag}(t_1,\ldots,t_r,-t_1,\ldots,-t_r)$ 组成；写 $\epsilon_i(H(t))=t_i$。外积中，若一对只取 $e_i$，贡献 $+\epsilon_i$；只取 $f_i$，贡献 $-\epsilon_i$；两者都取或都不取，贡献零。

以下正根矩阵只列其非零作用，其余基向量映为零：
$$
\begin{array}{c|c|l}
\text{矩阵}&\text{根}&\text{对基的作用}\\ \hline
 E_{ij}\ (i<j)&\epsilon_i-\epsilon_j & e_j\mapsto e_i,\quad f_i\mapsto-f_j\\
 S_{ij}\ (i<j)&\epsilon_i+\epsilon_j & f_j\mapsto e_i,\quad f_i\mapsto e_j\\
 S_{ii}&2\epsilon_i & f_i\mapsto e_i
\end{array}
$$
它们满足式（23.1）。与 $H(t)$ 做交换子得到表中的权差；取它们的共轭转置得到负根矩阵，连同对角矩阵张成式（23.1）的全部。简单根为 $\epsilon_i-\epsilon_{i+1}$（$i<r$）与 $2\epsilon_r$；例如 $2\epsilon_j$ 是后若干相邻简单根的两倍之和再加 $2\epsilon_r$，$\epsilon_i+\epsilon_j=(\epsilon_i-\epsilon_j)+2\epsilon_j$。相应的简单余根是 $H(t)$ 取 $t_i=1,t_{i+1}=-1$（$i<r$），及只取 $t_r=1$；用表中简单根矩阵和反向矩阵作交换子即可读出。因此基本权为
$$
 \varpi_k=\epsilon_1+\cdots+\epsilon_k\qquad(1\le k\le r).
\tag{23.2}
$$
的确，$\varpi_k$ 在第 $i$ 个简单余根的取值是 $\delta_{ki}$。

## 23.2　把一份最高向量逐格查清

**引理 23.1（外幂中的最高线）。** 在 $\bigwedge^kV$ 中，设一个非零权向量同时被所有正根矩阵消去。其权必为 $\epsilon_1+\cdots+\epsilon_b$，其中 $k=b+2a$、$a\ge0$。对给定这样的权，最高向量空间至多一维，若该权在外幂中出现，最高线是
$$
 \mathbb C\,L^a(e_1\wedge\cdots\wedge e_b),
\tag{23.3}
$$
其中 $b=0$ 时括号为 $1$。

**证明。** 每个权坐标只能是 $-1,0,1$。如果第 $i$ 个坐标为 $-1$，这个权空间所有基单项式都在第 $i$ 对只含 $f_i$。$S_{ii}$ 把它换成 $e_i$，此映射把这些基项送到互不相同的非零基项（至多差符号），所以不可能消去任何非零向量。于是不存在负坐标。

如果有 $i<j$ 且权坐标分别为 $0,1$，则每个基项在第 $j$ 对只含 $e_j$。对于第 $i$ 对为空的项，$E_{ij}$ 将 $e_j$ 换去 $e_i$；对于第 $i$ 对成对的项，只能把 $f_i$ 换为 $-f_j$（$e_j$ 换成 $e_i$ 的项因重复为零）。前一种像的第 $j$ 对为空，后一种像的第 $j$ 对成对，且同一类里每个原项也能由像唯一恢复。故 $E_{ij}$ 在这个权空间上单射。这排除所有「零在一之前」的权，剩下前 $b$ 个坐标为一的权。

设 $u_b=e_1\wedge\cdots\wedge e_b$，$I=\{b+1,\ldots,r\}$。余下的指数中恰好取 $a$ 对；可将向量写为
$$
 u_b\wedge\sum_{\substack{S\subseteq I\\ |S|=a}} c_S\,\Omega_S,
 \qquad \Omega_S=\bigwedge_{i\in S}\Omega_i .
$$
各 $\Omega_i$ 的次数是偶数，顺序不改符号。对 $i<j$ 都在 $I$，$S_{ij}$ 把 $\Omega_i$ 变为 $e_i\wedge e_j$，把 $\Omega_j$ 变为其负。某项若同时有两对，改变后重复而为零；若都没有也为零。故固定 $R\subseteq I\setminus\{i,j\}$、$|R|=a-1$，在 $u_b\wedge e_i\wedge e_j\wedge\Omega_R$ 上得到系数 $c_{R\cup\{i\}}-c_{R\cup\{j\}}$；这些外积对不同 $R$ 独立。于是所有相差一次换位的 $a$ 元子集系数相等。任意两个这样子集可逐步换去属于各自差集的元素，故全部系数相等。$a=0$ 或 $a=|I|$ 只有一个子集，也满足结论。式（23.3）正是这和式的 $a!$ 倍：能与 $u_b$ 楔非零的配对来自 $I$，且偶次数楔乘可交换。最后，$u_b$ 被所有正根矩阵消去（替换 $e_j$ 时较早的 $e_i$ 已经出现），而 $L$ 等变，故式（23.3）确实给出最高线。

## 23.3　原始条件筛出唯一的基本权

**定理 23.2（C 型基本表示与权计数）。** 对 $1\le k\le r$，$P^k$ 是不可约 $\mathfrak{sp}_{2r}(\mathbb C)$ 模，最高权为 $\varpi_k$。令 $x_i$ 记录权 $\epsilon_i$；则 $P^k$ 的形式特征标为
$$
 \operatorname{ch}(P^k)
 =[q^k]\,(1-q^2)\prod_{i=1}^r(1+x_i q)(1+x_i^{-1}q).
\tag{23.4}
$$

**证明。** 按引理 23.1，可能的最高向量均为 $L^a u_b$ 的倍数，且 $b+2a=k$。所有 $u_b$ 自身都原始，因为没有一对完整的 $e_i,f_i$。若 $a>0$，由于 $k\le r$，式（22.5）的系数 $a(r-b-a+1)>0$，且 $L^{a-1}u_b\ne0$，故 $L^a u_b$ 不是原始向量。剩下唯一的最高线 $\mathbb C u_k$，权由式（23.2）正是 $\varpi_k$。

还要排除「唯一最高线却有非平凡子模」。式（23.1）说明若 $X\in\mathfrak g$ 则 $X^\ast\in\mathfrak g$；外幂的导出作用也保持伴随关系，可把作用写为张量积上每个因子各作用一次，再限制到反对称子空间。$P^k$ 对这些作用都稳定。故若 $W$ 是 $P^k$ 的子模，$W$ 在 $P^k$ 内的 Hermitian 正交补也是子模。每个非零子模都含有被所有正根消去的一个权向量：先用某个把有限个不同权分开的对角元素分解权空间（投影是该元素的多项式），再取按坐标字典序最大的权。表中的所有正根都使字典序严格上升，故这一个权中的向量被所有正根消去。若有非零真子模，子模与正交补就分别含有同一条最高线，矛盾。所以 $P^k$ 不可约。

计算特征标时，楔积单项式由是否选取每个 $e_i,f_i$ 决定，故 $\bigwedge^kV$ 的形式特征标是乘积的 $q^k$ 系数。对 $k\le r$，上一章的等变分解 $\bigwedge^kV=P^k\oplus L\bigwedge^{k-2}V$ 中，$L$ 在低次外幂上单射且保权。减去低两次的特征标，就是乘上 $1-q^2$ 后取等次系数。此式只在上述范围用来求原始特征标，不把高次的系数误读成表示维数。

例如 $r=2,k=2$，二次外幂的权零部分来自 $\Omega_1,\Omega_2$；$\mathsf C$ 在这一平面上把各基向量都送到 $1$，故原始部分留下 $\Omega_1-\Omega_2$。其余四权为 $\pm\epsilon_1\pm\epsilon_2$，每一权只有一个不成对的基项。因此五维模的最高权是 $\epsilon_1+\epsilon_2$，而不是权零；权零仍以重数一出现在模内。

可对照 Fulton 与 Harris 的[《表示论》第十七讲，辛李代数及其表示](https://link.springer.com/book/10.1007/978-1-4612-0979-9?page=2)。本章用外幂坐标直接核出不可约性，不假定已经证明所有 C 型最高权表示的分类。

## 习题

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 取 $r=2$，直接算 $E_{12}(f_1\wedge e_2)$ 与 $S_{12}(\Omega_1-\Omega_2)$，说明后一权零向量虽原始却并非最高。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 写出 $r=2$ 时 $P^2$ 的五个权基向量及其特征标。检查 $\mathsf C$ 对每个基向量都为零，且最高权的重数为一。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 取 $r=3,k=3$。不借一般维数公式，逐项计算哪些权来自三个单取、哪些来自一个单取和一个成对取，并写出权为 $-\epsilon_1$ 的非零原始向量。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 只考虑二维向量空间上 $E(v_1)=0,E(v_2)=v_1$ 以及 $H(v_1)=v_1,H(v_2)=-v_2$ 所生成的作用。证明「只有一条被 $E$ 消去的权线」不单独保证不可约，明确指出定理 23.2 还用了什么性质。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 取 $r=4,k=4$，计算 $P^4$ 的总维数和权零重数。给出两个线性无关的权零原始向量并验证它们已张成该权空间。

</div>

[核对本章题解](SOLUTIONS.md#第二十三章)
