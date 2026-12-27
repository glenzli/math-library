# #h-5ec371c86f3776f5 广义严格行对角占优的加权逆范数

定理 #h-8607695031a195ef（广义严格行占优的加权逆范数）：设整数 $n\ge1$，矩阵 $A=(a_{ij})\in\mathbb C^{n\times n}$，且正权向量 $w$ 满足每一行的严格不等式 $\sum_{j\ne i}|a_{ij}|w_j<|a_{ii}|w_i$。定义
$$
\|x\|_w=\max_i\frac{|x_i|}{w_i},
\qquad
\delta(w)=\min_i\left(|a_{ii}|-\sum_{j\ne i}|a_{ij}|\frac{w_j}{w_i}\right).
$$
则 $\delta(w)>0$，每个 $x\in\mathbb C^n$ 都满足 $\|Ax\|_w\ge\delta(w)\|x\|_w$，而 $A$ 可逆，且由该向量范数诱导的算子范数满足 $\|A^{-1}\|_w\le1/\delta(w)$。

证明：取 $i$ 使 $|x_i|/w_i=\|x\|_w$。以 $w_i$ 归一化第 $i$ 行的反三角不等式，右端不小于 $\left(|a_{ii}|-\sum_{j\ne i}|a_{ij}|w_j/w_i\right)\|x\|_w$。该估计也适用于 $x=0$。左端不大于 $\|Ax\|_w$，得到下界。每行的间隙严格为正，有限非空行集的最小间隙也严格为正。下界使方阵 $A$ 的线性映射单射，故可逆。令 $x=A^{-1}y$，对所有 $y$ 得 $\|A^{-1}y\|_w\le \|y\|_w/\delta(w)$，由诱导范数定义得到逆界。$\square$

教材来源为 `249ad7078c02f10018d18a209937d21e722cb67f` 中 `books/linear-algebra/198_generalized_diagonal_dominance_and_inverse_bounds.md` 的第 92–106 行。第 15–21、87–91 行给出严格占优与最小间隙的假设和定义。
