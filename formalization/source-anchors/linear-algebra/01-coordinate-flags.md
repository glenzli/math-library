# #h-f44855ea14a2fd78 标准旗的尾行秩

本页的原对象取自《线性代数》第163章的命题163.2。来源为修订 60824fdc9169614e9c27d38686b90b4f7387a47f 的 books/linear-algebra/163_echelon_grassmann_cells.md，第52–60行。

令 $\mathbb F=\mathbb R$ 或 $\mathbb C$，$F_i=\operatorname{span}(e_1,\ldots,e_i)$，并取 $F_0=0$。设 $W$ 为 $\mathbb F^n$ 的 $k$ 维子空间。

设 $B$ 是 $W$ 的任意 $n\times k$ 满列秩基矩阵。记 $B_{>i}$ 为取行号 $i+1,\ldots,n$ 后构成的矩阵（当 $i=n$ 时它有零行，秩为零）。

命题 #h-498b04c3ca7e64c2（通过尾行子矩阵的秩计算交维数）：对所有 $0\le i\le n$，
$$
\dim(W\cap F_i)=k-\operatorname{rank} B_{>i}.
$$

**证明。** 线性同构 $x\mapsto Bx$ 从 $\mathbb F^k$ 映到 $W$。向量 $Bx$ 属于 $F_i$ 当且仅当其行号大于 $i$ 的坐标全零，即 $B_{>i}x=0$。于是该同构将 $\ker B_{>i}$ 恰映到 $W\cap F_i$。使用秩—零化度定理得到所求公式。$\square$
