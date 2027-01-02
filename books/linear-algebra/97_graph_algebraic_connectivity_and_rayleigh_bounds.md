# 第九十七章　图的代数连通度与 Rayleigh 商估计

图 Laplacian 的核空间由各连通分支上的常值顶点函数张成，零特征值的重数等于连通分支数。对连通图，最小正特征值是在常数向量正交补上的 Rayleigh 商的最小值。本章由此建立图割的谱上界、边权单调性以及最大特征值的度数上界。

## 97.1 代数连通度的变分刻画

考虑有限无向图，顶点数 $n\ge2$，不含自环，边权均严格正。由第九十四章构造加权 Laplacian $L=ADA^\top$，其特征值按非减次序排列为
$$
0=\lambda_1\le\lambda_2\le\cdots\le\lambda_n.
$$
由于常数向量 $\mathbf1$ 在 $L$ 的核中，可选第一个单位特征向量为 $v_1=\mathbf1/\sqrt n$，并在其正交补内补全正交归一特征基。即使图不连通、零特征值重数大于一，仍可按上述方式选择特征基。

**命题 97.1（代数连通度的变分式）。** 有
$$
\lambda_2=
\min_{\substack{x\in\mathbb R^n,\ x\ne0\\\mathbf1^\top x=0}}
\frac{x^\top Lx}{x^\top x}.
\tag{97.1}
$$
且 $\lambda_2>0$ 当且仅当图连通。

**证明。** 任意与常数向量正交的非零向量都可写作 $x=\sum_{j=2}^n c_jv_j$。于是 Rayleigh 商为
$$
\frac{\sum_{j=2}^n\lambda_j c_j^2}{\sum_{j=2}^n c_j^2}\ge\lambda_2,
$$
取 $x=v_2$ 时等号成立。由第九十四章，$\ker L$ 维数等于连通分支数，故零特征值的重数为一当且仅当图连通，亦等价于 $\lambda_2>0$。$\square$

对连通图，$\lambda_2$ 称为图的代数连通度（algebraic connectivity）。由变分公式得到离散 Poincaré 型不等式：
$$
\lambda_2\sum_{u=1}^n(x_u-\bar x)^2
\le\sum_{e:u\to v}w_e(x_v-x_u)^2,
\qquad \bar x=\frac1n\sum_{u=1}^n x_u.
\tag{97.2}
$$
这是因为中心化向量 $x-\bar x\mathbf1$ 与 $\mathbf1$ 正交，且中心化不改变边上的差值。若图连通，$1/\lambda_2$ 是差分能量对中心化向量平方范数的最优估计常数：取 $\lambda_2$ 的特征向量即可得到等号。

## 97.2 图割与代数连通度上界

对非空真顶点子集 $S$，令 $a=|S|$、$b=n-a$，并记割权
$$
w(S,S^c)=\sum_{e\text{ 连接 }S\text{ 与 }S^c}w_e.
$$

**定理 97.2（代数连通度的割上界）。** 对任意这样一个集合，
$$
\lambda_2\le
\frac{n\,w(S,S^c)}{ab}.
\tag{97.3}
$$

**证明。** 令 $x=\mathbf1_S-\frac an\mathbf1$。其坐标和为 $a-\frac an n=0$，且由于 $S,S^c$ 非空而不为零。在 $S$ 中坐标值为 $b/n$，在补集中为 $-a/n$，所以
$$
\|x\|_2^2=a(b/n)^2+b(a/n)^2=ab/n.
$$
任意不跨越该割的边两端坐标相同，能量贡献为零；跨越割的边两端差的绝对值为一，因此 $x^\top Lx=w(S,S^c)$。将该试探向量代入最小值公式 (97.1) 即得结果。$\square$

若某割的割权相对于两侧顶点数较小，(97.3) 即给出较小的代数连通度上界。反之，该估计本身不能由割权的下界推出 $\lambda_2$ 的下界；具体割在此提供谱量的上界。

例如无权完全图 $K_n$ 的每两顶点均相连，$L=nI-\mathbf1\mathbf1^\top$，在 $\mathbf1^\perp$ 上的限制为 $nI$，故 $\lambda_2=n$。任何非空真集合的割权为 $ab$，因此 (97.3) 右侧也为 $n$，对任意此类集合均达到等号。

## 97.3 边权增加时的谱单调性

固定顶点集。若向图中增加一条连接 $u,v$ 的边，权重为 $\gamma>0$，或者将该已有边的权重增加 $\gamma$，记变化前后为 $L,L'$，则
$$
L'=L+\gamma(e_v-e_u)(e_v-e_u)^\top.
\tag{97.4}
$$
因为增加的矩阵是正半定秩一矩阵，$L'\succeq L$，即所有向量的 Laplacian 能量均不减少。由第三十五章的极小极大原理，若两矩阵的特征值都按非减次序排列，则有
$$
\lambda_j(L')\ge\lambda_j(L)\qquad 1\le j\le n.
$$
特别地，可直接由 (97.1) 得 $\lambda_2(L')\ge\lambda_2(L)$：在同一常数向量的正交补中比较 Rayleigh 商再取最小值。该结论适用于连续增加多条边或多次增加边权。特征值未必严格增加；对第二特征值，有如下精确判据。若存在原最小 Rayleigh 商的非零试探向量 $x\perp\mathbf1$，且 $x_u=x_v$，则由 (97.4) 知其新旧能量相等，故新最小值仍为 $\lambda_2(L)$。反之，若 $\lambda_2(L')=\lambda_2(L)$，取新矩阵在常数正交补上的单位最小特征向量 $x$，则 $x^\top L'x=x^\top Lx+\gamma(x_v-x_u)^2$，且 $x^\top Lx\ge\lambda_2(L)$。两个非负的差量之和为零，只能有 $x^\top Lx=\lambda_2(L)$ 与 $x_u=x_v$。因此等号成立当且仅当原最小 Rayleigh 商的方向中至少有一个在新增边的两个端点取相同值。

## 97.4 最大特征值的度数上界

令加权度数 $d_u=\sum_{e\text{ 关联 }u}w_e$，并记 $d_{\max}=\max_u d_u$。利用实数不等式 $(a-b)^2\le2(a^2+b^2)$，
$$
\begin{aligned}
x^\top Lx
&\le2\sum_{e:u\to v}w_e(x_u^2+x_v^2)\\
&=2\sum_u d_u x_u^2\\
&\le2d_{\max}\|x\|^2.
\end{aligned}
$$
取最大 Rayleigh 商即得
$$
\lambda_n\le2d_{\max}.
\tag{97.5}
$$
上述普通加权 Laplacian 的上界依赖最大加权度数。下一章引入按度数归一化的 Laplacian，其谱均位于 $[0,2]$ 内。

## 习题

<div data-mb-exercise="ch97-ex01">

**97.1** 对无权完全图 $K_4$，写出 Laplacian 的矩阵形式，求全部特征值和 $\lambda_2$，再对任意非空真顶点子集核对割上界是否达到等号。

</div>

<div data-mb-exercise="ch97-ex02">

**97.2** 对三顶点无权路径 $1-2-3$，给出 Laplacian 的三个彼此正交的特征向量及其特征值，并写出它的代数连通度。

</div>

<div data-mb-exercise="ch97-ex03">

**97.3** 对四顶点无权路径 $1-2-3-4$，选择 $S=\{1,2\}$，求对应中心化试探向量的平方长度、能量和割上界。不必计算全部特征值。

</div>

<div data-mb-exercise="ch97-ex04">

**97.4** 从 97.2 的三顶点路径出发，增加一条权重为一的边 $1-3$。求新图的特征值，与旧图比较，说明谱单调性是否意味着所有特征值都严格增加。

</div>

<div data-mb-exercise="ch97-ex05">

**97.5** 对四顶点无权星图 $K_{1,3}$，计算全部特征值，并比较 $2d_{\max}$ 上界以及只取一个叶顶点的割上界与实际的 $\lambda_2$。

</div>
