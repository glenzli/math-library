# 第十二章　两个降根算子为何会产生新的奇异向量

在 $\mathfrak{sl}_2$ 里，从最高向量向下走只有一个方向，哪一阶被升根算子杀死，可以读一条系数。到了 $\mathfrak{sl}_3$，先走第一根再走第二根，和按反顺序走，并不相同；它们在同一个权空间里可以作线性组合。奇异向量因而可能来自两条路径的抵消，而不需要某条单根链先断掉。

## 12.1　有序词不仅张成，而且独立

[第五章](05_highest_weight_classification_for_sl_n.md)用换序证明有序词张成包络代数。现在说明为什么这样表示没有重复。这一步用的关系，就是李括号满足的 Jacobi 恒等式。

**定理 12.1（PBW 有序基）。** 设 $\mathfrak a$ 是有限维复李代数，取有序基 $b_1<\cdots<b_m$。$U(\mathfrak a)$ 的线性基是 $b_1^{q_1}\cdots b_m^{q_m}$，其中各 $q_i\ge0$。

**证明。** 用 $xy\mapsto yx+[x,y]$ 改写一个相邻逆序对 $x>y$，括号再展开成基的线性组合。每个分支的长度变短，或长度不变而逆序数减少，所以改写终止。为证明正规形唯一，按这两个指标归纳，比较前两种不同的改写选择。不重叠的相邻对可以彼此独立改写，先后两种顺序得到同一个双展开；再用归纳处理其各项。

重叠时只有 $x>y>z$ 的三连词。先改写左边或先改写右边，再把长度三的主项都排成 $zyx$，得到
$$
\begin{aligned}
zyx+[y,z]x+y[x,z]+[x,y]z,\\
zyx+z[x,y]+[x,z]y+x[y,z].
\end{aligned}
$$
比较长度更短的余项时，两个线性括号因子的交换仍按 $uv-vu=[u,v]$ 改写。于是差的正规形是
$$
[[y,z],x]+[y,[x,z]]+[[x,y],z]=0 .
$$
若三连词前后还有别的字母，这个计算仍成立：主项完全相同，余项的总长度比原词短，故其中每次二字换序都可用归纳结论。这样任一两种第一步都给同一正规形，归纳即建立唯一性。

把取正规形线性延拓到词的向量空间。它将任何带前缀和后缀的关系 $uv-vu-[u,v]$ 送为零，故通过定义包络代数的商。每个有序词的正规形就是它自己；若有序词有非平凡线性关系，取正规形便给出同名形式基的同一关系，不可能。因此它们独立并张成。

由同一证明，用词长给 $U(\mathfrak a)$ 滤过，最高长度部分的交换不再有括号修正，相关分次代数就是按 $b_i$ 标记的多项式环。特别地，两个非零元素的最高长度符号相乘非零，故 $U(\mathfrak a)$ 没有零因子。下面正要用这一点跟踪模的嵌入。

## 12.2　秩二 Verma 模及其权空间

在 $\mathfrak g=\mathfrak{sl}_3(\mathbb C)$ 中，取
$$
e_1=E_{12},\quad e_2=E_{23},\quad
x=E_{21},\quad y=E_{32},\quad z=E_{31},\qquad
h_i=[e_i,f_i]\ \ (f_1=x,\ f_2=y).
$$
沿用[第四章](04_cartan_subalgebra_and_roots_of_sl_n.md)的简单根 $\alpha_1,\alpha_2$。负根三元组满足 $yx=xy+z$，且 $z$ 和 $x,y$ 都交换。记 $\mathfrak n^-$ 为这三者张成的负根子代数，$U_-=U(\mathfrak n^-)$。

用最高权 $\lambda$ 在上三角子代数 $\mathfrak b=\mathfrak h\oplus\mathfrak n^+$ 上定义一维模 $\mathbb C_\lambda$：$\mathfrak n^+$ 作用为零，对角元按 $\lambda$ 作用。定义
$$
M(\lambda)=U(\mathfrak g)\otimes_{U(\mathfrak b)}\mathbb C_\lambda,\qquad
v_\lambda=1\otimes1.
$$
这和第五章的左理想商有同一普适性质：任何被正根杀死、且对角权为 $\lambda$ 的向量 $v$ 都给出唯一模态射 $M(\lambda)\to\langle U(\mathfrak g)v\rangle$，由 $u\otimes1\mapsto uv$ 定义。

将 PBW 基排序为先负根、后 $\mathfrak b$，乘法给 $U_-\otimes U(\mathfrak b)\cong U(\mathfrak g)$ 的向量空间同构，且兼容右 $U(\mathfrak b)$ 作用。因此 $M(\lambda)$ 作为左 $U_-$ 模自由秩一；可以用 $x^a z^b y^c v_\lambda$ 作基，也可将负根顺序反过来再排序。前一种基的权为
$$
\lambda-(a+b)\alpha_1-(b+c)\alpha_2.
$$
所以在权 $\lambda-p\alpha_1-q\alpha_2$ 上（$p,q\ge0$），有恰好 $\min(p,q)+1$ 个基元：$b$ 可以取从零到 $\min(p,q)$ 的每个整数，而 $a,c$ 随之确定。几条降权路径即使到同一个权，仍可以给出独立向量。

**命题 12.2（奇异向量给出嵌入）。** 若 $w$ 是 $M(\lambda)$ 中被 $e_1,e_2$ 杀死的非零权向量，权为 $\mu$，则送 $v_\mu$ 到 $w$ 定义一个注入的模态射 $M(\mu)\to M(\lambda)$。若 $\mu\ne\lambda$，这个像是严格子模。

**证明。** $[e_1,e_2]=E_{13}$ 也杀死 $w$，故普适性质给出态射。写 $w=A v_\lambda$，其中 $0\ne A\in U_-$。在两个自由左 $U_-$ 模的标识下，态射把 $B$ 送到 $BA$，而 $U_-$ 无零因子，因此注入。若 $\mu\ne\lambda$，它比 $\lambda$ 少一个非零的简单根非负组合；生成的子模只含进一步下降得到的权，不含 $v_\lambda$ 所在的最高权，故是严格子模。

## 12.3　第一条混合根上的抵消

写 $\lambda_i=\lambda(h_i)$。在单根链上，按[第十章](10_rank_one_verma_modules_and_singular_vectors.md)的秩一计算，$e_1x^k v_\lambda=k(\lambda_1-k+1)x^{k-1}v_\lambda$；且 $e_2$ 与 $x$ 交换，故始终杀死这条链。于是当 $\lambda_1=m\in\mathbb Z_{\ge0}$ 时，$x^{m+1}v_\lambda$ 给出一个严格 Verma 子模。第二根链以 $y,e_2,\lambda_2$ 给出对应结论。

**命题 12.3。** 在权 $\lambda-\alpha_1-\alpha_2$ 处存在奇异向量，当且仅当 $\lambda_1+\lambda_2=-1$。此时奇异向量空间是一维，由
$$
\lambda_1\,xyv_\lambda-(\lambda_1+1)\,yxv_\lambda
\tag{12.1}
$$
张成。

**证明。** $xyv_\lambda,yxv_\lambda$ 是这一层的一组基：PBW 先给 $xyv_\lambda,zv_\lambda$，再用 $yx=xy+z$ 换基。$e_1$ 的像在 $\mathbb C yv_\lambda$ 中，$e_2$ 的像在 $\mathbb C xv_\lambda$ 中。利用 $[e_1,x]=h_1$、$[e_2,y]=h_2$、交叉交换子为零，以及 $[h_1,y]=y$、$[h_2,x]=x$，两个算子合起来的矩阵为
$$
\begin{pmatrix}
\lambda_1+1&\lambda_1\\
\lambda_2&\lambda_2+1
\end{pmatrix}.
$$
例如 $e_1 xyv_\lambda=h_1 yv_\lambda=(\lambda_1+1)yv_\lambda$，另三项按相同交换规则计算。行列式是 $\lambda_1+\lambda_2+1$。第一行从不全零，故行列式为零时核为一维；第一行的核向量 $(\lambda_1,-\lambda_1-1)$ 便给 (12.1)，并由行列式为零也被第二行杀死。

取 $\lambda_1=\lambda_2=-1/2$，两条单根链里都没有奇异向量，但 $xyv_\lambda+yxv_\lambda$ 已是奇异向量。这说明在秩二，仅分别检查两条简单根链不能断定整个模不可约。本章只计算了这几层，并未声称穷尽 $\mathfrak{sl}_3$ 所有奇异向量。[下一章](13_explicit_sl3_bgg_resolution.md)会在几个完全显式的权上使用这里的嵌入。

对照资料：[Pavel Etingof，MIT 18.757 第八讲：Highest Weight Modules and Verma Modules](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/resources/mit18_757_f23_lec08_pdf/)。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 用 $yx=xy+z$ 与 $z$ 的中心性，把 $yx^3$、$y^2x^2$ 用 $x^a z^b y^c$ 的次序展开，写明所有系数。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 写出 $M(\lambda)$ 在权 $\lambda-2\alpha_1-3\alpha_2$ 处的三个 PBW 基元。另说明在权 $\lambda-\alpha_1-\alpha_2$ 处，为什么 $xyv_\lambda$ 与 $yxv_\lambda$ 并不相同。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 若 $\lambda(h_1)=2,\lambda(h_2)=-5/2$，找出第一根链的奇异向量、计算其权的两个对角标签，并说明得到怎样的嵌入。第二根链是否有奇异向量？

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 若 $(\lambda_1,\lambda_2)=(-2,1)$，写出 (12.1) 与第二根链的奇异向量。证明前者不可能属于后者生成的子模。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 若 $(\lambda_1,\lambda_2)=(0,-1)$，求混合层的奇异向量，并判断它是否属于 $xv_\lambda$ 生成的子模。用这条子模内部的秩一链解释为什么会发生这种包含。

</div>
