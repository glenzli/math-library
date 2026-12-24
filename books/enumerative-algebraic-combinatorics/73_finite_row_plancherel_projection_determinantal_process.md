# 第七十三章　有限行 Plancherel 的正交投影点过程：从子行列式平方读出相关函数

上一章将限制杨图行数的 Poisson 化 Plancherel 权重表示成同一矩阵的子行列式平方，并用 Gram 行列式归一化。在这种形式中，杨图的严格递减位置可以直接看成一组随机粒子：每个位置被占用的概率、两个位置同时被占用的概率，都由同一个正交投影矩阵的主子行列式给出。我们会不依赖一般行列式点过程理论，直接从一个有限支撑变量的乘积生成函数证明相关函数公式，再解释为什么这确实是正交投影。这样下一步增加允许的行数时，就可以用 Hilbert 空间中的子空间收敛直接研究整个边界粒子过程。

## 73.1 条件概率与 Gram 矩阵归一化

固定 $t>0$、整数 $\ell\ge1$，沿用[前章](72_poissonized_plancherel_gessel_toeplitz_determinant.md)的矩阵
$$
 A(x,j)=
 \begin{cases}t^{x+j}/(x+j)!,&x+j\ge0,\\0,&x+j<0,\end{cases}
 \quad x\in\mathbb Z,\quad j=1,\ldots,\ell.
$$
记 $G=A^*A$，已知其正定可逆。Poisson 化 Plancherel 分布条件于行数不超过 $\ell$ 时，位置集合
$$
 X_\ell=\{\lambda_i-i:1\le i\le\ell\}
$$
恰有 $\ell$ 个粒子。由前章公式，这个随机集合的概率为
$$
 \mathbb P(X_\ell=X)=
     \frac{(\det A[X,:])^2}{\det G}
 \quad(|X|=\ell).
$$
若某点在 $x<-\ell$，矩阵对应行全零，因此包含它的集合概率为零。

把 $A$ 视为从 $K^\ell$（这里使用实数作为概率权重的标量，也可复化）到 $\ell^2(\mathbb Z)$ 的有界线性映射。它的列线性无关，由此构造核
$$
 K_\ell(x,y)=\sum_{i,j=1}^\ell A(x,i)(G^{-1})_{ij}A(y,j),
 \qquad K_\ell= A G^{-1}A^* .
$$
矩阵核为实数、对称。直接相乘给
$$
 K_\ell^*=K_\ell,\qquad
 K_\ell^2=A G^{-1}(A^*A)G^{-1}A^*=K_\ell.
$$
并且它在 $A$ 的列空间上作用为恒等、在其正交补上为零，故是到该列空间的正交投影，秩为 $\ell$。特别地，$0\le K_\ell(x,x)\le1$，因其对角元素是单位坐标向量投影后的平方范数。

## 73.2 有限支撑乘积生成函数与相关函数

取任意有限集合 $S\subset\mathbb Z$，给每个 $x\in S$ 配形式变量 $z_x$；其他位置变量取零。考虑随机乘积
$$
 \mathbb E\prod_{x\in X_\ell}(1+z_x).
$$
这是关于有限个 $z_x$ 的多项式。由概率公式，
$$
 \mathbb E\prod_{x\in X_\ell}(1+z_x)
 =\frac{\det(A^*(I+Z)A)}{\det G}
 =\frac{\det(G+A^*ZA)}{\det G},
$$
其中 $Z$ 是只在 $S$ 上非零的对角矩阵，$Z(x,x)=z_x$。第一等式是加权 Cauchy–Binet。可先在有限行矩阵上用 Cauchy–Binet 两个矩阵的乘积形式证明，再令行上界趋于无穷。对于有限 $S$ 中的固定变量赋值，右边的多项式权重有统一上界，原无权子行列式平方可求和，故该极限按绝对收敛成立；等式也可视为有限变量多项式恒等式。

将 $A_S$ 记为只取 $S$ 中行的矩阵，$Z_S$ 为相应有限对角矩阵。利用有限矩阵的 Sylvester 行列式恒等式 $\det(I+BC)=\det(I+CB)$，得
$$
 \mathbb E\prod_{x\in X_\ell}(1+z_x)
 =\det(I_{S}+ Z_S A_S G^{-1}A_S^*)
 =\det(I_S+ Z_SK_\ell[S,S]).
$$
展开有限行列式。若在某些行选取来自 $Z_SK_\ell$ 的部分，其他行选恒等矩阵，则剩余列也被强制为同一个选中集合；该项正好是选中集合的主子行列式乘对应的变量积。于是
$$
 \det(I_S+Z_SK_\ell[S,S])
 =\sum_{F\subseteq S}
       \left(\prod_{x\in F}z_x\right)\det K_\ell[F,F].
$$
左侧随机乘积展开后，对每个变量积 $\prod_{x\in F}z_x$ 的期望系数恰是 $\mathbb P(F\subseteq X_\ell)$。比较系数便得
$$
 \boxed{\displaystyle
 \mathbb P(F\subseteq X_\ell)=\det K_\ell[F,F]}
$$
对任意有限位置集合 $F$ 成立。这就是行列式点过程的定义关系，不需要先引入无限行列式。

## 73.3 一点、两点与总粒子数

特别地，
$$
 \mathbb P(x\in X_\ell)=K_\ell(x,x).
$$
若 $x\ne y$，由二阶行列式得
$$
 \mathbb P(x,y\in X_\ell)
 =K_\ell(x,x)K_\ell(y,y)-|K_\ell(x,y)|^2.
$$
因此占用指示变量之间协方差为 $-|K_\ell(x,y)|^2$，特别是非正的。这不是说不同粒子位置独立，而恰有一个可精确计算的排斥关系。

由于 $X_\ell$ 总含 $\ell$ 个点，所有一点概率之和为 $\ell$。核的投影解释也给出同一结果：选取列空间的一组正交单位基 $\varphi_1,\ldots,\varphi_\ell$，则
$$
 K_\ell(x,x)=\sum_{j=1}^\ell|\varphi_j(x)|^2,
 \qquad \sum_{x\in\mathbb Z}K_\ell(x,x)=\ell .
$$

例如 $\ell=1$ 时，唯一列为 $a(x)=t^{x+1}/(x+1)!$（$x\ge-1$，否则零），所以
$$
 K_1(x,y)=\frac{a(x)a(y)}{I_0(2t)}.
$$
唯一粒子的边缘位置概率为 $a(x)^2/I_0(2t)$，吻合条件于只有一行的图形分布。若 $\ell=2$，则
$$
 G=\begin{pmatrix}I_0(2t)&I_1(2t)\\I_1(2t)&I_0(2t)\end{pmatrix}.
$$
用二阶逆矩阵即可得到所有一点概率与两点概率。有限行条件始终使投影秩有限，起点位置依次从 $-1$ 到 $-\ell$；下一章会利用这种列向量的特殊结构，先增加 $\ell$，构造没有行数限制的粒子核。

## 习题

<div data-mb-exercise="ch73-ex01">

证明 Gram 矩阵 $G=A^*A$ 正定时，$K=A G^{-1} A^*$ 是到 $\operatorname{im}A$ 的正交投影，并推导 $0\le K(x,x)\le1$。

</div>

<div data-mb-exercise="ch73-ex02">

取 $\ell=1$、$t>0$，写出唯一粒子位于 $x=-1,0,1$ 的各个概率，核对其对应于空图、单格图和两格单行图的条件权重。

</div>

<div data-mb-exercise="ch73-ex03">

对有限两点集合 $S=\{x,y\}$（$x\ne y$），完全展开 $\det(I_S+Z_SK_\ell[S,S])$，从中读出一点与两点概率以及占用指示量协方差。

</div>

<div data-mb-exercise="ch73-ex04">

取 $\ell=2$，简记 $a=I_0(2t),b=I_1(2t)$。利用新核 $K_2$ 计算位置 $x=-2$ 的一点概率及 $x=-2,y=-1$ 的两点同时占用概率，并解释后一事件为什么等于条件于行数不超过二的空图概率。

</div>

<div data-mb-exercise="ch73-ex05">

用正交投影的一组正交单位基表示 $K_\ell(x,x)$，证明全部一点概率之和等于 $\ell$。说明这与一般有限集合占用数期望的求和公式如何一致。

</div>
