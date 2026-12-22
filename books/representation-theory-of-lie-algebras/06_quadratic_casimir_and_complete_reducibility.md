# 第六章　二次 Casimir 与有限维表示的完全可约性

第五章已经知道，不可约 $\mathfrak{sl}_n$-模由最高权标记。但若一个表示里藏着一个子模，知道子模和商分别是什么，还不能自动把它们拆开。本章先构造一个与全部作用交换的二次算子，再用它找到真正的子模补空间。 不能只按这个算子的特征值分组就结束：三维自然模与其对偶并不同构，却给出同一个二次标量。拆分的关键是设计一个辅助表示，在其中单独认出平凡作用的部分。

## 6.1　从迹配对构造一个与所有作用交换的算子

设 $\mathfrak g=\mathfrak{sl}_n(\mathbb C)$，$n\ge2$，沿用第四章的对角 Cartan 子代数 $\mathfrak h$ 与矩阵单位 $E_{ij}$。对 $X,Y\in\mathfrak g$ 定义 $B(X,Y)=\operatorname{tr}(XY)$。这个配对对称，且由迹的循环性满足
$$
B([Z,X],Y)=-B(X,[Z,Y]).
\tag{6.1}
$$
它非退化：若 $X$ 与全部迹零矩阵正交，先用 $E_{ji}$（$i\ne j$）读出 $X$ 的非对角元，再用 $E_{ii}-E_{jj}$ 看出所有对角元相等；结合 $\operatorname{tr}X=0$，只能是 $X=0$。

**命题 6.1（Casimir 的中心性）。** 取任意一组基 $T_s$ 及其关于 $B$ 的对偶基 $T^s$，则
$$
\Omega=\sum_s T_s T^s\in U(\mathfrak g)
$$
不依赖于基，并与 $U(\mathfrak g)$ 的所有元素交换。这里乘法在第五章定义的包络代数中进行，不是原 $n\times n$ 矩阵的乘法。

**证明。** 张量 $K=\sum_s T_s\otimes T^s$ 在把第二因子与 $Y$ 作 $B$ 配对后，得到 $\sum_s T_s B(T^s,Y)=Y$。非退化性说明这个性质唯一决定 $K$，故无关于基。对张量
$$
\sum_s[Z,T_s]\otimes T^s+T_s\otimes [Z,T^s]
$$
作同样的收缩，第一半是 $[Z,Y]$，第二半由 (6.1) 是 $-[Z,Y]$，所以整个张量为零。用 $U(\mathfrak g)$ 的乘法把张量两因子相乘，就得到 $[Z,\Omega]=0$。$\mathfrak g$ 生成包络代数，故与所有字以及字的线性组合交换。$\square$

有了中心元素后，它在任意表示上给一个线性算子，下面仍写 $\Omega$。它的广义特征空间是子模；这个结论不要求该表示已经分解为不可约模，也不要求 $\Omega$ 已可对角化。

## 6.2　最高权可以直接读出 Casimir 的值

对权 $\lambda\in\mathfrak h^*$，写 $\lambda(\operatorname{diag}(h_1,\ldots,h_n))=\sum_i \lambda_i h_i$，并选唯一满足 $\sum_i\lambda_i=0$ 的系数向量。对两个这样的权用 $(\lambda,\eta)=\sum_i\lambda_i\eta_i$，即由 $B|_{\mathfrak h}$ 诱导的双线性配对。记
$$
\delta=\tfrac12\sum_{i<j}(\epsilon_i-\epsilon_j),
$$
其中 $\epsilon_i$ 取第 $i$ 个对角元。$\delta$ 是正根和的一半。

**定理 6.2（最高权上的 Casimir 标量）。** 若某模由非零最高权向量 $v_\lambda$ 生成，则 $\Omega$ 在整模上等于标量
$$
c(\lambda)=(\lambda,\lambda+2\delta)
=\sum_i\lambda_i^2+\sum_{i<j}(\lambda_i-\lambda_j).
\tag{6.2}
$$
对支配整权，$c(\lambda)$ 是非负实数，且只在 $\lambda=0$ 时为零。

**证明。** 迹配对使 $E_{ij}$ 与 $E_{ji}$ 对偶，且根空间与 $\mathfrak h$ 正交。取 $\mathfrak h$ 的一组基 $D_s$ 和对偶基 $D^s$，则
$$
\Omega=\sum_s D_sD^s+\sum_{i<j}(E_{ij}E_{ji}+E_{ji}E_{ij}).
$$
第一项在 $v_\lambda$ 上给 $\sum_s\lambda(D_s)\lambda(D^s)=(\lambda,\lambda)$。对每个 $i<j$，$E_{ij}v_\lambda=0$，所以上式相应的两项合成 $[E_{ij},E_{ji}]v_\lambda=(E_{ii}-E_{jj})v_\lambda$；其标量是 $\lambda_i-\lambda_j$。这给出 (6.2)。中心性把同一标量从生成向量传给它所生成的每个向量。

若 $\lambda$ 支配整，则 $\lambda_i-\lambda_{i+1}$ 为非负整数，结合 $\sum_i\lambda_i=0$ 得 $\lambda_i$ 都是实数且依次非增。因此 (6.2) 两个和都非负，若总和为零，则平方和为零，$\lambda=0$。$\square$

例：对 $n=2$，若最高权标签是 $\lambda(H_1)=d$，则系数向量为 $(d/2,-d/2)$，标量是 $d(d+2)/2$。这里固定了迹配对；把二次算子整体乘二会得到不同的数值，而不改变以下分解论证。

## 6.3　只需先学会把平凡商拆出来

称一个 Lie 代数是**完满的**，若它等于其内部交换子所张成的空间。$\mathfrak{sl}_n$ 具有这个性质：$E_{ii}-E_{jj}=[E_{ij},E_{ji}]$，且对 $i\ne j$，$[E_{ii}-E_{jj},E_{ij}]=2E_{ij}$。这些元素张成 $\mathfrak{sl}_n$。

**引理 6.3（完满性消去平凡因子之间的上三角项）。** 若一个有限维完满 Lie 代数的模有有限过滤 $0=M_0\subset M_1\subset\cdots\subset M_r=M$，每个商层均为平凡作用，则整个 $M$ 上的作用也是平凡的。

**证明。** 记 $L_d$ 为把 $M_j$ 送入 $M_{j-d}$ 的线性算子（下标非正时取零）。于是 $\rho(\mathfrak g)\subseteq L_1$，且 $[L_d,L_e]\subseteq L_{d+e}$，因为两种复合各下降 $d+e$ 层。完满性使 $\rho(\mathfrak g)$ 由其自己的交换子张成；若已在 $L_d$，便在 $L_{2d}$。重复直到 $2^k\ge r$，便得到 $\rho(\mathfrak g)=0$。$\square$

**命题 6.4（任何到平凡直线的满射都有不变提升）。** 设 $M$ 为有限维 $\mathfrak g$-模，$p:M\to\mathbb C$ 是一个满的模同态，目标为平凡模。则存在 $\mathfrak g$-不变的 $u\in M$，使 $p(u)=1$。

**证明。** 取足够大的整数 $N$，使 $\ker\Omega^N=\ker\Omega^{2N}$。于是
$$
M=\ker\Omega^N\oplus\operatorname{im}\Omega^N.
$$
交为零：若 $\Omega^Nv$ 又被 $\Omega^N$ 杀死，则 $v\in\ker\Omega^{2N}=\ker\Omega^N$；维数和由秩零化度公式给出。两个空间都是子模。因 $\Omega$ 在目标平凡模上为零，$\operatorname{im}\Omega^N$ 被 $p$ 杀死，故 $\ker\Omega^N$ 仍满射到 $\mathbb C$。

在 $\ker\Omega^N$ 中按维数逐步取真子模得到不可约商层。每一层上 $\Omega$ 皆幂零，所以用第五章的分类及定理 6.2，其最高权必为零。最高权零对应的不可约模是平凡模（平凡模本身已实现它）。由引理 6.3，$\ker\Omega^N$ 的每个向量都不变，从中选一个映为 $1$ 即可。$\square$

**定理 6.5（$\mathfrak{sl}_n$ 的完全可约性）。** 任一有限维复 $\mathfrak{sl}_n$-模的每个子模都有一个不变的线性补空间。因此有限维模是有限个不可约模的直和。

**证明。** 给定子模 $0\ne U\subseteq V$，令 $\mathfrak g$ 作用在 $\operatorname{Hom}_{\mathbb C}(V,U)$ 上：
$$
(X\cdot A)(v)=X(Av)-A(Xv).
$$
两个这样的作用取交换子时交叉项抵消，留下 $[X,Y]\cdot A$，所以确是模。考察所有满足 $A|_U=s\,\operatorname{id}_U$ 的 $A$ 构成的子空间 $P$。对于这样的 $A$，$(X\cdot A)|_U=0$，故 $P$ 是子模，且取标量 $A\mapsto s$ 是到平凡直线的模同态。普通线性回缩已经给一个 $s=1$ 的元素，所以满射。命题 6.4 给出一个不变的 $A$ 且 $A|_U=\operatorname{id}_U$。不变性就是 $A(Xv)=X(Av)$，故 $\ker A$ 是所需的补模。$U=0$ 时直接取 $V$。最后对维数归纳即有不可约直和分解。$\square$

这一步不需要不同不可约模都有不同的 Casimir 标量；它们确实可以重合。证明只使用零标量在不可约模中恰好挑出平凡模，并且将一般补空间的问题搬到了带平凡商的辅助模 $P$ 上。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 对 $\mathfrak{sl}_3$，算基 $H_i=E_{ii}-E_{i+1,i+1}$ 的迹配对矩阵及对偶基。若最高权标签为 $(a,b)$，求 $c(\lambda)$ 关于 $a,b$ 的公式。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 分别算自然模 $\mathbb C^n$ 和伴随模 $\mathfrak{sl}_n$ 上的 Casimir 标量。对于前者，从矩阵单位组成的 Casimir 表达式再核对一次。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 设 $0\to U\to V\to W\to0$ 是模的短正合列，且 $\Omega$ 在 $U,W$ 上分别是标量 $c_U\ne c_W$。直接用 $\Omega$ 写出到 $U$ 的不变投影。并以 $\mathfrak{sl}_3$ 的两个不同不可约模说明，标量不同不是不可约模不同的必要条件。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 证明任一完满 Lie 代数到严格上三角 Lie 代数的同态为零。给一个一维非完满 Lie 代数的二维表示，说明各组成因子平凡，但整体不平凡且不能拆成平凡模直和。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 在 $\operatorname{End}(\mathbb C^n)$ 上令 $\mathfrak{sl}_n$ 按交换子作用。用原矩阵直接验证 $\Omega A=2n A-2\operatorname{tr}(A)I$，再写出抽取标量矩阵分量的 Casimir 投影。

</div>
