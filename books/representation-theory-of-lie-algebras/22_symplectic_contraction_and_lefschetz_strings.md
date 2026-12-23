# 第二十二章　从一对辛坐标算出全部 Lefschetz 串

辛向量空间中，外幂不一定像 A 型自然表示的外幂那样已经不可约。最小的线索在二次外幂里：一对配好的向量可以被缩成一个数，而所有标准配对的楔积之和却由辛变换固定。把这两个动作来回做，差值只看当前外幂次数。这个简单的交换关系既能把外幂一层层拆开，也能告诉我们每一条由楔乘得到的串在哪里停止。

## 22.1　添一对和删一对

令 $V=\mathbb C^{2r}$，取基 $e_1,\ldots,e_r,f_1,\ldots,f_r$ 及交替非退化形式 $\omega$，满足 $\omega(e_i,f_j)=\delta_{ij}$、$\omega(e_i,e_j)=\omega(f_i,f_j)=0$。记 $\Omega_i=e_i\wedge f_i$、$\Omega=\sum_i\Omega_i$。对任意协向量 $\xi$，缩并 $\iota_\xi$ 对简单外积的定义是：逐项删去第 $a$ 个向量 $v_a$，乘 $(-1)^{a-1}\xi(v_a)$，再求和。我们用
$$
 L(v)=\Omega\wedge v,\qquad
 \mathsf C(v)=\sum_{i=1}^r\iota_{f_i^*}\iota_{e_i^*}(v).
\tag{22.1}
$$
所有不在 $0$ 到 $2r$ 的外幂次数按零处理。$\Omega$ 是二向量而不是二形式；$\omega$ 本身是二形式，区别这两者使两个动作的次数方向不会写反。

**命题 22.1（两个动作都与辛变换交换）。** $L$ 和 $\mathsf C$ 都在辛群作用下等变，也就在其李代数的外幂作用下等变。

**证明。** 在上述基下，$\omega$ 的矩阵为 $J=\left(\begin{smallmatrix}0&I\\-I&0\end{smallmatrix}\right)$，而二向量 $\Omega$ 的反对称系数矩阵也是 $J$。若 $g^{\mathsf T}Jg=J$，取逆再用 $J^{-1}=-J$ 得 $gJg^{\mathsf T}=J$，正是对二向量的变换式。因此 $g\Omega=\Omega$，楔乘等变。对于 $\mathsf C$，对式（22.1）逐次应用带符号删除，得到
$$
 \mathsf C(v_1\wedge\cdots\wedge v_k)
 =\sum_{a<b}(-1)^{a+b-3}\omega(v_a,v_b)\,
 v_1\wedge\cdots\widehat v_a\cdots\widehat v_b\cdots\wedge v_k .
$$
帽号表示略去这一项；一对位置的两种删除顺序有相反符号，正好合成 $\omega(v_a,v_b)$。这个式子只用辛形式，故也与 $g$ 交换。对一参数变换求导，即得李代数等变性。

给基向量标准 Hermitian 内积，外幂上让按同一基次序写成的所有外积单项式正交归一。此时楔乘基向量和按对偶坐标缩并互为伴随，所以 $L^\ast=\mathsf C$；两次伴随应反转次序，恰好与式（22.1）一致。这个内积用于证明单射和直和，不要求整个复辛群保 Hermitian 内积。

## 22.2　各坐标对的数目给出交换子

**定理 22.2（交换关系和范数恒等式）。** 在 $\bigwedge^k V$ 上有
$$
 [\mathsf C,L]=(r-k)I,\qquad
 \|Lv\|^2-\|\mathsf C v\|^2=(r-k)\|v\|^2.
\tag{22.2}
$$

**证明。** 写 $L=\sum_iL_i$、$\mathsf C=\sum_i\mathsf C_i$，每个下标只处理一对 $e_i,f_i$。不同坐标对的这两个偶次数动作交换：加入的一对穿过删除的两项没有总负号，缺项与重项也分别在本对里判断。对于同一对，在外积基单项式中，若两项都没出现，则 $\mathsf C_i L_i$ 恢复原项而 $L_i\mathsf C_i$ 给零；若只出现一项，两个复合都给零；若两项都出现，前一个复合给零，后一个恢复原项。这三个特征值正是 $1,0,-1$，等于 $1$ 减去该对实际占用的向量数。把占用数相加就是 $k$，得第一个等式。再由 $L^\ast=\mathsf C$，两个复合的二次型分别是 $\|Lv\|^2,\|\mathsf C v\|^2$，得到第二式。

若记 $H=[\mathsf C,L]$，则按次数计算有 $[H,\mathsf C]=2\mathsf C$、$[H,L]=-2L$。所以在总外代数上，$\mathsf C,L,H$ 实现了一组 $\mathfrak{sl}_2$ 关系。这里不借助该李代数的一般分类，直接用正范数完成以下分解。

## 22.3　从不能再缩并的向量开始

定义 $P^p=\ker(\mathsf C:\bigwedge^pV\to\bigwedge^{p-2}V)$，称为第 $p$ 次**原始外幂**。由定理 22.2，$L$ 在次数 $k<r$ 单射，而 $\mathsf C$ 在次数 $k>r$ 单射。因此 $p>r$ 没有原始部分。对 $0\le p\le r$，$\mathsf C$ 满到 $\bigwedge^{p-2}V$：这是 $L$ 在次数 $p-2$ 单射的伴随结论，$p=0,1$ 的目标本来就是零。于是
$$
 \dim P^p=\binom{2r}{p}-\binom{2r}{p-2},
\tag{22.3}
$$
负下标的二项式系数取零。

**定理 22.3（串与分解）。** 若 $v\in P^p$ 且 $v\ne0$，则 $v,Lv,\ldots,L^{r-p}v$ 均非零，而 $L^{r-p+1}v=0$。各次外幂有分解
$$
 \bigwedge^kV=
 \bigoplus_{\substack{0\le p\le r,\ j\ge0\\p+2j=k,\ j\le r-p}}
                 L^jP^p .
\tag{22.4}
$$
这里不同 $p$ 的项互相正交，每项都为辛群和辛李代数的子表示。

**证明。** 用式（22.2）和 $\mathsf C v=0$ 可归纳计算，对 $j\ge1$，
$$
 \mathsf C L^j v=j(r-p-j+1)L^{j-1}v.
\tag{22.5}
$$
例如第 $j$ 次交换时，新增的系数为 $r-(p+2j-2)$，它与前 $j-1$ 次的系数相加正是等式中的系数。由 $L^\ast=\mathsf C$，$\|L^jv\|^2=j(r-p-j+1)\|L^{j-1}v\|^2$；系数先为正，然后在 $j=r-p+1$ 为零，于是得到串长。

在每个次数，$\ker\mathsf C$ 是 $\operatorname{im} L$ 的正交补，故 $\bigwedge^kV=P^k\oplus L\bigwedge^{k-2}V$。递推展开第二项，并删除已经归零的串，便得到式（22.4）的张成。若 $L^jv,L^\ell w$ 次数相同且 $j>\ell$，把右侧的 $L^\ell$ 移到左侧成 $\mathsf C^\ell$，再用式（22.5），内积变成一个常数乘 $\langle L^{j-\ell}v,w\rangle$；它为零，因为 $w$ 原始而 $L^{j-\ell}v$ 在 $L$ 的像内。这证明不同起始次数的直和。等变性由命题 22.1 得到。

例如 $r=2$ 时，
$\bigwedge^2V=P^2\oplus\mathbb C\Omega$，维数为 $5+1$。在三次外幂已无原始项，$\bigwedge^3V=L P^1$，维数为 $4$；四次外幂只剩 $\mathbb C\Omega^2$。式（22.4）先拆出这些块，[下一章](23_type_c_fundamental_representations_and_weight_counts.md)再判断原始块是否还能继续拆。

进一步阅读：[Christian Schnell 的线性 Lefschetz 分解讲义](https://www.math.stonybrook.edu/~cschnell/mat545/class17.pdf)。

## 习题

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 取 $r=2$。直接算 $[\mathsf C,L]e_1$ 与 $[\mathsf C,L]\Omega_1$，不用先套式（22.2）。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 取 $r=3$，展开 $\Omega^2,\Omega^3$，用逐对删除算 $\mathsf C\Omega^2$ 和 $\mathsf C\Omega^3$，再与式（22.5）比较。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 当 $r=3$，写出四次外幂的分解与每一项维数；把 $v=\Omega_1\wedge\Omega_2$ 真正拆为 $Lw+c\Omega^2$，其中 $w\in P^2$。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 当 $r=3$ 时，列出从 $1$ 和从 $e_1$ 出发的两条非零楔乘串（指出次数及末项），并计算 $\|L^2e_1\|^2$。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 证明 $\Omega^r=r!\,\Omega_1\wedge\cdots\wedge\Omega_r$，再由辛变换固定 $\Omega$ 推出每个辛变换的行列式为 $1$。

</div>

[核对本章题解](SOLUTIONS.md#第二十二章)
