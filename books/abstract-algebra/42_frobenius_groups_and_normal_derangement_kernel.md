# 第四十二章　Frobenius 群与正规核定理

Frobenius 群是一类满足特殊不动点条件的有限传递置换群。其非恒等元素至多固定一个点，因此全部无不动点元素与单位元构成一个基数等于作用点集基数的集合。Frobenius 定理断言此集合为正规子群。本章通过诱导虚特征标构造其表示核刻画，并证明半直积分解及相应的逆构造。

## 42.1 Frobenius 作用及其不动点计数

设有限群 $G$ 传递地作用于有限集合 $\Omega$，$n=|\Omega|>1$，点 $\alpha$ 的稳定子群 $H=G_\alpha$ 非平凡。假设任一 $g\ne1$ 至多固定一个点（由此知作用必忠实，因作用核中元素固定全部点）。具有此类置换作用的 $G$ 称为 Frobenius 群。称没有不动点的元素为无不动点元素（derangement），并记

$$
 K=\{1\}\cup\{g\in G:\operatorname{Fix}_{\Omega}(g)=\varnothing\}.
$$

传递性保证各点稳定子彼此共轭，而去掉单位元后的稳定子两两不交。因此 $G\setminus K$ 为 $n$ 个基数均为 $|H|-1$ 的集合的不交并。由 $|G|=n|H|$ 得 $|K|=n$。此处只得到基数公式，尚未证明 $K$ 对乘法封闭。

对 $h\in H\setminus\{1\}$，$x^{-1}hx\in H$ 当且仅当 $h$ 固定 $x\alpha$，等价于 $x\in H$。所以 $H$ 内非恒等元的共轭关系未因嵌入 $G$ 而扩大；特别地，$C_G(h)=C_H(h)$。

## 42.2 诱导虚特征标的不可约性

对 $H$ 的不可约复特征标 $\theta$，设 $d=\theta(1)$。考虑 $G$ 的虚特征标

$$
 \widetilde\theta=\operatorname{Ind}_H^G(\theta-d\,1_H)+d\,1_G.
$$

虚特征标是实际特征标的整数线性组合。减去 $d\,1_H$，使得被诱导的函数在单位元处取值为零。由[诱导特征标公式](30_induced_representations_and_frobenius_reciprocity.md)，若 $g$ 没有不动点，$x^{-1}gx$ 不可能属于 $H$，诱导项为零；在单位元处诱导项也为零。因此 $\widetilde\theta$ 在 $K$ 上恒为 $d$。若 $h\in H\setminus\{1\}$，诱导公式中的 $x$ 恰遍历 $H$，从而 $\widetilde\theta(h)=\theta(h)$。

**命题（诱导虚特征标的不可约性）。** 每个 $\widetilde\theta$ 都是 $G$ 的不可约复特征标。

**证明。** 在 $K$ 上的模平方和为 $nd^2$；其余元素为 $n$ 个稳定子去掉单位元后的不交并，每个集合上的模平方和与 $\theta$ 在 $H\setminus\{1\}$ 上相同。故

$$
 \bigl\langle\widetilde\theta,\widetilde\theta\bigr\rangle_G
 =\frac{nd^2+n\sum_{h\in H\setminus\{1\}}|\theta(h)|^2}{n|H|}
 =1.
$$

不可约特征标组成标准正交基，而虚特征标在该基中的系数为整数。自身内积为一说明恰有一个系数是 $1$ 或 $-1$，其余均为零。由于 $\widetilde\theta(1)=d>0$ 且不可约特征标在单位元处取正整数，负号不可能出现。因此所得为实际不可约复特征标，论证不要求 $H$ 或 $G$ 可解。

## 42.3 Frobenius 正规核定理

**定理（Frobenius 正规核）。** $K$ 是 $G$ 的正规子群，且它在 $\Omega$ 上正则（自由且传递）。于是 $G=K\rtimes H$。

**证明。** 有限阶复矩阵可对角化，特征值均为单位根。若迹等于矩阵阶数，则所有特征值的实部之和等于阶数，而各实部至多为1，所以所有特征值均为1，由可对角化性知该矩阵为单位矩阵。因此有限群表示中的元素属于表示核当且仅当其特征标值等于维数。由上一节命题，每个 $\widetilde\theta$ 为实际表示的特征标且次数为 $d$；其在 $K$ 上恒取 $d$，故 $K$ 包含于所有这些表示核的交。反之，任意 $g\notin K$ 共轭于某个非单位元 $h\in H$。存在 $H$ 的不可约特征标 $\theta$ 使 $\theta(h)\ne\theta(1)$，否则 $H$ 的正则表示特征标 $\sum_\theta \theta(1)\theta$ 在 $h$ 处将取值 $\sum_\theta\theta(1)^2=|H|$，与其在非单位元处取值零矛盾。此时 $\widetilde\theta(g)=\widetilde\theta(h)=\theta(h)\ne d$，故 $g$ 不属于对应表示核。由双向包含，$K$ 恰是这些表示核的交，必为正规子群。

$K$ 的非恒等元没有不动点，故点稳定子在 $K$ 中为平凡子群。$|K|=|\Omega|$，所以 $K$ 的轨道等于整个点集。最后 $K\cap H=\{1\}$ 且 $|K||H|=|G|$，故 $KH=G$，得到半直积。

## 42.4 半直积与无不动点自同构作用

若 $h\in H\setminus\{1\}$ 与 $k\in K$ 交换，则 $h$ 同时固定 $\alpha$ 与 $k\alpha$，因此 $k=1$。即$H$ 的每个非恒等元在 $K$ 上的共轭作用只固定单位元。反之，给定满足该条件的有限群自同构作用，定义半直积 $K\rtimes H$ 在 $K$ 上的作用：

$$
 (k,h)\cdot x=k\,h(x).
$$

**命题（半直积的 Frobenius 作用）。** 设 $K,H$ 为非平凡有限群，给定 $H$ 在 $K$ 上的自同构作用。若每个 $h\ne1$ 在 $K$ 上仅固定单位元，则上述半直积 $K\rtimes H$ 在 $K$ 上的作用是 Frobenius 作用。其中无不动点元素恰为非单位元的左平移 $(k,1)$。

**证明。** 由半直积乘法 $(k,h)(k',h')=(k\,h(k'),hh')$ 知给定公式定义群作用。左平移使作用传递，且单位元 $1\in K$ 的稳定子为 $\{1\}\times H$，非平凡；点集基数大于一。非单位元左平移无不动点。若 $h\ne1$ 且 $(k,h)$ 同时固定 $x,y$，则 $h(x^{-1}y)=h(x)^{-1}h(y)=x^{-1}y$，故 $x=y$。对于固定 $h\ne1$ 考察 $F_h(x)=xh(x)^{-1}$；若 $F_h(x)=F_h(y)$，则 $y^{-1}x=h(y)^{-1}h(x)=h(y^{-1}x)$，由假设得 $x=y$，故 $F_h$ 单射，由有限性知满射。因此对任意 $k\in K$，方程 $k=F_h(x)$ 有唯一解，且等价于 $k\,h(x)=x$，故 $(k,h)$ 有唯一不动点。由此满足 Frobenius 作用全部条件，无不动点元素正是非单位元的左平移。

例如在 $\mathbb F_7$ 的七个点上，$x\mapsto ax+b$，其中 $a\in\{1,2,4\}$、$b\in\mathbb F_7$，构成二十一阶群。只有非零纯平移没有不动点。下一章将根据平移子群的线性特征标确定整个群的不可约特征标。

## 习题

<div data-mb-exercise="ch42-ex01">

在上例中，分别计算固定七个点、固定一个点和不固定任何点的元素数目。求 $x\mapsto2x+3$ 的不动点。

</div>

<div data-mb-exercise="ch42-ex02">

$n\ge3$ 时，令二面体群在 $\mathbb Z/n\mathbb Z$ 上通过平移 $x\mapsto x+1$ 与反射 $x\mapsto -x$ 作用。证明这个顶点作用为 Frobenius 作用，当且仅当 $n$ 为奇数，并指出此时的核。

</div>

<div data-mb-exercise="ch42-ex03">

对 $h\in H\setminus\{1\}$，用本章结论比较它在 $G$ 与在 $H$ 中的共轭类大小。说明上述比较式在 $h=1$ 时不能成立的原因。

</div>

<div data-mb-exercise="ch42-ex04">

若补群 $H$ 的阶为二，求它的两个不可约特征标所给的 $\widetilde\theta$ 的值。确定其中哪个表示的核等于 $K$。

</div>

<div data-mb-exercise="ch42-ex05">

证明 $|H|$ 整除 $|K|-1$，并据此证明十三点的 Frobenius 作用不可能有五阶点稳定子。

</div>

[查看本章题解](SOLUTIONS.md#第四十二章)
