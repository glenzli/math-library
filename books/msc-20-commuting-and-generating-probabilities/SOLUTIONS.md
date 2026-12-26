# 习题解答

## 第一章

[返回第一章习题](01_commuting_probability_and_conjugacy.md#习题)

<div data-mb-solution="answer-grp-prob-01-products" data-mb-for="grp-prob-01-products">

**1.1。** 两个直积元素交换恰在两个坐标的对应元素对都交换时发生。计数中可独立选择两个坐标里的可交换对，因此可交换有序对数是两个因子的乘积。总有序对数也是这两个因子总数的乘积，除得所述公式。代入 $\operatorname{cp}(S_3)=1/2$、$\operatorname{cp}(D_8)=5/8$，得 $5/16$。

</div>

<div data-mb-solution="answer-grp-prob-01-s3-centralizers" data-mb-for="grp-prob-01-s3-centralizers">

**1.2。** 恒等元的中心化子是 $S_3$ 自身。置换与 $(12)$ 交换当且仅当它共轭 $(12)$ 后仍得到 $(12)$，即保持 $\{1,2\}$，故中心化子是 $\{e,(12)\}$。若与 $(123)$ 交换，一旦确定它在 $1$ 处的取值，交换关系就依次确定在 $2,3$ 处的取值。有三种可能，恰由 $(123)$ 的三个幂实现，所以中心化子为 $\langle(123)\rangle$。其余同类型元素的中心化子由共轭给出。因此可交换有序对数为 $6+3\cdot2+2\cdot3=18$，概率为 $18/36=1/2$。

</div>

<div data-mb-solution="answer-grp-prob-01-quaternions" data-mb-for="grp-prob-01-quaternions">

**1.3。** $\pm1$ 与全部元素交换。$\pm i,\pm j,\pm k$ 各自与另外一种字母反交换，所以都不在中心，中心恰为 $\{\pm1\}$。与 $i$ 交换的还有 $\pm i$，而 $\pm j,\pm k$ 与 $i$ 反交换，因此 $C_{Q_8}(i)=\{\pm1,\pm i\}$。中心指数为 $8/2=4$，由定理 1.4 的等号情形，交换概率为 $5/8$。

</div>

<div data-mb-solution="answer-grp-prob-01-dihedral-five" data-mb-for="grp-prob-01-dihedral-five">

**1.4。** 旋转类为 $\{e\},\{r,r^4\},\{r^2,r^3\}$。共轭一个反射 $r^js$ 以旋转 $r$，给出 $r^{j+2}s$。因为 $2$ 在模 $5$ 下生成整个加法群，所有五个反射组成一类。故共有四类，交换概率为 $4/10=2/5$。

</div>

<div data-mb-solution="answer-grp-prob-01-index-six" data-mb-for="grp-prob-01-index-six">

**1.5。** 此时中心比例为 $1/6$，定理 1.4 证明中的中间界给
$$
\operatorname{cp}(G)\le(1+1/6)/2=7/12.
$$
$S_3$ 的中心只有恒等元（换位和三循环的中心化子都小于全群），所以正好符合指数条件。但它的交换概率是 $1/2$。这里用 $|G|/2=3$ 统一估计非中心元素的中心化子大小，三个换位的中心化子实际上各只有两个元素。因此有序对上界多算三对，归一化多出的比例是 $3/36=1/12$。

</div>

## 第二章

[返回第二章习题](02_frattini_quotient_and_random_generators.md#习题)

<div data-mb-solution="answer-grp-prob-02-cyclic" data-mb-for="grp-prob-02-cyclic">

**2.1。** 设 $t$ 生成 $C_{p^r}$。因为循环群交换，式 (2.1) 给 $\Phi(P)=\langle t^p\rangle$，商为 $C_p$，故 $d=1$。若 $m\ge1$，式 (2.2) 给生成概率 $1-p^{-m}$。若 $m=0$，由 $m<d$ 知生成概率为零，同样等于 $1-p^{-m}$。直接看，$\langle t^p\rangle$ 是唯一极大子群，占全群的 $1/p$。恰当且仅当 $m$ 个元素都落在这个子群里时生成失败，失败概率为 $p^{-m}$。

</div>

<div data-mb-solution="answer-grp-prob-02-three-dihedral" data-mb-for="grp-prob-02-three-dihedral">

**2.2。** $D_8$ 的 $d=2$、$p=2$。取 $m=3$，式 (2.2) 给 $(1-1/8)(1-1/4)=21/32$。因为共有 $8^3=512$ 个有序三元组，生成元组数是 $512\cdot21/32=336$。

</div>

<div data-mb-solution="answer-grp-prob-02-abelian-eight" data-mb-for="grp-prob-02-abelian-eight">

**2.3。** 两个群都交换，因此 Frattini 子群都是平方生成的子群。对 $C_8=\langle t\rangle$，它是 $\langle t^2\rangle$，商为 $C_2$。取两个元素，生成概率是 $1-2^{-2}=3/4$。对 $C_4\times C_2$，平方子群是第一因子的平方子群与第二因子的平凡子群的积，商是 $C_2\times C_2$。生成概率为 $(1-1/4)(1-1/2)=3/8$。群阶虽同，商的维数不同。

</div>

<div data-mb-solution="answer-grp-prob-02-rank-two-three" data-mb-for="grp-prob-02-rank-two-three">

**2.4。** 两行都是 $\mathbb F_3^3$ 中的向量。第一行必须非零，有 $27-1=26$ 种选法。第二行不能落在第一行张成的三元素直线上，故有 $27-3=24$ 种选法。张成的有序三列有 $26\cdot24=624$ 种。所有三列共有 $3^6=729$ 种，所以概率为 $624/729=208/243$。

</div>

<div data-mb-solution="answer-grp-prob-02-lift-fibers" data-mb-for="grp-prob-02-lift-fibers">

**2.5。** 每个 $\bar x_i$ 的纤维是 $\Phi(P)$ 的一个陪集，有 $|\Phi(P)|$ 个元素。独立选出这 $m$ 个提升后就得到一个有序元组，恰有 $|\Phi(P)|^m$ 种。其像是给定的生成元组，所以每种提升由定理 2.3 都生成全群。在 $D_8$ 中 $\Phi(P)=\{e,r^2\}$，可从 $\{r,r^3\}$ 与 $\{s,sr^2\}$ 各选一个，共四个有序提升，都生成 $D_8$。

</div>
