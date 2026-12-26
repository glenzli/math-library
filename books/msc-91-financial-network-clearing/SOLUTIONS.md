# 习题解答

## 第一章　比例清算的固定点

<div data-mb-solution="solution-clearing-pro-rata-three-creditors" data-mb-for="clearing-pro-rata-three-creditors">

**练习 1.1 解答。** 节点 $1$ 的总债务为六单位，三笔的份额为 $1/2,1/3,1/6$。它没有内部回款，所以付 $\min\{6,4\}=4$ 单位。节点 $2,3$ 无债务，故 $p=(4,0,0)$。三位债权人的实收按题目顺序是 $2,4/3,2/3$。节点 $1$ 的钱全用于偿债，节点 $2,3$ 的实收全成为剩余权益，故 $e=(0,2,4/3)$。

</div>

<div data-mb-solution="solution-clearing-iterates-both-directions" data-mb-for="clearing-iterates-both-directions">

**练习 1.2 解答。** 在盒子 $[0,1]^3$ 上，清算映射为 $F_x(p)=(1/2,p_1,p_2)$。下序列三步为

$$
(0,0,0)\ \longrightarrow\ (1/2,0,0)\ \longrightarrow\ (1/2,1/2,0)\
\longrightarrow\ (1/2,1/2,1/2).
$$

上序列三步为

$$
(1,1,1)\ \longrightarrow\ (1/2,1,1)\ \longrightarrow\ (1/2,1/2,1)\
\longrightarrow\ (1/2,1/2,1/2).
$$

第三步的上下界相同，故定理 1.1 使任何清算向量都等于 $(1/2,1/2,1/2)$。代入 $F_x$ 也直接得到该固定点。

</div>

<div data-mb-solution="solution-clearing-zero-debt-equity" data-mb-for="clearing-zero-debt-equity">

**练习 1.3 解答。** 节点 $1$ 不支付，节点 $2$ 无回款，只能从三单位网外资产中付三单位，故 $p=(0,3)$。节点 $1$ 有两单位原有资产加上三单位实收，全部保留，节点 $2$ 没有剩余。于是 $e=(5,0)$、$w=0$，式 (1.2) 两边均为 $5$。

</div>

<div data-mb-solution="solution-clearing-asset-monotonicity" data-mb-for="clearing-asset-monotonicity">

**练习 1.4 解答。** 对相同的可行 $p$，式 (1.1) 给出 $F_x(p)\le F_y(p)$。若两个迭代在某一步的状态满足 $u\le v$，下一步便满足 $F_x(u)\le F_x(v)\le F_y(v)$，第一处使用了支付向量的单调性。两条下迭代均从零开始，故每一步 $x$ 下的向量不超过 $y$ 下的向量。两条上迭代均从 $\bar p$ 开始，归纳完全相同。分别取极限得到两个所求关系。

</div>

<div data-mb-solution="solution-clearing-equity-invariance" data-mb-for="clearing-equity-invariance">

**练习 1.5 解答。** 由 $p^-\le p^+$ 与 $Q^\top$ 非负，得 $a_i(p^-)\le a_i(p^+)$。清算时 $e_i=(a_i-\bar p_i)_+$，所以 $e_i(p^-)\le e_i(p^+)$。网外实收是非负权和，也有 $w(p^-)\le w(p^+)$。式 (1.2) 让这些量的总和等于相同的 $\sum_i x_i$，因此所有分量的不等式都取等。任一清算向量介于两者之间，对它的权益和网外实收也用同一个单调性夹住，得到相同数值。

</div>

## 第二章　外部可达性与唯一性

<div data-mb-solution="solution-clearing-leakage-cycle-power" data-mb-for="clearing-leakage-cycle-power">

**练习 2.1 解答。** 三次转付后回到初始节点，唯一的三步路径乘积为 $1\cdot1\cdot(1/4)$，故 $Q^3=I_3/4$。于是可取 $m=3$、$\varepsilon=3/4$。当 $x=0$ 时，取 $u=(1,0,0)$、$v=0$，它们的一范数距离为一。更新后分别为 $(0,1,0)$ 与零，距离仍为一。这与三步压缩同时成立。

</div>

<div data-mb-solution="solution-clearing-cash-closed-cycle" data-mb-for="clearing-cash-closed-cycle">

**练习 2.2 解答。** 在可行盒子内，第二式为 $p_2=\min(1,p_1)=p_1$。代入第一式，$p_1=\min(1,c+p_1)$。若 $c>0$，任意 $p_1<1$ 都会使右端严格大于 $p_1$，故只可能有 $p_1=p_2=1$，直接代回成立。若 $c=0$，则每个 $(s,s)$、$0\le s\le1$ 都满足两式。

</div>

<div data-mb-solution="solution-clearing-passive-sink" data-mb-for="clearing-passive-sink">

**练习 2.3 解答。** 节点 $3$ 无债务，内部比例行全为零，所以 $d_3=1$。节点 $1,2$ 分别沿两步和一步到达 $3$，故条件成立。内部路径最多长两步，故 $Q^3=0$。清算时 $p_1=1/4$、$p_2=\min(1,1/4+p_1)=1/2$、$p_3=0$。前两家资产全用于支付，第三家收取 $1/2$ 并保留，故 $e=(0,0,1/2)$。本例的缺口表示内部转付到第三家即告终止。

</div>

<div data-mb-solution="solution-clearing-certified-iteration-rate" data-mb-for="clearing-certified-iteration-rate">

**练习 2.4 解答。** 由 $\bar p=(4,4)$，初始误差上界为八。经过 $b$ 个完整两步块，误差上界为 $8\cdot 2^{-b}$。要使它不超过 $1/16$，须 $2^b\ge128$，故最小整数 $b=7$，共十四步。从零算前四次分别得到 $(1,0),(1,1),(3/2,1),(3/2,3/2)$。实际解为 $(2,2)$，故第四步实际误差为一。

</div>

<div data-mb-solution="solution-clearing-one-closed-component" data-mb-for="clearing-one-closed-component">

**练习 2.5 解答。** 节点 $4$ 无内部回款，所以 $p_4=1/2$。节点 $3$ 收到 $p_4$，故 $p_3=\min(1,1/2+1/2)=1$。前两个节点组成零资产的闭环，有 $p_1=p_2=s$，$s$ 可在 $[0,1]$ 内任取。因此所有解为 $(s,s,1,1/2)$。节点 $3$ 直接有缺口一，节点 $4$ 可沿债务边到达 $3$。节点 $1,2$ 无法到达缺口。唯一的网外债务来自节点 $3$，网外实收恒为一。

</div>

## 第三章　违约集合与支付敏感度

<div data-mb-solution="solution-clearing-default-inverse-two" data-mb-for="clearing-default-inverse-two">

**练习 3.1 解答。** 当 $D=\{1,2\}$ 时

$$
M_D=\begin{pmatrix}1&-1/2\\-1/2&1\end{pmatrix}^{-1}
=\frac43\begin{pmatrix}1&1/2\\1/2&1\end{pmatrix}.
$$

乘以 $(1/2,1/2)^\top$ 得 $p=(1,1)$，两家都未付足。乘以变化向量 $(0,1/4)^\top$ 得增量 $(1/6,1/3)$。新候选 $(7/6,4/3)$ 仍两坐标都小于二，故违约集合确实不变，该增量有效。

</div>

<div data-mb-solution="solution-clearing-default-boundary" data-mb-for="clearing-default-boundary">

**练习 3.2 解答。** 第二家可用总额至多 $3/4+1=7/4<2$，一直违约。在两家均违约时，解等式得 $p_1=4a/3+1/2$、$p_2=2a/3+1$。第一家足额边界由 $p_1=2$ 计算，得 $a=9/8$。在 $a\ge 9/8$ 时，取 $p=(2,7/4)$，第一家可用总额 $a+7/8\ge2$，验证了这一段。起点 $a=3/4$ 给 $p=(3/2,3/2)$，终点 $a=3/2$ 给 $p=(2,7/4)$，所以实际增量为 $(1/2,1/4)$。若用起点公式一直外推，增量会是 $(1,1/2)$，第一家将超过总债务上限。

</div>

<div data-mb-solution="solution-clearing-affine-path-cash" data-mb-for="clearing-affine-path-cash">

**练习 3.3 解答。** 取三家全为违约节点，$Q^\top$ 只把第一坐标的一半传到第二、第二坐标的一半传到第三。三次乘积为零，故逆为 $I_3+Q^\top+(Q^\top)^2$。初始支付候选为 $(1/2,3/4,7/8)$，均低于二。外部资产增量 $(1/4,0,0)$ 经这三项分别贡献 $(1/4,0,0)$、$(0,1/8,0)$、$(0,0,1/16)$。相加得到增量 $(1/4,1/8,1/16)$，新候选为 $(3/4,7/8,15/16)$，也均低于二。故两次的违约集合确为全部节点。

</div>

<div data-mb-solution="solution-clearing-solvent-cash" data-mb-for="clearing-solvent-cash">

**练习 3.4 解答。** 对任意 $t\ge0$，第一家的网外资产本身已至少为二，所以 $p_1=2$。第二家没有网外资产，只收第一家支付的一半，故 $p_2=1$，严格违约集合为 $\{2\}$。第一家另从第二家收到半单位，剩余权益为 $2+t+1/2-2=1/2+t$。第二家没有剩余，网外实收始终为 $3/2$。因此资产增量 $t$ 全部进入第一家的剩余权益。

</div>

<div data-mb-solution="solution-clearing-lipschitz-check" data-mb-for="clearing-lipschitz-check">

**练习 3.5 解答。** 此时

$$
(I_2-Q^\top)^{-1}
=\begin{pmatrix}1&-1/2\\-1&1\end{pmatrix}^{-1}
=\begin{pmatrix}2&1\\2&2\end{pmatrix}.
$$

初始 $p=(2,2)$。若只加 $1/2$，两个未饱和方程给 $p_1=3/2+p_2/2$、$p_2=p_1$，解为 $(3,3)$，仍低于上限。实际增量为 $(1,1)$，等于用上述矩阵乘 $(1/2,0)^\top$ 的上界。若只加二单位，得到 $x=(3,0)$。候选 $(4,4)$ 代回的可用金额为 $(5,4)$，故它是清算向量。实际增量 $(2,2)$ 小于矩阵乘 $(2,0)^\top$ 所给的 $(4,4)$ 上界。

</div>
