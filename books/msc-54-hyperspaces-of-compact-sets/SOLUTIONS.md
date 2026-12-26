# 习题解答

## 第一章

<div data-mb-solution="hcs01-singleton-answer" data-mb-for="hcs01-singleton">

**解答 1.1。** 两向距离分别是 $d(2,\{7\})=5$、$d(7,\{2\})=5$，故 $d_H(A,B)=5$。距离函数为 $|x-2|$ 与 $|x-7|$，由实数三角不等式，二者差的绝对值至多为 $|7-2|=5$。例如在 $x=2$，二者分别为 $0,5$，达到上界。

</div>

<div data-mb-solution="hcs01-two-directions-answer" data-mb-for="hcs01-two-directions">

**解答 1.2。** 对 $A$ 中的 $0,2$，到 $B$ 的最近距离都为 $1$，故 $e(A,B)=1$。对 $B$ 中的 $1,4$，到 $A$ 分别为 $1,2$，故 $e(B,A)=2$。于是 $d_H(A,B)=2$，较大误差由 $B$ 中的点 $4$ 实现。

</div>

<div data-mb-solution="hcs01-interval-grid-answer" data-mb-for="hcs01-interval-grid">

**解答 1.3。** 因为 $A_n\subset[0,1]$，$e(A_n,[0,1])=0$。给定相邻分点 $k/n,(k+1)/n$，在它们之间，离这两点较小的距离不超过区间长的一半。因此每个 $x\in[0,1]$ 有 $d(x,A_n)\le1/(2n)$。在 $x=(k+1/2)/n$ 时，到两端的距离均为 $1/(2n)$，区间外的其他分点更远，所以相等。于是另一方向的最大误差为 $1/(2n)$，每段的中点都取等号。

</div>

<div data-mb-solution="hcs01-upper-lower-separate-answer" data-mb-for="hcs01-upper-lower-separate">

**解答 1.4。** $B_n$ 包含 $0$，所以任意含 $0$ 的开集都被它碰到，所有针对 $\{0\}$ 的下型条件都通过。然而对 $U=(-1/2,1/2)$，每个 $B_n$ 都因点 $n$ 而不在 $U^+$ 中。两向距离为 $e(\{0\},B_n)=0$ 和 $e(B_n,\{0\})=n$，故 $d_H(B_n,\{0\})=n$。

$C_n$ 则包含于任何覆盖 $\{0,1\}$ 的开集，所以所有针对目标集的上型条件都通过。但它不碰到 $(1/2,3/2)$，故下型条件可以将它排除。此时 $e(C_n,\{0,1\})=0$，反向距离由点 $1$ 给出，值为 $1$。

</div>

<div data-mb-solution="hcs01-union-lipschitz-answer" data-mb-for="hcs01-union-lipschitz">

**解答 1.5。** 令 $M=\max\{d_H(A,A'),d_H(B,B')\}$。对每个 $x$，由距离函数公式，$d(x,A)$ 与 $d(x,A')$ 之差的绝对值至多 $M$，对 $B,B'$ 亦然。若两组数分别逐项相差至多 $M$，那么一组的较小值至多比另一组的较小值大 $M$，交换两组也成立。因为到并集的距离是到两集距离的最小值，所以
$|d(x,A\cup B)-d(x,A'\cup B')|\le M$。取 $x$ 的上确界，再用命题 1.2，就得到所求不等式。

</div>

## 第二章

<div data-mb-solution="hcs02-diameter-answer" data-mb-for="hcs02-diameter">

**解答 2.1。** 记 $D=d_H(A,B)$。对 $a_1,a_2\in A$，各选 $b_i\in B$ 使 $d(a_i,b_i)=d(a_i,B)\le D$。三角不等式给

$$
 d(a_1,a_2)\le d(a_1,b_1)+d(b_1,b_2)+d(b_2,a_2)
 \le 2D+\operatorname{diam}B .
$$

对 $a_1,a_2$ 取上确界，得到 $\operatorname{diam}A\le2D+\operatorname{diam}B$。交换集合得到相反方向的不等式。在实线上取 $A=\{0,1\}$、$B=\{-r,1+r\}$，其中 $r>0$。两个方向的最近距离都为 $r$，故 $D=r$；两个直径为 $1,1+2r$，恰达到等号。

</div>

<div data-mb-solution="hcs02-nested-intervals-answer" data-mb-for="hcs02-nested-intervals">

**解答 2.2。** 若点 $x$ 总在 $[0,1/n]$ 中，则 $x=0$，点 $2$ 一直保留，所以交集 $A=\{0,2\}$。$e(A,A_n)=0$。对 $x\in[0,1/n]$，由于 $x\le1$，它到 $0$ 不远于到 $2$，故 $d(x,A)=x$。在 $x=1/n$ 处得到最大值 $1/n$。于是 $d_H(A_n,A)=e(A_n,A)=1/n$，由逼近集到极限集这一方向决定。

</div>

<div data-mb-solution="hcs02-noncompact-ambient-answer" data-mb-for="hcs02-noncompact-ambient">

**解答 2.3。** 取 $A_n=\{n\}$。距离 $d_H(A_m,A_n)=|m-n|$，所以任意两个不同项距离至少为 $1$，没有 Cauchy 子列，也没有收敛子列。

一般地，$x\mapsto\{x\}$ 把 $X$ 等距识别到 $\mathcal K(X)$ 中的单点集族。由解答 2.1，直径是关于 $d_H$ 的连续函数。非空紧集的直径为零当且仅当它只有一点，所以单点集族是直径函数的零集，在 $\mathcal K(X)$ 中闭。如果后者紧致，单点集族也紧致，故 $X$ 紧致。

</div>

<div data-mb-solution="hcs02-intersection-counterexample-answer" data-mb-for="hcs02-intersection-counterexample">

**解答 2.4。** 令 $A=B=\{0,1\}$。恒定的 $A_n=A$ 距离为零。对 $B_n=\{0,1+1/n\}$，与 $B$ 共有点 $0$，两向距离由另外两个点的偏差给出，都是 $1/n$，所以 $d_H(B_n,B)=1/n$。这两列都收敛到 $A=B$，而 $A_n\cap B_n=\{0\}$ 与 $A\cap B=\{0,1\}$ 相距 $1$。

改用 $B_n'=\{1/(2n),1+1/(2n)\}$，它仍在 $[0,2]$ 中，且与 $B$ 的距离至多 $1/(2n)$。它的两点都不等于 $0,1$，故 $B_n'\cap A_n$ 总为空，极限的交却是 $\{0,1\}$。

</div>

<div data-mb-solution="hcs02-map-induced-answer" data-mb-for="hcs02-map-induced">

**解答 2.5。** Lipschitz 映射连续，所以保持非空性和紧致性。给定 $a\in A$，取 $b\in B$ 使 $d_X(a,b)=d_X(a,B)$。则
$d_Y(f(a),f(B))\le d_Y(f(a),f(b))\le Ld_X(a,B)$。取最大值得 $e(f(A),f(B))\le Le(A,B)$，交换集合得到另一方向，取较大者即得不等式。

在 $[0,1]$ 中，$|s^2-t^2|=|s-t|(s+t)\le2|s-t|$，而 $f([0,1])=[0,1]$。解答 1.3 给出距离 $d_H(f(A_n),[0,1])\le2/(2n)=1/n$，故平方后的分点集也趋于整个区间。直接观察网格还可给出精确值：最大的相邻间距发生在末两点，等于 $1-(1-1/n)^2$，所以最大误差是它的一半。

</div>
