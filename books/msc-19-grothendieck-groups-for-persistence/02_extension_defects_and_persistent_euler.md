# 第二章　一条连接映射，能找回多少被普通 Euler 账抹掉的信息

在一张只有两个孤立顶点的图里添一条边，两个分支变成一个。原来的两个顶点还在，新添的边也在；直接套逐点 Euler 公式没有问题。但如果是数“从添边前活到添边后”的分支，数顶点减去数边就不能给出正确答案。原因出在哪条线性映射上？一个旧分支在商空间中消失后，它的代表有可能仍然留在中间空间，随后被认作边界的一部分。把这两个结果放在同一张交换图里，缺项就能用普通矩阵的秩算出来。

## 2.1 短正合列的连接秩

固定一条短正合列 $0\to A\xrightarrow{\iota}B\xrightarrow{\pi}C\to0$，其中三者都在同一有限时间链上。对 $i\le j$，记 $\alpha=A_{i,j}$、$\beta=B_{i,j}$、$\gamma=C_{i,j}$。对 $x\in\ker\gamma$，先在 $B_i$ 选提升 $y$，即 $\pi_i(y)=x$。因为 $\pi_j(\beta y)=0$，存在唯一 $z\in A_j$ 使 $\iota_j(z)=\beta y$。定义
$$
 \delta_{i,j}(x)=z+\alpha(A_i)\ \in\ A_j/\alpha(A_i).
$$
改用 $y+\iota_i(a)$ 只会给 $z$ 加上 $\alpha(a)$，故该陪集不变。加法和数乘可通过对提升作同样操作验证，于是 $\delta_{i,j}$ 是线性映射。

<a id="rank-defect-in-short-exact-sequences"></a>

**定理 2.1（秩加法的缺项）。** 对所有 $i\le j$，
$$
 r_B(i,j)=r_A(i,j)+r_C(i,j)+\operatorname{rank}\delta_{i,j}.
$$

**证明。** $\ker\beta$ 中的提升映入 $\ker\delta_{i,j}$。反过来，若 $x\in\ker\gamma$ 且 $\delta_{i,j}(x)=0$，取上述提升 $y$ 和对应 $z$。因 $z=\alpha(a)$ 对某个 $a\in A_i$ 成立，$y-\iota_i(a)$ 是一个在 $\beta$ 下为零的提升。因此 $\ker\beta\to\ker\delta_{i,j}$ 满射，且它的核正是 $\iota_i(\ker\alpha)$。取维数得
$$
 \dim\ker\beta=\dim\ker\alpha+\dim\ker\gamma-\operatorname{rank}\delta_{i,j}.
$$
再从 $\dim B_i=\dim A_i+\dim C_i$ 减去上式，得到结论。$\square$

缺项总是非负，且不超过 $\min(\dim\ker\gamma,\dim\operatorname{coker}\alpha)$。当 $i=j$，因为三条箭头都是恒等，缺项是零，回到普通逐点维数加法。最小的反例 $0\to S_1\to I[0,1]\to S_0\to0$ 在 $0\to1$ 上恰好缺 $1$：$S_0$ 的向量到达“死亡”时刻时，其提升仍在 $B$ 中，并成为 $S_1$ 的向量。

<a id="splitting-via-long-rank-tests"></a>

## 2.2 什么时候两边的条形码可以直接加

**定理 2.2（分裂的长箭头判据）。** 以下三条等价：短正合列分裂；对每个 $i\le j$，$\delta_{i,j}=0$；$B$ 的区间重数等于 $A$ 与 $C$ 的区间重数逐项相加。

**证明。** 分裂时，写 $B\simeq A\oplus C$，秩相加，由定理 2.1 得 $\delta_{i,j}=0$。若所有连接秩为零，则全部秩相加，再由引理 1.1 作两次差分可知重数逐项相加；反过来，重数相加也给出秩相加。

还须确认这些重数能保证原来的列分裂，而不只是中间项碰巧同构。将 $C$ 分解成区间之和，分别为每个区间的包含构造到 $B$ 中的提升。设该区间为 $I[a,b]$，取其出生向量 $x_a$ 在 $B_a$ 中的一个提升 $y_a$。若 $b<m$，则 $C_{a,b+1}x_a=0$；由 $\delta_{a,b+1}=0$，可给 $y_a$ 减去某个 $\iota_a(z)$，使修正后的向量被 $B_{a,b+1}$ 送到零。若 $b=m$ 则无需修正。在每个区间内时刻用该向量的像作为提升，区间外用零，得到与所有箭头交换的提升。将这些提升加起来成为 $\pi$ 的右逆。$\square$

此处长箭头不可删掉：只核对每一步就会把“前一条死去、后一条出生”误认成“一条始终没断”。练习 2.2 给出相邻箭头全无缺项但隔步箭头有缺项的三时刻例子。

<a id="euler-persistence-defect"></a>

## 2.3 链复形的 Euler 等式少了什么

设 $D_\bullet$ 是有限持久模组成的有界链复形，边界映射是持久模的态射。令 $Z_q=\ker d_q$、$B_q=\operatorname{im}d_{q+1}$、$H_q=Z_q/B_q$，均逐点构造；在有界范围外把对象补零。这里的 $B_q$ 指第 $q$ 次的边界模。两条短正合列是
$$
 0\to Z_q\to D_q\to B_{q-1}\to0,\qquad
 0\to B_q\to Z_q\to H_q\to0.
$$
用 $\delta^D_{q;i,j}$、$\delta^Z_{q;i,j}$ 分别表示这两条列对于 $i\le j$ 的连接映射。

**推论 2.3（持久 Euler 缺项）。** 在正合群 $K_0$ 中，$\sum_q(-1)^q[D_q]=\sum_q(-1)^q[H_q]$；固定 $i\le j$ 时，分裂群中两边之差的秩坐标为
$$
 \sum_q(-1)^q\big(r_{D_q}(i,j)-r_{H_q}(i,j)\big)
 =
 \sum_q(-1)^q\big(\operatorname{rank}\delta^D_{q;i,j}
              +\operatorname{rank}\delta^Z_{q;i,j}\big).
$$
分裂群中两边相等，当且仅当右端对所有 $i\le j$ 都为零。

**证明。** 两条短正合列在 $K_0$ 给出 $[D_q]=[H_q]+[B_q]+[B_{q-1}]$。作交错和后，两份边界项逐一抵消。对同样两条列使用定理 2.1，则 $r_{D_q}$ 等于 $r_{H_q}+r_{B_q}+r_{B_{q-1}}$ 再加两个连接秩。交错和依然消去边界项，却留下这两个缺项的交错和。最后，引理 1.1 的差分公式线性，可用于带整数系数的形式类；一个分裂类的秩表为零当且仅当它的全部区间坐标为零。$\square$

**例 2.4（两点接边的缺项）。** 在时刻 $0$ 放两个孤立顶点 $u,v$，在时刻 $1$ 添加从 $u$ 到 $v$ 的边。于是 $D_0=I[0,1]^{\oplus2}$，$D_1=S_1$，边界在时刻 $1$ 把边送到 $v-u$，且单射。$H_1=0$；$H_0$ 由贯穿两时刻的一个分支以及在时刻 $1$ 被并掉的一份生成，故为 $I[0,1]\oplus S_0$。这里也可直接用 $u,v-u$ 作为时刻 $0$ 的基，进入时刻 $1$ 的同调后第二个向量消失。

因此在 $K_0^\oplus$ 中，链与同调的交错类之差为
$$
 [I[0,1]]-[S_1]-[S_0]=D_{0,1}.
$$
这份缺项在两个对角维数坐标都看不见，而在 $0\to1$ 的秩坐标上是 $1$。在公式右边也能定位它：对列 $0\to B_0\to Z_0\to H_0\to0$，时刻 $0$ 的 $v-u$ 在同调里消失，提升却正好打到时刻 $1$ 的非零边界类。因此少算的一份不是边的数量，而是“早先存在，到后来才成为边界”的历史。

## 习题

<div data-mb-exercise="gkp-02-adjacent-intervals">

**2.1。** 对 $a<c\le b$，写出 $0\to I[c,b]\to I[a,b]\to I[a,c-1]\to0$ 的映射。求所有 $i\le j$ 的秩缺项，并在缺项非零的位置直接算连接映射。

</div>

<div data-mb-exercise="gkp-02-nonadjacent-defect">

**2.2。** 取 $A=I[1,2]$、$B=I[0,2]\oplus S_1$。在时刻 $1$ 的两个基向量记为 $x,y$，其中 $x$ 来自长区间。在时刻 $1$ 把 $A_1$ 嵌为 $k(x+y)$，在时刻 $2$ 把 $A_2$ 嵌为时刻 $2$ 的整个 $B_2$。证明商同构于 $I[0,1]$；逐项核对相邻箭头的秩加法，并算出隔步箭头的秩缺项。

</div>

<div data-mb-exercise="gkp-02-opposite-sign">

**2.3。** 把 $S_1\hookrightarrow I[0,1]\twoheadrightarrow S_0$ 作为次数 $2,1,0$ 的三项链复形。证明各次同调为零，计算其两个 Grothendieck 群中的 Euler 类，并解释为什么 $0\to1$ 的总 Euler 缺项为负。

</div>

<div data-mb-exercise="gkp-02-sufficient-not-necessary">

**2.4。** 对短正合列 $0\to A\to B\to C\to0$，证明若 $A$ 的每条相邻箭头都满射，或 $C$ 的每条相邻箭头都单射，则该列分裂。构造一个已分裂的两时刻例子，使这两个条件都不成立。

</div>

<div data-mb-exercise="gkp-02-three-components">

**2.5。** 时刻 $0$ 放三个孤立顶点 $u,v,w$，时刻 $1$ 添边 $uv$，时刻 $2$ 再添边 $vw$。求链模 $D_0,D_1$ 与同调模 $H_0,H_1$ 的条形码。计算 $0\to1$、$1\to2$、$0\to2$ 的 Euler 缺项，说明结果如何区分先后发生的两次合并。

</div>
