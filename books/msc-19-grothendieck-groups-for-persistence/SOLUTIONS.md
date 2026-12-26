# 习题解答

## 第一章　分裂群、正合群和秩表

<div data-mb-solution="gkp-01-rank-inversion-answer" data-mb-for="gkp-01-rank-inversion">

**1.1。** 在秩表的两个方向逐次作差得到
$$
\begin{aligned}
 \mu(0,0)&=1-1=0, & \mu(0,1)&=1-0=1, & \mu(0,2)&=0,\\
 \mu(1,1)&=2-1-1+0=0, & \mu(1,2)&=1-0=1, & \mu(2,2)&=1-1=0.
\end{aligned}
$$
故分裂类为 $[I[0,1]]+[I[1,2]]$，正合类为 $[S_0]+2[S_1]+[S_2]$，对应维数向量 $(1,2,1)$。也可从两个区间看出，前后箭头各保留一维，却是不同的那一维，所以复合秩为零。

</div>

<div data-mb-solution="gkp-01-kernel-coordinates-answer" data-mb-for="gkp-01-kernel-coordinates">

**1.2。** 代入定义：
$$
 D_{0,2}-D_{0,1}-D_{1,2}
 =[I[0,2]]+[S_1]-[I[0,1]]-[I[1,2]]=D .
$$
因此 $q(D)=0$。在 $r(0,2)$ 坐标，只有第一条区间 $I[0,2]$ 同时覆盖两个端点，故该坐标在 $D$ 上为 $1$，即 $D\ne0$。这不是靠在某个时刻增减维数得到的差别。

</div>

<div data-mb-solution="gkp-01-five-classes-answer" data-mb-for="gkp-01-five-classes">

**1.3。** 两个相邻秩只能是 $0$ 或 $1$，其中一个为零便迫使复合秩为零；两个都为 $1$ 时，复合秩可能为零，也可能为一。三元组 $(r(0,1),r(1,2),r(0,2))$ 的全部可能值及实现为：

- $(0,0,0)$：$S_0\oplus S_1^{\oplus2}\oplus S_2$。
- $(1,0,0)$：$I[0,1]\oplus S_1\oplus S_2$。
- $(0,1,0)$：$S_0\oplus S_1\oplus I[1,2]$。
- $(1,1,0)$：$I[0,1]\oplus I[1,2]$。
- $(1,1,1)$：$I[0,2]\oplus S_1$。

对角秩已经给定，上列穷尽了其余坐标。由引理 1.1，秩表不同必不相同，且同一秩表不可能再生出别的同构类。

</div>

<div data-mb-solution="gkp-01-off-diagonal-tests-answer" data-mb-for="gkp-01-off-diagonal-tests">

**1.4。** 对角秩就是逐点维数，对短正合列可加。故只需对掉对角项后的 $G(V)=\sum_{i<j}c_{ij}r_V(i,j)$ 验证必要性。若 $G$ 对短正合列可加，则它在每个单点模上为零，由定理 1.2，它在全部 $K_0$ 上为零。具体到每个区间，
$$
 0=G(I[a,b])=\sum_{a\le i<j\le b}c_{ij}.
$$
记右端为 $g(a,b)$，在 $a>b$ 时也令它是空和零。对于 $a<b$，在两端逐一作差，
$$
 c_{ab}=g(a,b)-g(a+1,b)-g(a,b-1)+g(a+1,b-1)=0 .
$$
因此不存在利用多个非对角秩相互抵消、从而对所有短正合列可加的另一组系数。

</div>

<div data-mb-solution="gkp-01-restrict-time-answer" data-mb-for="gkp-01-restrict-time">

**1.5。** $[a,b]$ 内的保留时刻在新编号中是一个连续的集合；若为空，则区间类映为零，否则映为由首末新编号确定的区间类。正合群只取保留的坐标，原 $[S_i]$ 或映到一个新的单点类，或映为零。区间类先换成所有原单点类再去掉未保留的，等同于先限制区间再换成各新单点类，所以两条路线交换。

例中 $I[0,3]$ 保留 $0,2$，$I[1,2]$ 只保留 $2$，$S_4$ 只保留 $4$。用撇号标新编号，分裂类为 $[I'[0,1]]+2[S'_1]+[S'_2]$，正合类为 $[S'_0]+3[S'_1]+[S'_2]$。

</div>

## 第二章　连接秩和 Euler 缺项

<div data-mb-solution="gkp-02-adjacent-intervals-answer" data-mb-for="gkp-02-adjacent-intervals">

**2.1。** 包含在 $c,\ldots,b$ 为恒等，在其他处为零；商映射在 $a,\ldots,c-1$ 为恒等，在其他处为零。两者与区间箭头交换，且逐点正合。在整个区间内部，中间项的秩为一。若 $i,j$ 在切点同侧，左右两项正好有一项给相同的秩；若 $a\le i<c\le j\le b$，左右两项均秩为零，所以缺项为一。区间外三秩都为零。

在跨切点的情形，$\ker C_{i,j}=C_i=k$，$\operatorname{coker} A_{i,j}=A_j=k$，把 $C_i$ 的单位向量提升成 $B_i$ 的单位向量，沿中间箭头送到 $B_j$ 的单位向量，也就是 $A_j$ 的单位向量。因此连接映射为恒等。

</div>

<div data-mb-solution="gkp-02-nonadjacent-defect-answer" data-mb-for="gkp-02-nonadjacent-defect">

**2.2。** $B_1\to B_2$ 把 $x$ 送到长区间的单位向量而把 $y$ 送到零，故在 $k(x+y)$ 上给出到 $B_2$ 的同构，这使指定的嵌入成为持久模的态射。商在时刻 $0,1$ 均一维，$x$ 在 $B_1/k(x+y)$ 中非零，因此商的第一步箭头为同构；最后空间为零，商是 $I[0,1]$。

对 $0\to1$，三个秩 $r_A,r_B,r_C$ 分别为 $0,1,1$；对 $1\to2$ 为 $1,1,0$，两步均无缺项。对 $0\to2$ 为 $0,1,0$，缺项等于一。因此这里的列不分裂，且只核对相邻箭头检测不到这一点。

</div>

<div data-mb-solution="gkp-02-opposite-sign-answer" data-mb-for="gkp-02-opposite-sign">

**2.3。** 两映射是标准包含和商，第一条单射、第二条满射，且中间处的像等于核，所以各次同调均为零。在 $K_0^\oplus$ 中，交错类为 $[S_0]-[I[0,1]]+[S_1]=-D_{0,1}$；在 $K_0$ 中为零。跨步 $0\to1$ 只有次数 $1$ 的长区间给秩一，而该次数的符号为负，总缺项为 $-1$。短正合列自己的秩缺项为正，这里的负号来自链次数，二者没有矛盾。

</div>

<div data-mb-solution="gkp-02-sufficient-not-necessary-answer" data-mb-for="gkp-02-sufficient-not-necessary">

**2.4。** 若 $A$ 的相邻箭头都满射，则它们的所有复合满射，每个连接映射的目标余核为零。若 $C$ 的相邻箭头都单射，则所有复合单射，每个连接映射的源核为零。在任一情形，定理 2.2 都给分裂。反例取 $A=S_1$、$C=S_0$、$B=S_1\oplus S_0$，用标准的包含和投影。此列显然分裂，但 $A_0\to A_1$ 是 $0\to k$ 而非满射，$C_0\to C_1$ 是 $k\to0$ 而非单射。

</div>

<div data-mb-solution="gkp-02-three-components-answer" data-mb-for="gkp-02-three-components">

**2.5。** 共有 $D_0=I[0,2]^{\oplus3}$，$D_1=I[1,2]\oplus I[2,2]$。在最后时刻，边界 $v-u,w-v$ 线性独立；例如先看 $u$ 坐标和 $w$ 坐标，便迫使两系数均为零。故 $H_1=0$。改用顶点基 $u,v-u,w-v$，后两向量先后在时刻 $1,2$ 成为边界，得到 $H_0=I[0,2]\oplus I[0,1]\oplus S_0$。

跨过 $0\to1$ 时，链的秩交错和为 $3-0=3$，同调的秩为 $2$，相差一。跨过 $1\to2$ 时，链的秩交错和为 $3-1=2$，同调的秩为 $1$，相差一。跨过 $0\to2$ 时，链的秩交错和为 $3-0=3$，同调的秩为 $1$，相差二。后者同时见到两次合并，而两个相邻缺项各只见到一次；对角处的差则全是零。

</div>
