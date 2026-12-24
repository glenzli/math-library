# 第三十一章　两条一阶扩张拼起来，为什么只有一个方向非零

在秩一正则中心块，两个简单模互有一条非平凡的一阶扩张。把两条短正合列接起来得二阶扩张，但先接哪条会改变结果。这里把上一章的两条箭头接成两份投射消解，逐项算出高阶扩张，再把一条拼接的正合列送回消解核对其系数；这样连乘积也能算，而不只是列出每个空间的维数。

## 31.1　一个简单模要两步，另一个只要一步

使用[上一章](30_rank_one_category_o_quiver_and_morita_presentation.md)的记号 $P_\pm,L_\pm,i,a,q,\pi$，且 $b=iq$。

**命题 31.1（两份投射消解）。** 可用的投射消解为
$$
0\to P_+\xrightarrow{a}P_-\xrightarrow{q}L_-\to0,
\qquad
0\to P_+\xrightarrow{a}P_-\xrightarrow{b}P_+
   \xrightarrow{\pi}L_+\to0.
\tag{31.1}
$$

**证明。** 第一条就是 (30.1) 的第二列。第二条中 $\operatorname{im}b=i(L_-)=\ker\pi$，因为 $q$ 满。又因 $i$ 单，$\ker b=\ker q=\operatorname{im}a$。$a$ 单且各 $P_\pm$ 都投射，故两条都符合消解要求。$\square$

对任何本块对象 $Y$，用 $\operatorname{Hom}(-,Y)$ 作用到 (31.1) 的投射项，首个投射项放余次数零，差映射为预复合。两份所得复形分别为
$$
\begin{array}{ll}
L_-:&\operatorname{Hom}(P_-,Y)\xrightarrow{a^\ast}\operatorname{Hom}(P_+,Y),\\
L_+:&\operatorname{Hom}(P_+,Y)\xrightarrow{b^\ast}
       \operatorname{Hom}(P_-,Y)\xrightarrow{a^\ast}\operatorname{Hom}(P_+,Y).
\end{array}
\tag{31.2}
$$
上同调就是 $\operatorname{Ext}^n_{\mathcal O_c}(L_\pm,Y)$。这里始终在 $\mathcal O_c$ 内取 Ext，不允许在中间换为全部包络代数模范畴。

**定理 31.2（简单模的扩张表）。** $\operatorname{Ext}^0$ 在两个简单模同号时一维、异号时为零。$\operatorname{Ext}^1$ 在异号时一维、同号时为零。$\operatorname{Ext}^2$ 仅在源和靶皆为 $L_+$ 时一维，其余为零。对任意两个块内对象，所有三阶及更高的 Ext 为零。

**证明。** 取 $Y=L_+$ 时，$\operatorname{Hom}(P_+,Y)$ 一维而 $\operatorname{Hom}(P_-,Y)=0$；取 $Y=L_-$ 时恰相反。这来自第十五章的两个权空间代表性质。故 (31.2) 中对简单靶的差映射全为零，逐次数抄下每个非零项便得表。对任意靶，(31.1) 使简单源的三阶及更高 Ext 为零。一般源 $X$ 有有限长度，选取简单商，写 $0\to X'\to X\to L\to0$。固定靶后，长正合列将 $\operatorname{Ext}^n(X,Y)$ 放在 $\operatorname{Ext}^n(L,Y)$ 与 $\operatorname{Ext}^n(X',Y)$ 之间。对 $n\ge3$ 两边由简单源计算及长度归纳为零，所以中间也为零。$\square$

注意用投射模作靶不自动消掉扩张。例如取靶 $P_+$，第二条复形的首差映射把 $\operatorname{id}_{P_+}$ 送到 $b$，是同构；第二差映射把 $b$ 送到 $ba=0$。因而 $\operatorname{Ext}^2(L_+,P_+)\cong\mathbb C$，这与首变量的投射性才迫使高阶 Ext 消失并不矛盾。

## 31.2　把真正拼接的扩张放回消解

定义 $\alpha\in\operatorname{Ext}^1(L_+,L_-)$ 为 (30.1) 第一列的类。定义 $\beta\in\operatorname{Ext}^1(L_-,L_+)$ 为把第二列沿 $\pi:P_+\to L_+$ 推送所得的类：设 $N=P_-/a i(L_-)$，该列为 $0\to L_+\to N\to L_-\to0$。上一章的关系和第十五章的计算说明两类非零。将 $\alpha$ 后接 $\beta$ 的 Yoneda 乘积记为 $\beta\alpha$，其代表是
$$
0\to L_+\longrightarrow N
   \xrightarrow{\overline b}P_+\xrightarrow{\pi}L_+\to0 ,
\tag{31.3}
$$
其中 $\overline b$ 由 $b$ 下降，因为 $b a=0$，且中间箭头是由 $N\to L_-$ 再接 $i$ 得到。

**命题 31.3（两个拼接的区别）。** $\beta\alpha$ 是 $\operatorname{Ext}^2(L_+,L_+)$ 的非零生成元，而 $\alpha\beta=0$。

**证明。** 将 (31.1) 的第二消解与 (31.3) 从右端逐箭头比较。在余次数零，$P_+\to P_+$ 取恒等；在余次数一，$P_-\to N$ 取商映射。它们确实交换，因为 $\overline b$ 复合这个商就是 $b$。把消解最左的 $P_+\xrightarrow a P_-$ 再接此商，像落入 $N$ 的核 $L_+$，诱导的箭头正是 $\pi:P_+\to L_+$，因 $N$ 中把 $a i(L_-)$ 商掉了。

这个逐级提升给 Yoneda 二阶类在 Hom 复形中的代表：任换次零提升，差落在前一核，由次零投射性可向左提升；将它从次一的改变量扣掉，剩下的是次一投射项到左端 $L_+$ 的态射。在次二限制后，这只改变一个 Hom 余边界。因此在本题只需检查 $\pi$ 的余循环类。由 (31.2)，次二位置一维且前一位置 $\operatorname{Hom}(P_-,L_+)=0$，故 $\pi$ 不为余边界。这证明 $\beta\alpha$ 非零。相反 $\alpha\beta$ 落在 $\operatorname{Ext}^2(L_-,L_-)=0$ 中，故为零。$\square$

上述运算还说明整个简单模 Ext 代数的五个齐次方向：两个度零恒等，两条度一箭头，一条度二回路。非零回路在 $L_+$；上一章端代数的非零回路在 $P_-$。两种回路作用在不同对象上，不能仅凭箭图相似就把顶点标记混同。本章算的是这个秩一块的 Ext 代数，不用一般的 Koszul 对偶定理。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 用上一章的箭图基，给 (31.1) 中的 $a,b$ 分别写出两个顶点上的矩阵。验证 $ba=0$，并逐顶点核对 $\ker b=\operatorname{im}a$。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 由 (31.2) 求所有 $\operatorname{Ext}^n(L_-,P_+)$ 和 $\operatorname{Ext}^n(L_+,P_+)$。对不为零的每项，指出所用的 Hom 生成元。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 把靶换成 $P_-$，再求两个简单源的所有 Ext。由结果及有限长度说明 $P_-$ 除了投射，还是本块的内射对象。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 设 $N=P_-/a i(L_-)$。给 $N$ 写出一份长度二的投射消解，说明中间的端同态如何写成 $ab$，再求 $\operatorname{Ext}^2(N,L_+)$ 与 $\operatorname{Ext}^1(N,L_-)$。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 用顶点、箭头和单条二次关系描述 $L_+\oplus L_-$ 的分次 Ext 代数。把它与上一章的 $E$ 按路径长度分次的代数相比较：是否要交换两个顶点才能给出保持箭头非零的同构？

</div>
