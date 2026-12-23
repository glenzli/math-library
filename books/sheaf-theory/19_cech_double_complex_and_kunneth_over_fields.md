# 第十九章　对两套覆盖分别取差分，怎样得到乘积上同调

若一个概形已经用几张仿射图覆盖，另一个也如此，那么乘积可用成对的图覆盖。直接在这批图上做 Čech 复形会把两个指标混在一起；保持两个方向分别取差分，反而能看清截面和上同调如何张量。本章从一个双复形证明域上的 Künneth 公式，再在射影直线积上计算具体的非零群。

## 19.1　把两套仿射图保留为两个指标

设 $X,Y$ 是域 $k$ 上分离拟紧概形，$\mathcal F$、$\mathcal G$ 分别是两者上的拟凝聚层。记 $Z=X\times_kY$，$\mathcal H=\mathcal F\boxtimes\mathcal G=\operatorname{pr}_X^*\mathcal F\otimes_{\mathcal O_Z}\operatorname{pr}_Y^*\mathcal G$。取两套有限有序仿射覆盖 $\mathcal U=(U_i)$、$\mathcal V=(V_j)$。若 $I,J$ 是严格递增指标列，记 $U_I,V_J$ 为对应重交，$j_{IJ}:U_I\times V_J\hookrightarrow Z$ 为开嵌入。考虑层的双复形
$$
K^{p,q}=\bigoplus_{\substack{|I|=p+1\\|J|=q+1}}
(j_{IJ})_*(\mathcal H|_{U_I\times V_J}),\qquad
d_{\mathrm{tot}}=\delta_{\mathcal U}+(-1)^p\delta_{\mathcal V}.
\tag{19.1}
$$
两个差分各自按删去指标的交错和取限制；两方向限制彼此交换，故加上这个符号后总微分的平方为零。诸和有限，该式没有无穷直和与直积的选择问题。

**引理 19.1（双覆盖分解）。** 层 $\mathcal H$ 到 $\operatorname{Tot} K^{\bullet,\bullet}$ 的增广（在次数零作各图限制）给一个全局截面无环分解。

**证明。** 固定 $J$，把横向增广到由开集 $X\times V_J$ 推前来的层。对位于 $U_i\times Y$ 的任意点，限制到包含该点且完全位于该开的邻域 $W$。在 $W$ 上给任一横向指标列再加上 $i$，所得开交集不改变，因 $W$ 已在 $U_i\times Y$ 内。因此可用通常的 Čech 收缩：将 $i$ 插在指标首端，按置换取符号、重复指标取零。展开收缩与差分的和，删去新增的 $i$ 给恒等，删去其他指标的项互相抵消。于是横向增广在这样的邻域上正合，故在每个茎上正合。横向上同调只留 $p=0$ 的 $(X\times V_J)$ 上的推前层，在竖直方向这又是覆盖 $(X\times V_j)$ 的普通增广 Čech 分解，同样逐茎正合。应用第九章的有限双复形过滤，现在只剩一个列，便知总复形是 $\mathcal H$ 的分解。

再证每项无环。固定仿射积 $W'=U_I\times V_J$。它向分离的 $Z$ 的开嵌入，把 $Z$ 中任一仿射开 $L$ 的交 $L\cap W'$ 送成仿射开（仿射交集性质）。其推前是拟凝聚层：在 $L$ 上，若进一步限制到主开 $D(f)$，对应 $L\cap W'$ 中由同一个函数给出的主开，截面恰是原截面模的局部化。用 $Z$ 的有限仿射覆盖计算这推前层的上同调，所得 Čech 复形就是把同一覆盖限制到 $W'$ 后计算 $\mathcal H|_{W'}$ 的复形。因 $W'$ 仿射，后者正阶上同调为零。每项是有限个这种推前的直和，故整个 (19.1) 是全局截面无环分解。$\square$

在仿射积上，外张量层的截面是各因子截面的 $k$-张量积。这可由仿射模公式直接核对：若两图的环是 $S,T$ 而层来自模 $M,N$，则拉回模分别是 $M\otimes_k T$、$S\otimes_k N$，二者在 $S\otimes_k T$ 上张量后就是 $M\otimes_k N$。故取全局截面后的总复形等于
$$
\operatorname{Tot}\!\left(C^\bullet(\mathcal U,\mathcal F)\otimes_k
 C^\bullet(\mathcal V,\mathcal G)\right).
$$

## 19.2　在域上，复形的张量只留下两边上同调

**定理 19.2（拟凝聚层的 Künneth 公式）。** 在上述假设下，外张量积给自然同构
$$
\bigoplus_{p+q=n}H^p(X,\mathcal F)\otimes_k H^q(Y,\mathcal G)
  \xrightarrow{\ \sim\ } H^n(Z,\mathcal F\boxtimes\mathcal G).
\tag{19.2}
$$

**证明。** 向量空间的短正合列可分裂。从任一有界向量空间复形 $C^\bullet$ 的每个次数取两个补空间，一个补边界于循环中，一个补循环于整个次数中。第一个补空间表示上同调，第二个在微分下同构于下一次数的边界。因此原复形分成零微分的上同调代表及若干对「补空间 $\xrightarrow{\sim}$ 下一阶边界」的可收缩复形。一个可收缩复形 $Q$ 带有 $dh+hd=1$，张量另一复形 $D$ 时用 $h\otimes1$ 收缩；在 $Q$ 方向降一阶使与 $D$ 的两个带符号交叉项抵消。若可收缩的项在第二个因子，收缩在第一个因子次数 $p$ 上加符号 $(-1)^p$ 即可。故张量总复形的上同调只剩两边上同调代表的张量。

虽然所取补空间不唯一，最终的映射由余循环的张量决定，换代表只改变总复形的边界，因此不依赖任何补空间。与引理 19.1 识别的正是 (19.2) 的自然外积。有限仿射覆盖可用公共细化比较，两方向限制与外积相容，所以结果也不依赖覆盖。$\square$

域的作用在这里是有实质的：它使向量空间复形可按这个方式分裂。不能在一般底环上拿同一论证省略张量所产生的挠项（练习 19.5）。另一个比较两套 Čech 复形的证明见 [Stacks Project, Tag 0BEC](https://stacks.math.columbia.edu/tag/0BEC)。

## 19.3　在两条射影直线的积上读出二阶类

在 $X=Y=\mathbf P^1_k$ 上记 $\mathcal O(a,b)=\mathcal O(a)\boxtimes\mathcal O(b)$。两边都只可能有零次和一次群；第十章用两图 Laurent 分解给
$$
h^0(\mathcal O(a))=\max(a+1,0),\qquad h^1(\mathcal O(a))=\max(-a-1,0).
$$
所以一阶群来自两种组合 $H^0\otimes H^1$ 和 $H^1\otimes H^0$，二阶群只来自 $H^1\otimes H^1$。例如 $\mathcal O(-2,-2)$ 的零阶和一阶均为零，二阶是一维；在两张图的双复形上，它由两个 $x^{-1}$ 型缺项的张量代表（分别用两因子的坐标 $x,y$，即 $x^{-1}\otimes y^{-1}$）。这个代表不能只从某一方向的零次截面得到。另一方面，$\mathcal O(2,-3)$ 的二阶为零，一阶有 $3\cdot2=6$ 维，只来自第一因子的零阶和第二因子的一阶。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 设复形 $Q$ 有降阶收缩 $h$，满足 $d_Qh+hd_Q=1$。对总微分 $d(q\otimes u)=d_Qq\otimes u+(-1)^{|q|}q\otimes d_Du$，直接核对 $h\otimes1$ 给收缩。若可收缩的是第二个因子 $D$，写出正确的符号并验证。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 对 $\mathbf P^1_k\times\mathbf P^1_k$ 的 $\mathcal O(-3,1)$ 和 $\mathcal O(-2,-3)$，分别求所有上同调群的维数。对后者，再给出一组由 Laurent 缺项张量得到的二阶基。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 设 $C,D$ 是两条各有两张仿射图的分离曲线，分别取交集上的函数 $p,q$，二者均不在两张图截面像之和内。用两方向各两图的双 Čech 复形直接证明 $p\otimes q$ 给 $H^2(C\times_k D,\mathcal O)$ 的非零类，不要仅从维数猜测。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 对任意整数 $a,b$，从 Künneth 公式推出 $\chi(\mathcal O(a,b))=(a+1)(b+1)$。比较 $\mathcal O(2,-3)$ 与 $\mathcal O(-2,-2)$ 的非零上同调分别出在哪一阶，说明只看 Euler 示性数何以会漏掉次数。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 令 $A=k[t]$，$C^0=C^1=A$、微分乘 $t$。算 $\operatorname{Tot}(C^\bullet\otimes_A C^\bullet)$ 的上同调。指出若把域上公式直接搬到 $A$，会遗漏哪个群。应实际写出两个总微分以检查符号。

</div>
