# 习题解答

## 作答方法与结果

<div data-mb-solution="mixed-choice-execution-two-types-answer" data-mb-for="mixed-choice-execution-two-types">

**1.1** 第一题型的方法一比例为 $s_1=3/4$，联合比例 $q_1=(3/4)(4/5)=3/5$，总正确比例还要计入方法二的 $(1/4)(1/10)=1/40$，故 $f_1=5/8$。第二题型的方法二比例 $s_2=4/5$、联合比例 $q_2=(4/5)(3/4)=3/5$，总正确比例加上方法一的 $(1/5)(1/2)=1/10$，因此 $f_2=7/10$。两个题型恰有相同联合比例，其他比例却不同。

</div>

<div data-mb-solution="mixed-choice-unidentified-factor-answer" data-mb-for="mixed-choice-unidentified-factor">

**1.2** 令 $s=\Pr(M\in S_i\mid T=i)$、$r=\Pr(F=1\mid T=i,M\in S_i)$。因不合适方法没有正确答案，$sr=3/5$。又 $0\le s,r\le1$，所以必有 $s\in[3/5,1]$、$r=3/(5s)$。反过来任一这样的 $(s,r)$ 都可取合适且正确比例 $sr$、合适但未正确比例 $s(1-r)$、不合适且未正确比例 $1-s$，它们非负且相加为一，得到相同总正确率。故两者无法由一个总数唯一确定。

</div>

<div data-mb-solution="mixed-choice-marginal-sharp-tables-answer" data-mb-for="mixed-choice-marginal-sharp-tables">

**1.3** 由命题 1.2，
$$
1/2\le q\le 7/10,\qquad 5/7\le q/s\le1.
$$
按「两者都满足、仅方法满足、仅答案满足、两者皆不满足」的顺序，下界四格为 $(1/2,1/5,3/10,0)$，上界四格为 $(7/10,0,1/10,1/5)$。它们每格非负、和为一，两个边际皆为指定值，因此上下界真的可以达到。

</div>

<div data-mb-solution="mixed-choice-multiple-valid-routes-answer" data-mb-for="mixed-choice-multiple-valid-routes">

**1.4** 合适方法比例为 $s=1/4+1/4=1/2$，联合比例为 $(1/4)\cdot1+(1/4)(1/2)=3/8$，故合适方法下的条件正确率 $q/s=3/4$。总正确率还要加上 $(1/2)(1/4)=1/8$，所以 $f=1/2$。若评分错误地只接受方法一，记录的 $s'=q'=1/4$，原本可以合适地完成一部分作答的方法二被排除了，且最后答案总正确率本身并没有因此改变。

</div>

<div data-mb-solution="mixed-choice-guided-context-nonidentification-answer" data-mb-for="mixed-choice-guided-context-nonidentification">

**1.5** 混排任务可取 $(s,r)=(1/2,4/5)$，也可取 $(4/5,1/2)$；两对都满足 $sr=2/5$。在这两种世界中，均可同时设置提示任务正确率为 $4/5$：提示任务本来就是另一种条件，不要求混排中条件概率与它相等。所以观测到的两个总数不能排除其中任何一种。若要比较选法，应保留混排任务中的选法记录，而不是把提示任务结果直接当混排任务的未知条件正确率。

</div>

## 练习排列与相邻题型

<div data-mb-solution="mixed-interleave-three-types-extremes-answer" data-mb-for="mixed-interleave-three-types-extremes">

**2.1** $N=8,K=3,B=4$，定理 2.1 给最小值二、最大值 $\min(7,8)=7$。排列 $AAAABBBC$ 只有 A 接 B、B 接 C 时切换，恰两次。排列 $ABABABAC$ 有四道 A、三道 B、一道 C，所有七个相邻对都不同，恰达到上界。

</div>

<div data-mb-solution="mixed-interleave-dominant-class-answer" data-mb-for="mixed-interleave-dominant-class">

**2.2** 除 A 外只有三道题，每道最多贡献两次相邻切换，所以最多六次。取排列 $ABABACAAAA$，A 有七道、B 二道、C 一道。每道非 A 题都在两个 A 之间，分别产生两次，其余相邻对都是 A 接 A，恰六次。由于总邻接位置有九个，所以至少三个没有切换。

</div>

<div data-mb-solution="mixed-interleave-same-total-different-transition-answer" data-mb-for="mixed-interleave-same-total-different-transition">

**2.3** $ABCABC$ 中 A 接 B 两次、B 接 C 两次、C 接 A 一次；$ABACBC$ 中 A 接 B、B 接 A、A 接 C、C 接 B、B 接 C 各一次。两者都是五次切换；前者有三种不同的有向相邻切换，后者有五种。相同总量不意味着相同相邻题型安排，也不能仅从五种比三种多推出学习收益差。

</div>

<div data-mb-solution="mixed-interleave-rows-columns-endpoints-answer" data-mb-for="mixed-interleave-rows-columns-endpoints">

**2.4** 相邻对为 AB、BA、AC、CA、AB。故转移计数矩阵为
$$
C=\begin{pmatrix}0&2&1\\1&0&0\\1&0&0\end{pmatrix}.
$$
各类题量 $n=(3,2,1)$，首题 A、末题 B。行和 $(3,1,1)$ 正是把 B 的次数扣一；列和 $(2,2,1)$ 则把 A 的次数扣一。一般地，第 $i$ 行和减列和是 $1_{\{t_1=i\}}-1_{\{t_N=i\}}$。

</div>

<div data-mb-solution="mixed-interleave-concatenation-boundary-answer" data-mb-for="mixed-interleave-concatenation-boundary">

**2.5** 记两个非空序列为 $x,y$，则连接后的切换数是 $C(xy)=C(x)+C(y)+1_{\{\text{末}(x)\ne\text{首}(y)\}}$，因为只有接合处新增加一个相邻对。$AAB$ 自身一次切换，$BAAC$ 自身两次；按这一顺序，接合处是 B 接 B，故总数三。交换顺序，接合处变 C 接 A，故总数四。它们只说明题型排列不同，学习收益要根据有适当设计的实际比较和结果评价来判断。

</div>
