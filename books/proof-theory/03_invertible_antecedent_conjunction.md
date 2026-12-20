# 第三章　合取前提怎样拆开而不丢失可证性

手里有两条前提 $P\land Q$ 和 $Q\to(P\to R)$。在自然演绎里，可以两次使用第一条：一次取出 $Q$，一次取出 $P$。把第二条用于 $Q$，得到 $P\to R$，再用 $P$ 得到 $R$。如果一开始就把第一条换成相邻的两条前提 $P,Q$，这段推理也能做。

可是，已经给出一棵从 $P\land Q$ 和 $P\to(Q\to R)$ 得到 $R$ 的推导，我们怎么知道拆开前提以后还有推导？那棵树未必按刚才的顺序取出两个分量。它的最后一步可能是收缩：上一行还有两份 $P\land Q$，到结论才合成一份。它也可能根本没用上这条前提。要保证拆开而不丢失可证性，就得追踪这个位置在推导中去了哪里。

## 3.1 一项合取与两个相邻位置

沿用第二章定义 2.2 的有序前提表、结构规则和蕴涵规则；特别是，$\to L$ 中供应箭头输入的那段表紧跟在主箭头之后。第 2.4 节已经把注意力引到前提位置的替换。本章直接改写加上合取后的无切推导，不调用第 2.4 节的局部切改写。

**定义 3.1（公式、序列和推导）。** 公式由原子用二元联结词 $\to$ 和 $\land$ 有限生成。$\Gamma,\Delta,\Pi$ 等表示有限有序公式表，允许为空；逗号表示拼接。序列 $\Gamma\Rightarrow F$ 的右侧只有一个公式。下列规则中的 $U,V,F$ 可取任意公式。

恒等公理和三条结构规则是
$$
\frac{}{U\Rightarrow U}\;(\mathrm{id})
\qquad
\frac{\Gamma,\Delta\Rightarrow F}{\Gamma,U,\Delta\Rightarrow F}\;(\mathrm{wk}),
$$
$$
\frac{\Gamma,U,V,\Delta\Rightarrow F}{\Gamma,V,U,\Delta\Rightarrow F}\;(\mathrm{ex})
\qquad
\frac{\Gamma,U,U,\Delta\Rightarrow F}{\Gamma,U,\Delta\Rightarrow F}\;(\mathrm{ctr}).
$$
恒等公理只有一个前提位置。弱化每步插入一项，交换每步调换相邻两项，收缩每步把相邻的两项同式合成一项。蕴涵规则是
$$
\frac{\Gamma,U\Rightarrow V}{\Gamma\Rightarrow U\to V}\;(\to R)
\qquad
\frac{\Gamma\Rightarrow U\qquad \Delta,V,\Pi\Rightarrow F}
     {\Delta,U\to V,\Gamma,\Pi\Rightarrow F}\;(\to L).
$$
加入合取只添下面两条规则；旧规则的公式字母也可以代入含合取的公式。
$$
\frac{\Gamma,U,V,\Delta\Rightarrow F}
     {\Gamma,U\land V,\Delta\Rightarrow F}\;(\land L)
\qquad
\frac{\Gamma\Rightarrow U\qquad\Gamma\Rightarrow V}
     {\Gamma\Rightarrow U\land V}\;(\land R).
$$

推导是由这些规则组成、以恒等公理为叶的有限树，不含切规则。恒等公理的高度为 $0$；其他节点的高度是其各前提推导的最大高度加 $1$。结构步同样计入高度。

**定义 3.2（可逆与保高）。** 对一个规则的任意实例，若它的结论有无切推导就能保证该实例的每个前提都有无切推导，则称该规则在此演算中可逆。若给定一棵高度为 $h$ 的结论推导时，每个前提都能取得高度不超过 $h$ 的推导，则称它保高可逆。

$\land L$ 向下读，是把相邻的 $U,V$ 合成一项 $U\land V$。问它是否可逆，不是问能否擦掉推导树最后一次 $\land L$，而是问：即使最后一步不是 $\land L$，能否仍在指定位置把这一项拆开？

**例 3.3（最后一步是收缩）。** 取互异原子 $P,Q,R$，令 $D=P\land Q$，$H=Q\to(P\to R)$。构造一棵以收缩结束的 $H,D\Rightarrow R$ 的推导。

**解。** 从 $P\Rightarrow P$ 弱化补入 $Q$，从 $Q\Rightarrow Q$ 弱化补入 $P$，分别得到 $P,Q\Rightarrow P$ 和 $P,Q\Rightarrow Q$。两支各用一次 $\land L$，得到 $D\Rightarrow P$ 和 $D\Rightarrow Q$。接着用
$$
\frac{D\Rightarrow P\qquad R\Rightarrow R}
     {P\to R,D\Rightarrow R}\;(\to L),
$$
再用
$$
\frac{D\Rightarrow Q\qquad P\to R,D\Rightarrow R}
     {H,D,D\Rightarrow R}\;(\to L),
\qquad
\frac{H,D,D\Rightarrow R}{H,D\Rightarrow R}\;(\mathrm{ctr}).
$$

沿着末步向上看，结论里的一个 $D$ 对应前提里的两个 $D$。只拆其中一份，就不能照抄原来的收缩。先拆一份、再对改出来的树用一次高度归纳也不稳妥：改出来的树未必比原树矮。需要让归纳假设一次就能处理两个位置。

## 3.2 标记要拆的位置

**引理 3.4（同时拆分）。** 在定义 3.1 的演算中，任取公式 $A,B,F$，令 $D=A\land B$。在任意有限前提表 $\Sigma$ 中标记若干位置，要求每个被标记的位置都写着 $D$，也允许一个都不标。记 $\Sigma^*$ 为把每个被标记的 $D$ 换成相邻两项 $A,B$、其余位置不动所得的表。若 $\Sigma\Rightarrow F$ 有无切推导，则 $\Sigma^*\Rightarrow F$ 也有无切推导。

**证明。** 对给定推导的高度作归纳。归纳假设适用于每棵较矮的推导及其任意合法标记。标记随位置传递；两个位置即使写着同一个公式，也不因此一起被标记。

如果给定推导是恒等公理，没标记就保留原公理。有标记时，原序列只能是 $D\Rightarrow D$。从 $A\Rightarrow A$ 在末尾弱化补入 $B$，从 $B\Rightarrow B$ 在开头弱化补入 $A$，再用 $\land R$，得到 $A,B\Rightarrow D$。

先看末步是逻辑规则的情形。

- **$\to R$。** 把结论前提表中的标记传给规则前提中的同一段表，末尾用于推出蕴涵的 $U$ 不标记。用归纳假设改写前提推导，再对末尾的 $U$ 使用 $\to R$。
- **$\to L$。** 结论中新形成的 $U\to V$ 不是 $D$。把主箭头后紧接的 $\Gamma$ 的标记传给第一支，把 $\Delta,\Pi$ 的标记传给第二支；第二支中的 $V$ 不标记。归纳后再用 $\to L$，仍把改写后的 $\Gamma$ 接在主箭头之后。
- **$\land R$。** 两个前提都使用结论的整张前提表，所以把标记照位置传给两支。归纳后，两支用的仍是同一张表 $\Sigma^*$，可以再用 $\land R$。
- **$\land L$。** 两侧表中的标记照原位置传回。如果规则形成的合取没有被标记，原前提中对应的两个分量不标记，归纳后再用 $\land L$。如果这个合取被标记，它就是 $D$，而原前提已经在该处写着 $A,B$。这两个位置不再标记；只改写两侧的表，归纳所得正是所求，不必再把 $A,B$ 合起来。

再看结构规则。这里要区分标记是在被操作的位置，还是只在它旁边。

- **弱化。** 先把原先已有位置上的标记传回前提，并用归纳假设。如果新插入的位置没有标记，就照旧插入一项；如果有标记，就在相应空隙先插入 $A$，再紧跟着插入 $B$。
- **交换。** 把标记随被交换的位置传回前提，并用归纳假设。两个位置都没标记时，仍交换一次。恰有一个被标记时，要把一项移过相邻的两项，例如把 $A,B,X$ 先换成 $A,X,B$，再换成 $X,A,B$；反向移动用相反的两步。若两个位置都被标记，拆开后前后都是 $A,B,A,B$，不用再交换。
- **收缩。** 若合并后的位置没有标记，合并前的两个位置也不标记，归纳后仍可收缩。若合并后的位置有标记，就把标记传给合并前的两份 $D$。归纳假设给出
  $$
  \Gamma^*,A,B,A,B,\Delta^*\Rightarrow F.
  $$
  交换中间的 $B,A$，使这四项变成 $A,A,B,B$；先收缩相邻的两个 $A$，再收缩相邻的两个 $B$，就得到 $\Gamma^*,A,B,\Delta^*\Rightarrow F$。即使 $A=B$，也可按这些位置操作。

定义 3.1 的各条规则都已处理，归纳成立。

**命题 3.5（合取左规则可逆）。** 在定义 3.1 的演算中，弱化、相邻交换和相邻同式收缩均可用。任取有限有序表 $\Gamma,\Delta$ 和公式 $A,B,F$，序列
$$
\Gamma,A\land B,\Delta\Rightarrow F
\qquad\text{与}\qquad
\Gamma,A,B,\Delta\Rightarrow F
$$
要么都有无切推导，要么都没有。拆分针对写在 $\Gamma$ 与 $\Delta$ 之间的那一项，即使表中还有别的 $A\land B$，也不必拆它们。

**证明。** 从左到右，在引理 3.4 中只标记指定的一项。从右到左，使用一次定义 3.1 的 $\land L$。

这个证明没有把前提表当成集合。弱化用于补入分量，交换用于移动分量，收缩用于合并拆开后仍重复的分量。若原演算和原推导都没有收缩，证明中相应的分支便不会出现，也不会新添收缩。

回到例 3.3。把末步结论里的 $D$ 标记后，标记传到上一行的两份 $D$，再分别传到推出 $D\Rightarrow Q$ 和 $D\Rightarrow P$ 的两支。拆开后，两支正好回到 $P,Q\Rightarrow Q$ 和 $P,Q\Rightarrow P$。接回两次 $\to L$，得到 $H,P,Q,P,Q\Rightarrow R$；交换中间的 $Q,P$，再收缩两个 $P$ 和两个 $Q$，便得到 $H,P,Q\Rightarrow R$。

## 3.3 可逆不等于不增高度

引理 3.4 的改写有时一步变成多步。但改写多走了几步，并不能证明找不到另一棵更矮的树。下面的例子给出的是拆开之后任何推导都必须满足的下界。

**例 3.6（拆开后至少多一步）。** 取互异原子 $P,Q,R$。在定义 3.1 的演算中，$P\land Q,R\Rightarrow R$ 的最小推导高度为 $1$，而 $P,Q,R\Rightarrow R$ 的最小推导高度为 $2$。因此 $\land L$ 不保高可逆。

**证明。** 第一条序列由 $R\Rightarrow R$ 弱化一次得到，且本身不是恒等公理。第二条可由同一公理先后插入 $P,Q$，高度为 $2$。

为证不能更矮，从 $P,Q,R\Rightarrow R$ 沿任意推导向上看。左右都只有原子，所以逻辑规则不能作末步。沿弱化、交换或收缩向上走，表中仍只有原子，右边仍是 $R$。因此整棵树只有一条路径，叶子只能是 $R\Rightarrow R$。从叶子向下，弱化使表长加一，交换不改表长，收缩使表长减一。要从一项变成三项，就至少要用两步弱化。

## 3.4 右边的合取需要同一张表

$\land R$ 的两支不是各领一部分前提。正向使用它时，两支都拿到同一张表；逆向使用时，也要把整张表保留给两支。

**命题 3.7（合取右规则可逆）。** 在定义 3.1 的演算中，对任意有限前提表 $\Gamma$ 和公式 $A,B$，$\Gamma\Rightarrow A\land B$ 有无切推导，当且仅当 $\Gamma\Rightarrow A$ 和 $\Gamma\Rightarrow B$ 各有无切推导。

**证明。** 从两支得到合取，直接用 $\land R$。反过来，对给定的 $\Gamma\Rightarrow A\land B$ 的推导高度作归纳。

若末步是恒等公理，$\Gamma$ 只有一项 $A\land B$。用恒等和弱化得到 $A,B\Rightarrow A$ 与 $A,B\Rightarrow B$，分别用 $\land L$，便得到所求的两支。若末步是 $\land R$，由公式的两个分量唯一确定，规则的两个前提正是所求。

若末步是 $\to L$，只对右侧仍为 $A\land B$ 的第二前提用归纳假设。第一前提保持不动，分别与改得的两棵推导重用 $\to L$，得到 $\Gamma\Rightarrow A$ 和 $\Gamma\Rightarrow B$。若末步为 $\land L$、弱化、交换或收缩，其唯一前提的右侧仍为 $A\land B$；归纳后分别重用原规则，左侧仍得到原来的 $\Gamma$。$\to R$ 的结论右侧是蕴涵，不能是这里的末步。

**例 3.8（右规则逆向的两个边界）。** 第一，命题 3.7 的逆向也不保高。取例 3.3 的 $D=P\land Q$，$D\Rightarrow D$ 高度为 $0$，但 $D\Rightarrow P$ 和 $D\Rightarrow Q$ 都不是恒等公理。

第二，若把右规则写成下面的分列式，正向可以用，固定分列的逆向却不成立：
$$
\frac{\Gamma\Rightarrow A\qquad\Delta\Rightarrow B}
     {\Gamma,\Delta\Rightarrow A\land B}.
$$
正向只需在两支分别用弱化补足同一张表 $\Gamma,\Delta$，再用 $\land R$。逆向则以互异原子 $P,Q$ 为例：从 $P,Q\Rightarrow Q$ 和 $P,Q\Rightarrow P$ 可得 $P,Q\Rightarrow Q\land P$。若指定第一段是 $(P)$、第二段是 $(Q)$，分列逆向就要求 $P\Rightarrow Q$ 和 $Q\Rightarrow P$。

这两条都没有推导。像例 3.6 一样，当前提表和右侧都是原子时，向上只能经过结构规则，直至右侧原子的恒等公理。从该公理向下，弱化不删除原子，交换不改有哪些原子，收缩也不会删掉某个原子的最后一份。所以右侧原子必须已在结论的表中。拆右侧合取可以得到两支，但不能替两支随意分配前提。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 任取前提表 $\Gamma,\Delta$ 和公式 $A,B,C,F$。证明把 $\Gamma,A\land(B\land C),\Delta\Rightarrow F$ 中指定的合取改为 $(A\land B)\land C$，不改变无切可证性。写出两种写法怎样通到同一张表，并保留三个分量的次序。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 在定义 3.1 的演算中，下面两个规则能否用已有规则实现？它们是否各自可逆？
$$
\frac{\Gamma,A,\Delta\Rightarrow F}{\Gamma,A\land B,\Delta\Rightarrow F}
\qquad
\frac{\Gamma,B,\Delta\Rightarrow F}{\Gamma,A\land B,\Delta\Rightarrow F}.
$$

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 从定义 3.1 中删去弱化，保留其余规则，包括任意公式的恒等公理。$\land L$ 仍然可逆吗？用推导规则证明你的结论。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 在引理 3.4 中，若给定的 $\Sigma\Rightarrow F$ 的推导高度为 $h$，证明 $\Sigma^*\Rightarrow F$ 可以取得高度不超过 $3h+2$ 的推导。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 从定义 3.1 中删去交换，其他规则不变。沿用例 3.3 的 $P,Q,R,D,H$，证明 $H,D\Rightarrow R$ 仍可证，而 $H,P,Q\Rightarrow R$ 不可证。追踪一个原子结论时，可以在 $\to L$ 处只沿保持该结论的第二前提向上走。

</div>
