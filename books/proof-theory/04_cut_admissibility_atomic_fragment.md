# 第四章　原子片段中的切规则消去

从 $p\wedge q$ 可以得到 $p$。拿到 $p$ 之后，又可以用它两次，得到 $p\wedge p$。在纸上，这段推理只须写两行；画成证明树时，却多了一个问题：后一棵树把 $p$ 当作前提，前一棵树把 $p$ 当作结论，究竟怎样把它们接起来？只把后一棵树末行的 $p$ 换成 $p\wedge q$ 并不可靠，因为上面的推步仍要逐条符合规则。特别是，末行的一份 $p$ 可能是由上面的两份 $p$ 收缩而来。若只顾接上一份，另一份仍留在前件里。

把两棵树通过一个中间公式接起来的规则，叫作切规则。本章只处理切公式是原子的情形。能否删去这次衔接，要看我们能否用原有规则重新搭出一棵树，并且让它的末行与切后的末行完全相同。

## 4.1 先把规则写定

**定义 4.1（公式、序列和推导）。** 固定三个不同的原子 $P=\{p,q,r\}$。公式只有两种：原子 $u\in P$，以及 $u\wedge v$，其中 $u,v\in P$。两项允许相同，不允许嵌套合取。公式按写法区分，例如 $p\wedge q$ 和 $q\wedge p$ 是两个公式。

序列写作 $\Gamma\Rightarrow F$。后件 $F$ 是一个公式；前件 $\Gamma$ 是公式的有限多重集，允许为空。多重集不计次序，但计出现次数，所以 $p,q$ 与 $q,p$ 相同，$p,p$ 与 $p$ 不同。逗号表示把出现次数相加。对原子 $a$ 和整数 $m\ge 0$，记 $a^{[m]}$ 为恰含 $m$ 份 $a$ 的上下文；$a^{[0]}$ 为空。

演算 $\mathcal S$ 只有以下五种规则。这里 $\Theta$ 是任意上下文，$B,F$ 是任意公式，$u,v$ 是任意原子。
$$
\overline{u\Rightarrow u}\;(\mathrm{Id})
\qquad
\frac{\Theta\Rightarrow F}{\Theta,B\Rightarrow F}\;(\mathrm W)
\qquad
\frac{\Theta,B,B\Rightarrow F}{\Theta,B\Rightarrow F}\;(\mathrm C)
$$
$$
\frac{\Theta,u,v\Rightarrow F}{\Theta,u\wedge v\Rightarrow F}\;(\wedge\mathrm L)
\qquad
\frac{\Theta\Rightarrow u\qquad\Theta\Rightarrow v}
     {\Theta\Rightarrow u\wedge v}\;(\wedge\mathrm R)
$$

推导是一棵有限树，叶子是 $\mathrm{Id}$，每一推步都符合所列规则之一。树最下方的序列叫作端序列。高度 $h$ 按最长分支计：叶子的高度是 $0$，有前提的一步使高度等于各前提树的最大高度加 $1$。

$\mathrm W$ 是弱化，一次添加一份公式；$\mathrm C$ 是收缩，把两份相同的公式合成一份。第三章讨论的拆开合取前提，在这里可以从 $\wedge\mathrm L$ 的下方往上读：把一份 $u\wedge v$ 换成 $u,v$，其余前件和后件不动。不同于第三章定义 3.1，这里的前件不记录次序，公式不含蕴涵，且只准用原子恒等。这几个改动固定了下面的证明范围。还要留意 $\wedge\mathrm R$：两条上方序列的前件必须相同，下方保留这一份前件，不把两份相加。

**定义 4.2（原子切与可容许性）。** 对任意原子 $a\in P$、上下文 $\Gamma,\Delta$ 和公式 $F$，原子切是下列额外推步：
$$
\frac{\Gamma\Rightarrow a\qquad\Delta,a\Rightarrow F}
     {\Gamma,\Delta\Rightarrow F}\;(\mathrm{Cut}_a).
$$
右上方只去掉指定的一份 $a$。$\Delta$ 里可以另有 $a$，也可以与 $\Gamma$ 含有相同的公式。所谓原子切在 $\mathcal S$ 中**可容许**，是说：每当两个前提各有一棵只用定义 4.1 中规则的推导，结论也有这样的推导。以下把只用定义 4.1 中规则的推导称为无切推导。讨论含切的树时，所添的切规则只有这里的原子切，高度仍按定义 4.1 计算。

## 4.2 为什么不能只跟着一份原子走

设切的右上方由一次收缩得到，收缩留下的正是要从前件中去掉的那份 $a$：
$$
\frac{\Delta,a,a\Rightarrow F}{\Delta,a\Rightarrow F}\;(\mathrm C).
$$
一个朴素办法是把切推到收缩上方，只替换那里的第一份 $a$。即使这次替换成功，所得也是 $\Gamma,\Delta,a\Rightarrow F$，还多一份 $a$。如果 $\Gamma,\Delta$ 中没有独立的 $a$，收缩也不能删掉这最后一份。再做一次替换呢？第一次替换已经重造了右树，新树未必比原来的右树矮，不能直接拿它来调用按高度作的归纳。

处理办法是同时追踪两份 $a$。在右树的前件里，把本次要替换的出现标出来，记成 $\Delta,a^{[m]}$。其中 $m$ 份 $a$ 有标记，$\Delta$ 中的公式都没有标记，即使其中另有 $a$。标记只是记账，不会改变规则。向上遇到收缩时，一份标记可以变成两份；遇到弱化时，一份标记也可能没有上方来源。于是归纳命题允许 $m$ 取任意非负整数。无论有多少份标记，最后只放入一份上下文 $\Gamma$。

## 4.3 沿右树向上归纳

**命题 4.3（同时替换带标记的原子）。** 在定义 4.1 的演算 $\mathcal S$ 中，任取 $a\in P$、上下文 $\Gamma,\Delta$、公式 $F$ 和整数 $m\ge 0$。若 $D$ 是 $\Gamma\Rightarrow a$ 的无切推导，$E$ 是 $\Delta,a^{[m]}\Rightarrow F$ 的无切推导，则可以构造 $\Gamma,\Delta\Rightarrow F$ 的无切推导。这里替换的是右树端序列中指定的 $m$ 份 $a$。

**证明。** 固定 $D$，对右树的高度 $h(E)$ 作强归纳。归纳假设适用于每一棵高度严格较小的右树，不限制它的未标记上下文、后件或标记数。下面沿末步向上追踪标记：旁边保留的公式照原样传递标记，参与规则的公式则按各情形处理。遇到相同的公式，只需区分哪些出现有标记。

若 $m=0$，就在 $E$ 下方用 $\mathrm W$ 逐一加入 $\Gamma$ 的各个公式出现。所得端序列是 $\Gamma,\Delta\Rightarrow F$。若 $\Gamma$ 为空，这里不添推步。以下设 $m>0$，考察 $E$ 的末步。

- **初始序列 $\mathrm{Id}$。** 前件只有一个原子。这一份既然有标记，序列就只能是 $a\Rightarrow a$，且 $m=1$、$\Delta$ 为空。所需推导正是 $D$。
- **弱化 $\mathrm W$。** 若新加的一份带标记，上方序列就是 $\Delta,a^{[m-1]}\Rightarrow F$。对上方树用归纳假设，直接得到 $\Gamma,\Delta\Rightarrow F$，不再补回这次弱化。若新加的公式 $B$ 不带标记，写 $\Delta=\Delta',B$。对上方的 $\Delta',a^{[m]}\Rightarrow F$ 用归纳假设，再用 $\mathrm W$ 加回一份 $B$。
- **收缩 $\mathrm C$。** 若收缩留下的一份带标记，就将它的两个来源都标上。上方序列是 $\Delta,a^{[m+1]}\Rightarrow F$。归纳假设一次处理这些标记，得到 $\Gamma,\Delta\Rightarrow F$，不再做这次收缩。若留下的 $B$ 不带标记，写 $\Delta=\Delta',B$。上方端序列是 $\Delta',B,B,a^{[m]}\Rightarrow F$。归纳后得到 $\Gamma,\Delta',B,B\Rightarrow F$，再用 $\mathrm C$ 收缩这两份 $B$。
- **合取左规则 $\wedge\mathrm L$。** 这一步在下方形成的 $u\wedge v$ 不是原子，不可能带标记。写 $\Delta=\Delta',u\wedge v$。上方序列为 $\Delta',u,v,a^{[m]}\Rightarrow F$。即使 $u$ 或 $v$ 等于 $a$，拆出的这两份也不带标记。归纳后得到 $\Gamma,\Delta',u,v\Rightarrow F$，再做同一合取左步。
- **合取右规则 $\wedge\mathrm R$。** 此时 $F=u\wedge v$，两棵上方树的前件都是 $\Delta,a^{[m]}$。分别在两边追踪这 $m$ 份标记。归纳假设给出 $\Gamma,\Delta\Rightarrow u$ 和 $\Gamma,\Delta\Rightarrow v$ 的无切推导。两边的前件仍相同，因此可用 $\wedge\mathrm R$ 得到所需结论。

这列尽了定义 4.1 的规则。每一次归纳调用都发生在 $E$ 的直接上方子树，高度严格降低。收缩虽然可能让标记数增加，却不会阻碍归纳。取 $m=1$，命题就给出了定义 4.2 所要求的可容许性。

**推论 4.4（消去树中的全部原子切）。** 任取一棵只用定义 4.1 的规则和定义 4.2 的原子切规则构成的有限推导。它的端序列有一棵无切推导。

**证明。** 对原推导的高度归纳。若末步是初始序列，保留该叶。若末步是定义 4.1 中有前提的规则，先对每棵上方树应用归纳假设。各上方端序列没有变化，因此可以原样接回末步。若末步是原子切，归纳假设先给出两个切前提的无切推导，再以 $m=1$ 使用命题 4.3，得到原端序列的无切推导。这里比较的是原树与它的子树的高度，不要求新造的树比原树矮。

## 4.4 实际消去一次切

**例题 4.5（收缩上方的两个分支）。** 令 $K=p\wedge q$。用下列两棵无切树作为原子切的前提，在 $p$ 上切，端序列是 $K\Rightarrow p\wedge p$。按命题 4.3 的构造去掉这一切。
$$
D=\frac{\dfrac{\overline{p\Rightarrow p}}{p,q\Rightarrow p}\;(\mathrm W)}
        {K\Rightarrow p}\;(\wedge\mathrm L)
$$
$$
E=
\frac{
  \dfrac{
     \dfrac{\overline{p\Rightarrow p}}{p,p\Rightarrow p}\;(\mathrm W)
     \qquad
     \dfrac{\overline{p\Rightarrow p}}{p,p\Rightarrow p}\;(\mathrm W)
  }{p,p\Rightarrow p\wedge p}\;(\wedge\mathrm R)
}{p\Rightarrow p\wedge p}\;(\mathrm C)
$$

**解。** 在 $E$ 的末行，标记唯一的前件 $p$。穿过收缩向上时，两份 $p$ 都要标记。再穿过合取右规则，左右分支各有两份带标记的 $p$。在每个分支里，弱化加进的一份没有上方来源，所以到达初始序列时只剩一份标记。此时用 $D$ 替换初始序列，不补回刚穿过的弱化。

两个分支现在各自以 $K\Rightarrow p$ 结束。它们可以接回合取右规则，而原来最下方的收缩不再需要：
$$
\frac{K\Rightarrow p\qquad K\Rightarrow p}
     {K\Rightarrow p\wedge p}\;(\wedge\mathrm R).
$$
两个上方位置各放一棵 $D$ 的副本。树里用了两次 $D$，不等于端序列的前件里有两份 $K$。这正是共享前件的合取右规则在这次消去中所起的作用。

## 4.5 可容许性依赖初始序列

命题 4.3 在抵达带标记的叶子时，用到了一个具体事实：只要初始序列的前件是 $a$，后件就也是 $a$。如果给演算另外添上初始序列，这一步就要重新检查。

**反例 4.6（添两条初始序列）。** 保留 $\mathcal S$ 的全部规则，只额外允许 $p\Rightarrow q$ 和 $q\Rightarrow r$ 作为无前提的初始序列。在这个修改后的演算中，两条新初始序列经一次 $\mathrm{Cut}_q$ 得到 $p\Rightarrow r$，但 $p\Rightarrow r$ 没有无切推导。

**证明。** 两个切前提各是一片叶子，切规则确实给出 $p\Rightarrow r$。反设有一棵无切树。从端序列向上走，只要当前序列的后件是 $r$、前件只含若干份 $p$（也可能为空），就不能遇到 $\wedge\mathrm R$，因为 $r$ 是原子；也不能遇到 $\wedge\mathrm L$，因为前件没有合取。若遇到弱化，向上只会去掉一份 $p$；若遇到收缩，向上只会多出一份 $p$。所以这个前件和后件的限制一路保持到叶子。原来的初始序列若以后件 $r$ 结束，前件必须是 $r$。两条新初始序列中，一条后件不是 $r$，另一条前件是 $q$。它们也都不能充当这片叶子，矛盾。

还有一道边界在合取左步：命题 4.3 能把这一步原样接回，是因为被替换的原子不可能正是末步形成的合取。若允许切公式为合取，就会遇到这里没有处理的情形。推论 4.4 消去的是定义 4.2 的原子切，不是任意公式上的切。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（标记在一个分支中消失）。** 取例题 4.5 的 $D:p\wedge q\Rightarrow p$。令 $E$ 的端序列为 $p,q\wedge r\Rightarrow p\wedge r$，末步是 $\wedge\mathrm L$。在它上面，用 $\wedge\mathrm R$ 合并 $p,q,r\Rightarrow p$ 和 $p,q,r\Rightarrow r$：左支从 $p\Rightarrow p$ 依次弱化加入 $q,r$，右支从 $r\Rightarrow r$ 依次弱化加入 $q,p$。在 $p$ 上切，按命题 4.3 构造无切替代。指出标记在哪棵子树中变为零份。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（两个切与两份上下文）。** 令 $K=p\wedge q$。先从相应的初始序列经弱化和 $\wedge\mathrm L$，得到 $D_p:K\Rightarrow p$ 和 $D_q:K\Rightarrow q$。另用两次弱化和一次 $\wedge\mathrm R$ 构造 $E:p,q\Rightarrow q\wedge p$。先将 $D_p$ 与 $E$ 在 $p$ 上切，再将 $D_q$ 与所得的树在 $q$ 上切。写出两次切的端序列，按先内后外的顺序消去两次切。若最后另想把前件变成一份 $K$，应加哪一步？

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（构造的高度）。** 沿用命题 4.3 的记号。设 $T$ 是按其证明中的构造所得的树，$|\Gamma|$ 是前件 $\Gamma$ 中的公式出现总数。证明
$$
h(T)\le h(E)+\max\{h(D),|\Gamma|\}.
$$
在仍允许 $m=0$ 的情况下，这个上界能否一律改成 $h(E)+h(D)$？

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（未标记的前提不能随切删去）。** 设 $a$ 是原子。证明：$\Theta\Rightarrow a$ 在 $\mathcal S$ 中有无切推导，当且仅当 $\Theta$ 至少含一份 $a$，或含一个以 $a$ 为某一项的合取。再证明 $\Theta\Rightarrow u\wedge v$ 当且仅当对 $u,v$ 各自满足这个条件。用这个判据举例说明：在定义 4.2 中，即使两个切前提都有无切推导，删掉原子切结论中的整份 $\Delta$，也不一定还能得到可证序列。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（若标记的是合取）。** 令 $A=p\wedge q$，$K=p\wedge r$。构造无切推导 $D:K,q\Rightarrow A$。令 $E$ 由 $p,q\Rightarrow q$ 经 $\wedge\mathrm L$ 得到 $A\Rightarrow q$。设想在定义 4.2 之外另准许这两棵树以 $A$ 为切公式相接。为什么命题 4.3 对 $\wedge\mathrm L$ 末步的处理不能照抄？直接给出这条假想切步的端序列的无切推导。

</div>
