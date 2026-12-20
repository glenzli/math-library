# 第二章　同一个前提为什么能用两次

手边有两条推理办法。第一条说，给出 $P$ 就能得到 $Q$。第二条说，先给出 $Q$，再给出 $P$，就能得到 $R$。如果只把 $P$ 写在前提栏里一次，够不够用？按上一章的自然演绎来做，当然够：先用 $P$ 得到 $Q$，再用刚得到的 $Q$ 和原来的 $P$ 得到 $R$。第一次引用 $P$，并没有把这个假设划掉。

不过，如果我们给两段推导各列一张前提清单，再把清单接起来，纸面上就会有两个 $P$：一个供应第一段，另一个供应第二段。现在问题变得具体了：把这两项合成一项，凭的是什么？如果禁止合并，还能不能换一种推导，照样得到 $R$？把这些位置写清楚，才能分辨哪一步在推理，哪一步在改变前提的用法。

## 2.1 把前提排成一列

两份推导即使得出同一个结论，所需的前提也可能不同。序列把这两项信息写在同一行。我们特意不用集合来记前提：同一个公式写两遍，就占两个位置；把一项从开头移到末尾，也会改变这一行。

**定义 2.1（公式与序列）。** 固定可数无穷多个命题原子。公式由原子经有限次使用二元联结词 $\to$ 构成；省略括号时，箭头向右结合。前提列是由公式组成的有限有序列，可以为空，也可以有重复项。用 $\Gamma,\Delta,\Sigma,\Pi$ 等表示前提列，逗号表示串接，单个公式可以作为一项接入。**序列** $\Gamma\Rightarrow D$ 的左边是前提列，右边恰有一个公式 $D$。左边为空时，写成 $\Rightarrow D$。

**定义 2.2（直觉主义蕴涵序列系统 $L$）。** 系统 $L$ 的恒等规则和两条蕴涵规则是
$$
\dfrac{}{A\Rightarrow A}\;(\mathrm{Id})
\qquad
\dfrac{\Gamma,A\Rightarrow B}{\Gamma\Rightarrow A\to B}\;(\to\mathrm{R})
\qquad
\dfrac{\Sigma\Rightarrow A\quad\Gamma,B,\Delta\Rightarrow D}
{\Gamma,A\to B,\Sigma,\Delta\Rightarrow D}\;(\to\mathrm{L}).
$$
它的三条结构规则依次是弱化、收缩和交换：
$$
\dfrac{\Gamma,\Delta\Rightarrow D}
{\Gamma,A,\Delta\Rightarrow D}\;(\mathrm{W})
\qquad
\dfrac{\Gamma,A,A,\Delta\Rightarrow D}
{\Gamma,A,\Delta\Rightarrow D}\;(\mathrm{C})
\qquad
\dfrac{\Gamma,A,B,\Delta\Rightarrow D}
{\Gamma,B,A,\Delta\Rightarrow D}\;(\mathrm{E}).
$$

规则中的公式字母可代入任意公式，列字母可代入任意前提列，包括空列。同一个字母在一次规则应用中取相同的值。横线上方是规则的前提，下方是结论。一个序列在 $L$ 中**可导**，是指它是一棵按这些规则搭成的有限推导树的末式，树的叶子都是 $\mathrm{Id}$ 的实例。除了所列规则，不另准许调整前提列。

第 1.1 节的蕴涵引入从一份得到 $B$ 的自然演绎推导出发，解除指定的临时假设 $A$，保留其余开放假设。这里的 $\to\mathrm{R}$ 也解除一个假设，但它认的是位置：只取走最右边的一项 $A$，不会把别处同样写作 $A$ 的项一并取走。

$\to\mathrm{L}$ 则说明怎样在前提栏里使用一个箭头。右上方的推导已经知道怎样利用一项 $B$ 得到 $D$；左上方的推导负责从 $\Sigma$ 得到 $A$。把 $A\to B$ 和供应它输入的整段 $\Sigma$ 放到原先 $B$ 的位置，就能接着得到 $D$。注意，$\Sigma$ 紧跟在 $A\to B$ 后面。这是规则指定的次序，不是排版上的约定。

## 2.2 两个位置怎样合成一个

寻找推导时，常从想证的序列向上读规则。向上读收缩，就是把一个位置展开成相邻的两个位置，再分别安排它们的用途。向上读弱化，则是尝试在少一个位置的情况下完成推导。这是在寻找足以证明目标的上方序列，并不是说下方已经可导，上方就一定可导。

**例 2.3（一项前提供应两条支路）。** 设 $P,Q,R$ 是互异原子，记 $F=P\to Q$，$G=Q\to(P\to R)$。在 $L$ 中推导 $G,F,P\Rightarrow R$，进而得到 $G,F\Rightarrow P\to R$。

先用定义 2.2 的 $\mathrm{Id}$ 和 $\to\mathrm{L}$ 做出两小段：
$$
\dfrac{P\Rightarrow P\quad Q\Rightarrow Q}{F,P\Rightarrow Q}\;(\to\mathrm{L})
\qquad
\dfrac{P\Rightarrow P\quad R\Rightarrow R}{P\to R,P\Rightarrow R}\;(\to\mathrm{L}).
$$
左边供应 $G$ 所需的 $Q$。右边接到 $G$ 交出的 $P\to R$，还需要一个 $P$。把这两段接到一起：
$$
\dfrac{
  \dfrac{F,P\Rightarrow Q\quad P\to R,P\Rightarrow R}
  {G,F,P,P\Rightarrow R}\;(\to\mathrm{L})
}{G,F,P\Rightarrow R}\;(\mathrm{C}).
$$
结论里的一个 $P$ 就这样供应了两处调用。最后用 $\to\mathrm{R}$，得到 $G,F\Rightarrow P\to R$。如果跳过收缩就用右规则，只能取走末尾的一个 $P$，得到的是 $G,F,P\Rightarrow P\to R$。

**例 2.4（多一项与换个位置）。** 设 $P,Q,S$ 是互异原子，$F=P\to Q$。例 2.3 的第一小段给出 $F,P\Rightarrow Q$，因而在 $L$ 中有
$$
\dfrac{F,P\Rightarrow Q}{F,S,P\Rightarrow Q}\;(\mathrm{W})
\qquad
\dfrac{F,P\Rightarrow Q}{P,F\Rightarrow Q}\;(\mathrm{E}).
$$
左边的推导不用查问 $S$ 说了什么：弱化允许前提列里有闲置项。右边没有增减任何项，但确实多做了一次交换；$\to\mathrm{L}$ 原先给出的，是 $F$ 在 $P$ 前面的排列。

## 2.3 删去规则以后，还能绕过去吗

例 2.3 用了收缩，这本身还不能说明收缩非用不可。也许另一棵推导树会以不同的次序拆开箭头，从而绕过它。要排除这种可能，得找一个**所有**不含收缩的推导都遵守的条件。

**引理 2.5（无收缩推导的重量下界）。** 在定义 2.2 的 $L$ 中只删去 $\mathrm{C}$。任给每个原子一个非负整数重量，将重量延拓到公式与前提列：
$$
w(A\to B)=\max\{0,w(B)-w(A)\},\qquad
w(A_1,\ldots,A_n)=\sum_{i=1}^{n}w(A_i).
$$
空列重量为零。对每个在这个删减系统中可导的序列 $\Gamma\Rightarrow D$，都有 $w(\Gamma)\ge w(D)$。

**证明。** 对推导高度归纳，逐一检查定义 2.2 中保留下来的末步。$\mathrm{Id}$ 的两边重量相等。弱化在左边加上非负重量，交换不改变总重。

若末步是 $\to\mathrm{R}$，归纳假设给出 $w(\Gamma)+w(A)\ge w(B)$。因为 $w(\Gamma)$ 也不小于零，它就不小于 $\max\{0,w(B)-w(A)\}$。

若末步是 $\to\mathrm{L}$，左上方的归纳假设给出 $w(\Sigma)\ge w(A)$，所以
$$
w(A\to B)+w(\Sigma)\ge w(B).
$$
右上方的归纳假设给出 $w(\Gamma)+w(B)+w(\Delta)\ge w(D)$。把其中 $B$ 的重量换成至少同样重的 $A\to B,\Sigma$，就得到结论所需的不等式。这已覆盖所有保留的规则。

这笔重量账不试图找到推导。它只说，凡是能推出来的序列，都不能欠账。对于弱化和交换，更有用的是直接追踪公式所在的位置。

**命题 2.6（三条结构规则各有作用）。** 设 $P,Q,R,S$ 是两两不同的原子，$F=P\to Q$，$G=Q\to(P\to R)$。以下三个序列都在定义 2.2 的 $L$ 中可导，但分别在所列的删减系统中不可导；每次只删一条规则，不增加任何规则。

| 只删去的规则 | 不再可导的序列 |
| --- | --- |
| 弱化 $\mathrm{W}$ | $F,S,P\Rightarrow Q$ |
| 收缩 $\mathrm{C}$ | $G,F,P\Rightarrow R$ |
| 交换 $\mathrm{E}$ | $P,F\Rightarrow Q$ |

**证明。** 三个序列在 $L$ 中的推导见例 2.3 和例 2.4。下面分别排除删减后的推导。

**删弱化。** 固定原子 $S$。对不含弱化的推导按高度归纳，证明如下断言：如果末式右边不含 $S$，左边含 $S$ 的整项又都恰是原子 $S$，那么左边其实没有 $S$。恒等式满足断言，因为它的左右两边是同一个公式。若末步是 $\to\mathrm{R}$，结论右边的 $A\to B$ 不含 $S$，所以上方新增的左项 $A$ 和右边的 $B$ 都不含 $S$，可用归纳假设。若末步是 $\to\mathrm{L}$，左边被拆开的 $A\to B$ 不是原子，按条件也不含 $S$。两个上方序列都满足归纳假设，而结论中的每个 $S$ 位置都来自其中一个。若末步是收缩或交换，往上复制或移动整项仍满足断言的条件，也不会使已有的 $S$ 消失。因此断言成立，它排除了 $F,S,P\Rightarrow Q$。

**删收缩。** 在引理 2.5 中取 $w(P)=w(Q)=1$、$w(R)=2$，其余原子取零。于是 $w(F)=0$，而 $w(P\to R)=1$，所以 $w(G)=0$。目标 $G,F,P\Rightarrow R$ 的左边重量为 $1$，右边为 $2$，不满足引理的必要条件。

**删交换。** 记 $X^n$ 为连续写了 $n$ 项 $X$ 的列，$X^0$ 为空列。对推导高度同时归纳，排除两类末式：
$$
F^n\Rightarrow P,\qquad P^m,F^n\Rightarrow Q
\qquad(m,n\ge 0).
$$
恒等规则要求左边恰有一项且等于右边，这两类都不满足。右边是原子，末步也不能是 $\to\mathrm{R}$。若末步是弱化或收缩，向上删除一项或相邻复制一项，所得仍是相应一类中的序列，已由归纳假设排除。若末步是 $\to\mathrm{L}$，被拆开的公式只能是某个 $F=P\to Q$。在这两类序列中，位于该 $F$ 之后的项全是 $F$，所以上方供应输入的序列必为某个 $F^k\Rightarrow P$，其中 $k$ 可以为零。这仍是已被归纳假设排除的第一类。取 $m=n=1$，便排除了 $P,F\Rightarrow Q$。

把三条结构规则全撤掉，例 2.3 收缩前的整棵推导仍然可用，只是它确实需要两个 $P$ 位置。这和把前提直接写成集合不同：集合的记法抹去了顺序和重复项；这里保留这些信息，只撤掉改变它们的规则。

## 2.4 用一段前提替换一个位置

第 1.2–1.3 节的自然演绎替换有两个要紧条件：填入的推导必须以被替换的假设公式为结论；替换只针对指定的开放出现，并须避免填入推导的开放假设被意外解除。在序列里，与之相近的接法，是把一个指定位置换成供应该公式的整段前提。

**定义 2.7（切规则）。** 在 $L$ 之外，考虑加入以下规则所得的扩充系统：
$$
\dfrac{\Pi\Rightarrow A\quad\Gamma,A,\Delta\Rightarrow D}
{\Gamma,\Pi,\Delta\Rightarrow D}\;(\mathrm{Cut}).
$$
$A$ 叫作切公式。$\Pi$ 串接到右上方指定的 $A$ 位置；若 $\Pi$ 为空，该位置便不再占一项。即使 $\Gamma$ 或 $\Delta$ 中也有 $A$，那些位置也不替换。前一节的删减比较都没有加入这条规则。

第 1.4 节处理的一种绕路，是刚由蕴涵引入得到的箭头，紧接着充当蕴涵消去的蕴涵前提。这里也看一种末步恰好相配的情形。

**命题 2.8（箭头上的一次局部改写）。** 在定义 2.7 的扩充系统中，任取公式 $A,B,D$ 与有限前提列 $\Pi,\Sigma,\Gamma,\Delta$。若一处切的末段如下图，右支所切的位置正是左规则刚放入的箭头位置，
$$
\dfrac{
 \dfrac{\Pi,A\Rightarrow B}{\Pi\Rightarrow A\to B}\;(\to\mathrm{R})
 \quad
 \dfrac{\Sigma\Rightarrow A\quad\Gamma,B,\Delta\Rightarrow D}
 {\Gamma,A\to B,\Sigma,\Delta\Rightarrow D}\;(\to\mathrm{L})
}{\Gamma,\Pi,\Sigma,\Delta\Rightarrow D}\;(\mathrm{Cut}),
$$
那么可以保留最上方的三份推导，改用切公式分别为 $A$ 和 $B$ 的两次切，得到同一末式。两个新切公式都比 $A\to B$ 含有更少的箭头。

**证明。** 先用定义 2.7 的切，把供应 $A$ 的 $\Sigma$ 填到 $\Pi,A$ 的最右端，得到 $\Pi,\Sigma\Rightarrow B$。再把供应 $B$ 的这整段填到 $\Gamma,B,\Delta$ 中：
$$
\dfrac{
 \dfrac{\Sigma\Rightarrow A\quad\Pi,A\Rightarrow B}
 {\Pi,\Sigma\Rightarrow B}\;(\mathrm{Cut})
 \quad
 \Gamma,B,\Delta\Rightarrow D
}{\Gamma,\Pi,\Sigma,\Delta\Rightarrow D}\;(\mathrm{Cut}).
$$
末式的各段次序没有改变。$A\to B$ 的箭头数是 $A$ 与 $B$ 的箭头数之和再加一，所以两个新切公式都严格变小。

这一步把切公式变小了，却没有把切的次数变少。它也没有处理切碰到收缩等结构规则时的情形。因此，这只是一个局部改写，不是一般的切消去证明。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 设 $P,Q,R,S$ 是两两不同的原子，$H=Q\to(P\to R)$。先只用恒等规则和蕴涵左规则推导 $H,Q,P\Rightarrow R$。再从这个序列出发，各用恰好一次交换、弱化和蕴涵右规则，得到 $S,H,P\Rightarrow Q\to R$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 用一个原子 $P$ 举例说明：在 $L$ 中，弱化的结论可导，不保证它上方的序列可导。再问收缩：对任意公式 $A,D$ 和前提列 $\Gamma,\Delta$，从 $\Gamma,A,\Delta\Rightarrow D$ 可导，能否推出 $\Gamma,A,A,\Delta\Rightarrow D$ 可导？分别在 $L$ 和只删去弱化的系统中作答。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 设 $P,Q$ 是不同原子，$F=P\to Q$。证明空前提序列 $\Rightarrow P\to(F\to Q)$ 在 $L$ 中可导，但在只删去交换的系统中不可导。不可导性的论证须考虑剩余结构规则也可能充当末步。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 设 $P,Q$ 是不同原子，定义 $F_0=Q$，$F_{k+1}=P\to F_k$。对非负整数 $k,n$，判定 $F_k,P^n\Rightarrow Q$ 在只删去收缩的系统中何时可导；再判定同时删去弱化和收缩时何时可导。证明两个判定，包含 $k=0$ 或 $n=0$ 的情形。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 设 $\Pi$ 是任意有限前提列，$\Gamma,\Delta$ 也是前提列，$A,D$ 是公式。在定义 2.7 的扩充系统中：

1. 给定 $\Gamma,\Pi,\Pi,\Delta\Rightarrow D$ 的一份推导，说明怎样只加交换和收缩得到 $\Gamma,\Pi,\Delta\Rightarrow D$。包括 $\Pi$ 为空的情形。
2. 给定 $\Pi\Rightarrow A$ 和 $\Gamma,A,A,\Delta\Rightarrow D$ 的推导，可以先对后者作收缩，再作切。请改成先对显示出的两个 $A$ 位置各作一次切，再使用第 1 问的方法。写出两次切所得的序列。

</div>
