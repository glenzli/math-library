# 第二十二章　不许凭空丢掉或复制前提，还能不能消去切

在第二章，前提在证明中可以不用，也可以在两处重复使用。现在把每个前提看作一次可用的机会：拆成两个子证明时，必须说明哪一次机会交给哪边。虽然一般的弱化和收缩消失了，先造一个中间结果再交给另一份证明的切规则，仍可逐步化掉。这一章用一个只含张量、线性蕴涵和单位元的小系统展示原因。

## 22.1 前提的次数是真正的规则数据

公式由原子、单位常元 $1$、张量 $A\otimes B$ 和线性蕴涵 $A\multimap B$ 构成。相继式写为 $\Gamma\vdash C$，其中 $\Gamma$ 是前提的有限多重集，逗号是多重集和。交换已含在记号里；多重集中的两个同型前提仍是两次不同的出现。右侧恰有一个公式。下面只研究这个单后件乘法片段，不添加让前提可反复使用的联结词。

初始式是 $A\vdash A$。规则为
$$
\frac{}{\vdash 1}\ (1R),\quad
\frac{\Gamma\vdash C}{\Gamma,1\vdash C}\ (1L),\quad
\frac{\Gamma\vdash A\qquad\Delta\vdash B}{\Gamma,\Delta\vdash A\otimes B}\ (\otimes R),\quad
\frac{\Gamma,A,B\vdash C}{\Gamma,A\otimes B\vdash C}\ (\otimes L),
\tag{22.1}
$$
以及
$$
\frac{\Gamma,A\vdash B}{\Gamma\vdash A\multimap B}\ (\multimap R),\qquad
\frac{\Gamma\vdash A\qquad\Delta,B\vdash C}{\Gamma,\Delta,A\multimap B\vdash C}\ (\multimap L).
\tag{22.2}
$$
分支规则中两边前提和是原来已有的次数，不是自动复制给两边。$1L$ 不是一般弱化：它只准拆除该片段的指定空资源 $1$，与任何原子都不能混用。比如用两份初始式 $q\vdash q$、$p\vdash p$ 可由 $\otimes R$ 得 $p,q\vdash q\otimes p$，再用 $\otimes L$ 得 $p\otimes q\vdash q\otimes p$；这样只重排，没有添加或丢弃。

## 22.2 切公式要么往上移动，要么分解成两段较小的切

**定理 22.1（无切可容许性）。** 若有无切证明 $P:\Gamma\vdash A$ 与 $Q:\Delta,A\vdash C$，则有无切证明 $\Gamma,\Delta\vdash C$。因而在式（22.1）、式（22.2）里加入
$$
\frac{\Gamma\vdash A\qquad\Delta,A\vdash C}{\Gamma,\Delta\vdash C}\ (\mathrm{Cut})
\tag{22.3}
$$
并不会增加可证的相继式。

**证明。** 在 $Q$ 的结论里标明将被换掉的那一次 $A$。按「$A$ 的联结词数（含常元出现次数）、两输入证明的高度和」作字典序归纳。若 $P$ 是初始式，输入只有一个 $A$，直接用 $Q$；若 $Q$ 是初始式，标出的 $A$ 是整个前件，且其后件是 $A$，直接用 $P$。

若 $P$ 最后一步是左规则，则它有一个保留后件 $A$ 的前提；在 $\multimap L$ 中这是右侧前提，不是证明其输入公式的左侧前提。把切推进这个前提，再用原左规则组合其余未改前提。切公式不变，高度和严格下降。剩下的情况中 $P$ 的最后一步是右规则，故引入后件 $A$。若 $Q$ 的最后一步未把标出的 $A$ 作为左规则的主公式，则该出现来自唯一一个前提。把 $P$ 切进那里，其他前提原封不动，再应用同一条末规则；在 $\multimap R$ 中照原样解除新增的那次前提，不解除其他同型出现。这里唯一性依赖前提在每条分支规则中确实分割。标出出现的结论不可能由空前件的 $1R$ 得来。

最后处理两边都以 $A$ 为主公式的三种情形：

1. 若 $A=1$，$P$ 的 $1R$ 前件为空；$Q$ 的 $1L$ 之前已经是 $\Delta\vdash C$，直接取该前提。
2. 若 $A=B\otimes D$，$P$ 的前提是 $\Gamma_1\vdash B$、$\Gamma_2\vdash D$，而 $Q$ 的前提是 $\Delta,B,D\vdash C$。先把 $\Gamma_2\vdash D$ 切进去，再把 $\Gamma_1\vdash B$ 切进去；两次的切公式都比 $A$ 简单，得到 $\Gamma_1,\Gamma_2,\Delta\vdash C$。
3. 若 $A=B\multimap D$，$P$ 的前提是 $\Gamma,B\vdash D$；$Q$ 的前提是 $\Delta_1\vdash B$、$\Delta_2,D\vdash C$。先按 $B$ 把 $\Delta_1\vdash B$ 切进 $\Gamma,B\vdash D$，再按 $D$ 把所得 $\Gamma,\Delta_1\vdash D$ 切进另一前提。

原子没有主公式两边皆新引入的情形，因为没有原子的右引入。至此归纳覆盖所有末规则。对含切证明按整棵树归纳，先使每个前提无切，再在切节点应用已证可容许性，得到无切证明。

无切性还给子公式性质：向上追每条规则的前提，其中每个公式都是该规则结论中某公式的子公式，反复向下复合即可。这里子公式性质之所以有用，是不用再猜证明中会出现哪一个无关的中间类型。

## 22.3 一个迅速的反证工具：带符号的资源计数

**命题 22.2（资源平衡）。** 给每个原子 $p$ 分配自由交换群中的基向量 $e_p$，令 $w(p)=e_p$、$w(1)=0$、$w(A\otimes B)=w(A)+w(B)$、$w(A\multimap B)=w(B)-w(A)$。若 $\Gamma\vdash C$ 可证，则 $\sum_{A\in\Gamma}w(A)=w(C)$，其中同型出现按次数求和。

**证明。** 初始式的两边一致，两个单位规则不改权和。两个张量规则仅把两项之和换成张量的权值。在线性蕴涵右规则中，把前件中的 $w(A)$ 移到右侧就得到 $w(B)-w(A)$；在线性蕴涵左规则中，两前提给 $\sum_\Gamma w=w(A)$ 与 $\sum_\Delta w+w(B)=w(C)$，相加并代入蕴涵权值即得结论。切节点中，第一前提给出一份 $w(A)$，与第二前提被替换的权值相抵消。因此对树作归纳即可。该等式只是必要条件，习题中会有平衡却不可证的例子。

## 习题

[本章习题解答](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 用无切规则证明 $(p\otimes q)\otimes r\vdash p\otimes(r\otimes q)$。写明两个张量右规则分别怎样分割前提。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 分别用资源权值证明 $p\vdash p\otimes p$ 和 $p\otimes q\vdash p$ 不可证（$p,q$ 为原子）。说出各自若被误证，实际上使用了哪种未允许的资源操作。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 说明 $p\multimap p\vdash1$ 和 $\vdash p\otimes(p\multimap1)$ 都通过资源平衡，却都不可证。请用无切证明的末规则排除，而非从平衡式反推。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 从 $p,q\vdash p\otimes q$ 与 $p\otimes q\vdash q\otimes p$ 的无切证明出发，显式消去两个证明间以 $p\otimes q$ 为公式的切。指出拆出的两个较小切最后为什么都消失。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 以 $\vdash p\multimap p$ 和 $p,p\multimap p\vdash p$ 两条无切证明为输入，写出对蕴涵作主公式时切规则的两次降阶，最终得到哪一个无切证明？

</div>
