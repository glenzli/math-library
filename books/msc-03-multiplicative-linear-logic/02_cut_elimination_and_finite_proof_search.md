# 第二章　切消去与有限的倒推搜索

切规则把一段证明的结论交给另一段证明。但如果直接倒推切规则，就必须先猜一个可能没有出现在目标中的公式。本章把这个猜测消去。先给右边证明中的那一次待替换前提做标记，再逐个查看两棵证明树的末尾规则。在二支规则处，标记只进入其中一支。若两边同时处理切公式本身，则把这次切改成更小公式上的切。由此得到只检查目标子公式的有限搜索。

## 2.1 无切证明之间的替换

沿用[第一章](01_multiplicative_sequents_and_resource_balance.md)的演算。证明的高度 $h$ 定义为根到任一叶子最长路径上的边数。因此前提证明的高度严格小于它所在规则的结论证明高度。记 $|F|$ 为公式 $F$ 的语法树节点数，原子与 $1$ 的节点数都是 $1$，二元联结词加一个新节点。

**引理 2.1（切的可容许性）。** 若 $\Pi$ 是 $\Gamma\vdash F$ 的无切证明，$\Sigma$ 是 $\Delta,F^\ast\vdash C$ 的无切证明，其中 $F^\ast$ 标记了要替换的一次 $F$，则 $\Gamma,\Delta\vdash C$ 有无切证明。

**证明。** 在 $\Sigma$ 的末尾，如果左规则引入的主公式就是被标记的那个出现，称标记在这条规则上是主出现。即使有另外一个同式的 $F$，也可以按多重集的相应位置区分其出现。对
$$
\bigl(|F|,\ h(\Pi)+h(\Sigma)\bigr)
\tag{2.1}
$$
作字典序归纳。同一切公式下，把任一证明换成严格更矮的前提证明即可使用归纳假设。切公式换成真子公式时，高度可以改变。

### 恒等叶子

若 $\Pi$ 是恒等规则，左侧背景恰为 $\{F\}$，所求结论即由原 $\Sigma$ 给出。若 $\Sigma$ 是恒等规则，其左侧只有标记的 $F$，且 $C=F$，所以用 $\Pi$ 即可。

### $\Sigma$ 的末规则沿用标记

这时标记出现在相应前提，未被末规则拆开。$1R$ 不能作为这种 $\Sigma$ 的末规则，因为它的左背景为空。若末规则为下表中的一支规则，将 $\Pi$ 与该前提证明相切，标记变为 $\Gamma$。第二个归纳指标下降。最后重用原规则，得到所需结论。

| $\Sigma$ 的末规则 | 原前提 | 归纳给出的新前提 |
| --- | --- | --- |
| $\otimes L$ | $\Delta',F^\ast,A,B\vdash C$ | $\Delta',\Gamma,A,B\vdash C$ |
| $1L$ | $\Delta',F^\ast\vdash C$ | $\Delta',\Gamma\vdash C$ |
| $\multimap R$ | $\Delta',F^\ast,A\vdash B$ | $\Delta',\Gamma,A\vdash B$ |

若末规则是 $\otimes R$，目标为 $A\otimes B$。在两支 $\Delta_1,F^\ast\vdash A$ 与 $\Delta_2\vdash B$ 中，标记在第一支。用归纳假设得到 $\Gamma,\Delta_1\vdash A$，与原第二支重用 $\otimes R$。若标记在第二支，保留第一支 $\Delta_1\vdash A$，仅把第二支 $\Delta_2,F^\ast\vdash B$ 换为 $\Gamma,\Delta_2\vdash B$，再重用规则。

若末规则是 $\multimap L$，它引入另一次出现 $A\multimap B$。标记在第一支时，两支为 $\Delta_1,F^\ast\vdash A$ 与 $\Delta_2,B\vdash C$，只把第一支换成 $\Gamma,\Delta_1\vdash A$。标记在第二支时，两支为 $\Delta_1\vdash A$ 与 $\Delta_2,B,F^\ast\vdash C$，只把第二支换成 $\Gamma,\Delta_2,B\vdash C$。分别重用 $\multimap L$，结论就是 $\Gamma,\Delta\vdash C$。这里第二支新引入的那个 $B$ 与继承的 $F^\ast$ 分别追踪，即使 $B=F$。两个二支规则的新切都只进入严格更矮的一支，且仅插入一份 $\Gamma$。

### $\Sigma$ 拆开标记，$\Pi$ 的末规则为左规则

$\Pi$ 的右侧只有 $F$，左规则把它作为结论沿用。若 $\Pi$ 以 $\otimes L$ 结束，则其前提为 $\Gamma',A,B\vdash F$。把此前提与 $\Sigma$ 相切，得到 $\Gamma',A,B,\Delta\vdash C$，再把 $A,B$ 用 $\otimes L$ 合成 $A\otimes B$。若 $\Pi$ 以 $1L$ 结束，用前提 $\Gamma'\vdash F$ 与 $\Sigma$ 相切得 $\Gamma',\Delta\vdash C$，然后用 $1L$ 恢复那次 $1$。

若 $\Pi$ 以 $\multimap L$ 结束，两支是 $\Gamma_1\vdash A$ 和 $\Gamma_2,B\vdash F$。只把后者与 $\Sigma$ 相切得到 $\Gamma_2,B,\Delta\vdash C$。前者仍用原证明，重用 $\multimap L$ 得 $\Gamma_1,\Gamma_2,\Delta,A\multimap B\vdash C$。每次新切的第一棵树都较矮，所需的归纳假设成立。

### 两棵树的末规则都处理切公式

此前恒等与旁项情形已处理。$\Pi$ 的末规则现在引入右侧的 $F$，$\Sigma$ 的末规则引入左侧标记的 $F$，只有以下三种切公式形状。

1. **$F=1$。** $\Pi$ 以 $1R$ 结束，所以 $\Gamma=\varnothing$。$\Sigma$ 的末尾为 $1L$，其前提已经给出 $\Delta\vdash C$。
2. **$F=A\otimes B$。** $\Pi$ 的两个前提为 $\Gamma_1\vdash A$ 与 $\Gamma_2\vdash B$，其中 $\Gamma=\Gamma_1,\Gamma_2$。$\Sigma$ 的前提为 $\Delta,A,B\vdash C$。先用真子公式 $A$ 切出 $\Gamma_1,\Delta,B\vdash C$，再用真子公式 $B$ 和 $\Gamma_2\vdash B$ 切出 $\Gamma_1,\Gamma_2,\Delta\vdash C$。若 $A=B$，先选替换其中一次，再替换余下的一次。
3. **$F=A\multimap B$。** $\Pi$ 的前提是 $\Gamma,A\vdash B$，$\Sigma$ 的前提是 $\Delta_1\vdash A$ 和 $\Delta_2,B\vdash C$，其中 $\Delta=\Delta_1,\Delta_2$。先以 $\Delta_1\vdash A$ 填入 $\Gamma,A\vdash B$，在真子公式 $A$ 上使用归纳得 $\Delta_1,\Gamma\vdash B$。再把这棵树与 $\Delta_2,B\vdash C$ 在真子公式 $B$ 上相切，得 $\Delta_1,\Gamma,\Delta_2\vdash C$。

原子式只能通过恒等叶子作为主公式。上述情形中新出现的切都用到真子公式，可以分别调用归纳得到无切证明。引理得证。$\square$

## 2.2 消去整棵树中的切

**定理 2.2（切消去与子公式性质）。** 每个带切推导的相继式都有一个无切推导。无切推导中出现的每个公式都是结论中某个公式的子公式，公式本身也算其子公式。

**证明。** 对任意原证明树从叶到根归纳。先给每个子证明替换为同结论的无切证明。若当前规则非切，重用原规则即可。若为切，对两个无切前提证明调用引理 2.1。由于树有限，这就得到无切证明。对无切规则，逐项看其前提公式。沿用的公式也出现在结论，新写出的前提公式是主公式的直接子公式。例如 $\multimap L$ 的 $A$、$B$ 分属两个不同的前提，都是 $A\multimap B$ 的子公式。从 $1L$ 的结论倒推到前提时，只去掉左背景中的一次 $1$。两个叶子规则没有前提需要追踪。沿每条分支向上迭代子公式关系，即得所述性质。$\square$

## 2.3 何时倒推可以停止

**命题 2.3（可判定的倒推）。** 给定一个有限相继式，可用有限次反推无切规则判定它是否可导。

**证明。** 单步可能性有限。目标公式决定可用的右规则，有限左背景决定可选择的左主公式。$\otimes R$ 与 $\multimap L$ 除此之外只要求把一个有限多重集划分给两支，因而只有有限种分法。叶子可以直接识别为 $A\vdash A$ 或 $\varnothing\vdash 1$。

让相继式的大小为其中所有公式出现的节点数之和。倒推 $1L$ 去掉一个节点，倒推 $\otimes L$ 或 $\multimap R$ 去掉一个联结词节点。倒推 $\otimes R$ 或 $\multimap L$ 时，两个前提的大小总和等于结论大小减一，因为张量或蕴涵的两个直接子式分到两支，其他出现各去一支。因此每个单独前提的大小都严格下降。递归搜索的深度和每个节点的候选数都有限。找齐某规则全部前提的证明时，接上该规则即可复原原相继式，保证成功时确实可导。若相继式可导，定理 2.2 给出的无切证明则会出现在枚举中。$\square$

**例 2.4（权重平衡但不可导）。** 取不同的原子 $p,q$。相继式 $(p\multimap q)\multimap q\vdash p$ 两侧权重都为 $e_p$。无切证明的末规则只能拆左侧的蕴涵，因为右侧为原子，左侧也与右侧不同。该规则要求 $\varnothing\vdash p\multimap q$ 和 $q\vdash p$。后者既不是恒等叶子，也无可用的左或右规则，所以整个相继式不可导。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 将由两次原子恒等和一次 $\otimes R$ 得到的 $p,q\vdash p\otimes q$，切到由 $\otimes L$ 得到的 $p\otimes q\vdash q\otimes p$ 中。后者的前提 $p,q\vdash q\otimes p$ 由交换两支的 $\otimes R$ 得到。写出两次主切下降的公式及最终无切证明。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 令 $G=p\multimap q$ 与 $F=G\multimap q$。用 $\multimap R$ 得到 $p\vdash F$，用 $\multimap L$ 与恒等得到 $G,F\vdash q$。在 $F$ 上相切，写出依次下降到 $G$、$q$ 的两次切及化简结果。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 用 $1L$、$\otimes L$ 得到 $p\otimes1\vdash p$。右树由两个 $p\vdash p$ 经 $\otimes R$ 得到 $p^\ast,p\vdash p\otimes p$，标记来自第一支。写出把左树切到标记位置后的无切证明，核对第二支仍有一枚独立的 $p$。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 取不同原子 $p,q$，对 $p,p,q\vdash(p\otimes q)\otimes p$ 倒推。给出目标相继式的大小，列出最后一步 $\otimes R$ 中左支可能分到的 $p,q$ 的计数，再用权重确定哪些分法能成功。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 对不同原子 $p,q$，证明 $p\multimap p\vdash q\multimap q$ 权重平衡但不可导。按最后一步 $\multimap L$ 或 $\multimap R$ 分别排除无切证明。

</div>
