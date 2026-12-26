# 习题解答

## 第一章

[返回本章习题](01_multiplicative_sequents_and_resource_balance.md#习题)

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 先以 $\{q\}$ 和 $\{p\}$ 分别作张量右规则的左、右背景。由两条恒等 $q\vdash q$、$p\vdash p$ 得 $p,q\vdash q\otimes p$。以 $\otimes L$ 把左侧合成 $p\otimes q$，得到 $p\otimes q\vdash q\otimes p$。再用 $\multimap R$，结论是 $\varnothing\vdash(p\otimes q)\multimap(q\otimes p)$。各步都无切。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 用 $p\vdash p$ 和 $q\vdash q$ 作 $\multimap L$ 的两支，得到 $p,p\multimap q\vdash q$。将此作为以 $q\multimap r$ 为主公式的 $\multimap L$ 的第一支，并取 $r\vdash r$ 为第二支，得到 $p,p\multimap q,q\multimap r\vdash r$。现在分别解除一次 $p$、一次 $q\multimap r$ 和一次 $p\multimap q$，连续应用 $\multimap R$ 得
$$
\begin{aligned}
p\multimap q,q\multimap r&\vdash p\multimap r,\\
p\multimap q&\vdash(q\multimap r)\multimap(p\multimap r),\\
\varnothing&\vdash(p\multimap q)\multimap((q\multimap r)\multimap(p\multimap r)).
\end{aligned}
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 第一个相继式由 $1R$ 直接得到。对恒等 $p\vdash p$ 使用 $1L$，得到 $p,1\vdash p$。对第三个相继式，左侧权重 $e_p$ 非零，右侧权重是 $0$，违反命题 1.3，故不可导。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 原相继式左侧权重是
$$
e_p+(e_q-e_p)+(e_r-e_q)=e_r,
$$
右侧权重为 $e_r+e_q$，所以不可导。加入一枚 $q$ 后，划分为左支 $\{p,p\multimap q,q\multimap r\}$ 与右支 $\{q\}$。前者由练习 1.2 的两次蕴涵左规则得出 $r$，后者由恒等得出 $q$。用 $\otimes R$ 得 $p,p\multimap q,q\multimap r,q\vdash r\otimes q$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 必要性是命题 1.3。证明充分性，先倒推 $\otimes L$ 和 $1L$ 直到左侧只剩下原子多重集 $\Lambda$，所以 $w(\Lambda)=w(\Gamma)=w(C)$。构造出 $\Lambda\vdash C$ 后，按倒推拆解的逆序重新合成左侧公式。

对目标 $C$ 作归纳。若 $C=p$，权重等式要求 $\Lambda$ 恰为 $\{p\}$，用恒等。若 $C=1$，权重为零，原子多重集只能为空，用 $1R$。若 $C=A\otimes B$，权重等式给出左边每种原子出现的总数恰等于子式 $A,B$ 的总需要量。对每种原子按这两份需要量划分原来的出现，得到 $\Lambda_A,\Lambda_B$。由归纳已有 $\Lambda_A\vdash A$ 与 $\Lambda_B\vdash B$ 的无切证明，接 $\otimes R$ 得 $\Lambda\vdash C$。重新合成原来的左背景就得到 $\Gamma\vdash C$ 的无切证明。

</div>

## 第二章

[返回本章习题](02_cut_elimination_and_finite_proof_search.md#习题)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 原切公式为 $p\otimes q$。左树的两支是 $p\vdash p$ 与 $q\vdash q$，右树的未合并前提是 $p,q\vdash q\otimes p$。先用 $p\vdash p$ 把该前提中的那枚 $p$ 在公式 $p$ 上相切，得到相同的相继式。再用 $q\vdash q$ 在公式 $q$ 上切掉那枚 $q$，结论仍是 $p,q\vdash q\otimes p$。两次切的一侧都是恒等，按引理 2.1 的恒等情形直接消去。因此最终无切证明就是用 $q\vdash q$ 为左支、$p\vdash p$ 为右支的 $\otimes R$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 用 $p\vdash p$、$q\vdash q$ 经 $\multimap L$ 得到 $p,G\vdash q$，用 $\multimap R$ 得 $p\vdash F$。右树 $G,F\vdash q$ 的两支是 $G\vdash G$ 与 $q\vdash q$。主切下降时，首先把 $G\vdash G$ 切到 $p,G\vdash q$ 的 $G$ 处。由于第一棵树是恒等，所得无切树仍是原 $p,G\vdash q$。再用此树与 $q\vdash q$ 在 $q$ 上相切。右树为恒等，返回同一棵 $p,G\vdash q$ 的无切树，其末规则为 $\multimap L$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 先由 $p\vdash p$ 得到 $p,1\vdash p$，再得 $\Pi:p\otimes 1\vdash p$。标记沿右树的 $\otimes R$ 进入第一支 $p^\ast\vdash p$。把 $\Pi$ 在这条恒等上相切，由引理 2.1 的恒等情形立即消去，第一支改为 $\Pi$。第二支保留 $p\vdash p$，因此最终证明为
$$
\frac{p\otimes1\vdash p\qquad p\vdash p}{p\otimes1,p\vdash p\otimes p}\ \otimes R .
$$
左、右两支各使用其各自的背景。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 左侧三个原子大小为 $3$，右侧三个原子和两个张量节点大小为 $5$，目标总大小为 $8$。$\otimes R$ 的左支要得到 $p\otimes q$，可从背景中取 $0,1,2$ 枚 $p$ 与 $0,1$ 枚 $q$，共六个计数对
$$
(0,0),\ (0,1),\ (1,0),\ (1,1),\ (2,0),\ (2,1).
$$
权重必须为 $e_p+e_q$，故只能取 $(1,1)$，此时右支剩一枚 $p$，权重也正确。左支用两条恒等和一次 $\otimes R$，右支用 $p\vdash p$，再用 $\otimes R$ 即得目标。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 两侧权重均为 $0$。相继式左侧唯一公式是 $p\multimap p$，右侧是不同的 $q\multimap q$，所以无切证明只能以 $\multimap L$ 或 $\multimap R$ 结束。若以 $\multimap L$ 结束，拆掉 $p\multimap p$ 后无剩余背景，第一支必须证明 $\varnothing\vdash p$，违反权重平衡。若以 $\multimap R$ 结束，必须先得到 $p\multimap p,q\vdash q$。这条相继式的右侧是原子，左侧有两次出现，因此末规则只能拆 $p\multimap p$。其第一支要用空背景或仅用 $q$ 来证明 $p$，两种都因 $p\ne q$ 而违反权重平衡。由切消去定理，目标不可导。

</div>

## 第三章

[返回本章习题](03_commutative_residuated_monoids_and_completeness.md#习题)

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 在整数模型中，$v(p\multimap q)=v(q)-v(p)=5-2=3$。第一条相继式要求 $2+3\le5$，成立。第二条要求 $3\le0$，因为 $1$ 被解释为加法单位 $0$，所以不成立。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 权重满足
$$
w((p\multimap q)\multimap q)=e_q-(e_q-e_p)=e_p=w(p).
$$
在两元素模型上取 $v(p)=0$ 与 $v(q)=1$，先得 $v(p\multimap q)=0\Rightarrow1=1$，再得 $v((p\multimap q)\multimap q)=1\Rightarrow1=1$，故相继式的不等式为 $1\le0$，失败。由健全性，可导相继式在每个评价下都成立，此单个反例便排除了可导性。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 令 $r=a\Rightarrow b$。先由 $r\le a\Rightarrow b$ 与式 (3.1) 得 $r\cdot a\le b$。利用 $a'\le a$ 和乘法单调性，有
$$
r\cdot a'\le r\cdot a\le b\le b' .
$$
最后用式 (3.1) 把不等式换成 $r\le a'\Rightarrow b'$，即为所求。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 固定模型与评价，记 $a=v(A)$、$b=v(B)$、$c=v(C)$。由式 (3.2) 及单调性得
$$
(a\Rightarrow b)\cdot(b\Rightarrow c)\cdot a
\le b\cdot(b\Rightarrow c)\le c .
$$
第一次使用 (3.2) 得 $(a\Rightarrow b)\cdot a\le b$，第二次使用它得 $b\cdot(b\Rightarrow c)\le c$。由剩余等价，$(a\Rightarrow b)\cdot(b\Rightarrow c)\le a\Rightarrow c$。这就是该相继式的语义条件，且适用于任意模型与评价。因此由定理 3.6 有一个无切推导。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** $x\le e\Rightarrow a$ 当且仅当 $x\cdot e\le a$，而 $x\cdot e=x$。令 $x=a$ 与 $x=e\Rightarrow a$ 分别得到 $a\le e\Rightarrow a$ 和 $e\Rightarrow a\le a$，由反对称性得等式。对第一个相继式，用 $1R$ 得 $\varnothing\vdash1$，并用恒等 $A\vdash A$ 作第二支，由 $\multimap L$ 得 $1\multimap A\vdash A$。对第二个相继式，先由 $A\vdash A$ 与 $1L$ 得 $A,1\vdash A$，然后用 $\multimap R$ 得 $A\vdash1\multimap A$。两条推导均无切。

</div>
