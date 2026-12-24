# 第二十六章　可重用前提为什么要单独放一边

前几章的张量要求把两份资源同时交出来：一份原子不能既给左边又给右边。不过，普通的假设有时本来就允许重复使用，例如一条已知定理不会因用过一次便消失。本章用指数联结词 $!$ 精确表示这种许可。一种写法让前提继续放在一列，只给带叹号的公式开放结构规则；另一种把可重用前提放进独立区。我们证明这两种写法对可证性给出同一个系统，并标清哪些转换用到了切。

## 26.1　一列前提：结构规则认公式最外层

设公式和规则先取[第二十二章](22_multiplicative_linear_sequents_and_cut_elimination.md)与[第二十四章](24_additive_linear_rules_and_cut_elimination.md)的单后件乘法、加法系统，包含切。上下文是有限多重集，空多重集记 $\varnothing$。把 $!A$ 加入公式文法，并只加以下规则：
$$
\frac{\Sigma,A\vdash B}{\Sigma,!A\vdash B}\ (D_!),
\qquad
\frac{\Sigma\vdash B}{\Sigma,!A\vdash B}\ (W_!),
\qquad
\frac{\Sigma,!A,!A\vdash B}{\Sigma,!A\vdash B}\ (C_!),
$$
$$
\frac{!\Sigma\vdash A}{!\Sigma\vdash !A}\ (!R).
\tag{26.1}
$$
$\Sigma$ 任意，$!\Sigma$ 则给 $\Sigma$ 的每一次出现都加一个最外层 $!$。第一条叫降格（dereliction），允许把一份可重用前提按普通前提使用；第二、三条是受限弱化与收缩；最后一条叫提升（promotion），要求左边全是可重用资源。尤其 $A\otimes !B$ 的最外层不是 $!$，所以不能直接对整个张量用结构规则。

例如由两次 $p\vdash p$ 与张量右规则得 $p,p\vdash p\otimes p$。对两次出现分别做降格，再做收缩，得 $!p\vdash p\otimes p$。反过来，$p\vdash !p$ 不是单靠 $p\vdash p$ 就能提升的：它的前件没有满足 $!R$ 的形状条件。

## 26.2　两列前提：一列共享，一列仍然计数

另一种写法是 $\Gamma;\Delta\vdash A$。$\Gamma$ 是可重用公式的有限集合；$\Delta$ 是线性公式的有限多重集。对原有各条规则，在每个前提与结论都添同一个 $\Gamma$，对 $\Delta$ 则使用原本规则。例如张量右规则让两份证明看到同一个 $\Gamma$，但仍分割 $\Delta$；加法合取右规则本来就共享线性上下文，其两支各是一个替代选择。初始式为 $\Gamma;A\vdash A$。新增规则是
$$
\frac{\Gamma;\Delta,A\vdash B}{\Gamma;\Delta\vdash B}\quad(A\in\Gamma,\ \mathrm{Copy}),
\qquad
\frac{\Gamma\cup\{A\};\Delta\vdash B}{\Gamma;\Delta,!A\vdash B}\ (!L),
\qquad
\frac{\Gamma;\varnothing\vdash A}{\Gamma;\varnothing\vdash !A}\ (!R).
\tag{26.2}
$$
取用规则 $\mathrm{Copy}$ 允许在线性侧用一份已在 $\Gamma$ 获准的 $A$，并不删掉这个许可。若 $\Gamma\subseteq\Gamma'$，任一证明可把 $\Gamma$ 扩成 $\Gamma'$：对证明树归纳，$\mathrm{Copy}$ 仍有其前提资格，$!L$ 的前提则从 $\Gamma\cup\{A\}$ 扩到 $\Gamma'\cup\{A\}$，其余规则用原本的共享方式。因此扩大可重用区不意味着扩大线性区。

**引理 26.1（吸收一份叹号前提）。** 若 $\Gamma;\Delta,!A\vdash B$ 可证，则 $\Gamma\cup\{A\};\Delta\vdash B$ 可证。

**证明。** 先用扩大可重用区的性质更换上下文。由初始式和 $\mathrm{Copy}$ 得 $\Gamma\cup\{A\};\varnothing\vdash A$，提升给同一前件下的 $!A$。将这份证明切进标明的那次 $!A$。左线性区为空，右侧被切掉的恰是那次 $!A$，得到结论。反方向就是 (26.2) 中的 $!L$。$\square$

## 26.3　两个证明系统能否互译

**定理 26.2（分区与平写的可证性）。** 双区系统中 $\Gamma;\Delta\vdash A$ 可证，当且仅当单区系统中 $!\Gamma,\Delta\vdash A$ 可证。其中 $!\Gamma$ 对 $\Gamma$ 的各个元素各写一次 $!$，保留 $\Delta$ 的原有次数。两边都允许切。

**证明。** 先把双区证明平写。初始式通过对可重用前提做受限弱化得到。原有的乘法分支与切会把 $!\Gamma$ 写两遍；按同型公式逐项做受限收缩便得到所需的一个 $!\Gamma$。原有加法共享规则不会多出一份上下文，其余原有规则直接搬过去。$\mathrm{Copy}$ 先对那次 $A$ 应用 $D_!$，再与 $!\Gamma$ 中原有的那次 $!A$ 收缩。对于 $!L$，若 $A$ 不在 $\Gamma$，两边平写后恰好相同；若已经在 $\Gamma$，结论比前提多一份 $!A$，用 $W_!$。双区 $!R$ 平写后正是 (26.1) 的提升形式。

反过来，对单区证明树归纳，先把其结论 $\Sigma\vdash A$ 搬成 $\varnothing;\Sigma\vdash A$。原有规则照搬。要模拟 $D_!$，先在可重用区添 $A$，用 $\mathrm{Copy}$ 消去线性区那次 $A$，再用 $!L$。$W_!$ 只需扩张可重用区再做 $!L$；$C_!$ 则用引理 26.1 吸收两次线性 $!A$，随后用 $!L$ 放回一次。对单区提升，将前提里的各份 $!$ 公式逐一吸收，使线性区为空，再用双区提升，最后按原次数用 $!L$ 放回各份公式。若同一公式重复出现，用 $!L$ 时可把 $A$ 保留在 $\Gamma$，直到放回最后一份才将它从集合移除。这样可恢复任意原多重集。对题设的 $!\Gamma,\Delta$，从空可重用区的结论再用引理 26.1 吸收指定的 $!\Gamma$，得到原双区相继式。$\square$

双区的来源可对照 [Andrew Barber, *Dual Intuitionistic Linear Logic*](https://publish.lfcs.inf.ed.ac.uk/reports/96/ECS-LFCS-96-347/)。上面的吸收证明使用了切，所以定理没有宣称这种互译逐节点保留无切性，更不能把前两章的无切性证明直接原封不动搬到指数情形。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 从双区初始式开始，证明 $p;\varnothing\vdash p\otimes p$，将其平写为 $!p\vdash p\otimes p$。两条证明分别在什么位置共享许可？

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 用双区规则证明 $\varnothing;!p,!p,q\vdash q$。平写后指出用了哪两次结构规则，解释为何此构造不能直接抛开普通的线性 $p$。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 分别构造 $!A\vdash !!A$ 与 $!!A\vdash !A$ 的证明。说明第一个方向提升时检查的前件是什么，而不是从 $A\vdash A$ 直接提升。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 证明：若 $\Gamma;\varnothing\vdash B$ 与 $\Gamma\cup\{B\};\Delta\vdash C$ 均可证，则 $\Gamma;\Delta\vdash C$ 可证。再用此性质从可重用前提 $p,p\multimap q$、空线性区推得 $q\otimes q$。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 证明 $!p\otimes !q\vdash !(p\otimes q)$。把提升的地点、$!L$ 使用的顺序与张量左规则所在的步骤分开写出。

</div>
