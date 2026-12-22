# 第二章　自然演绎为何尊重信息的增长

收到一条规则：“如果样品合格，就入库。”还没拿到样品结果，也可以把规则写进记录。写这条规则并不先断言样品合格，而是要说明：以后若真的得到合格记录，届时就能推出入库。证明中，“先暂设合格，再解除这项暂设”的写法，和第一章“在每个后续世界检查蕴涵”的写法，表面上不像一回事。这一章把两边逐条对上：尤其要看清，到了后续世界，哪些旧假设还在，哪些条件只在临时分支里使用。

## 2.1 把可用假设写在每一步旁边

**定义 2.1（直觉主义命题自然演绎）。** 公式仍如定义 1.2，一律把 $\neg A$ 看作 $A\to\bot$。记 $\Gamma\vdash A$ 表示有一棵依以下规则构造的有限树，结论为这条判断，$\Gamma$ 是许可使用的假设公式集合（可为空，也可无限）。记 $\Gamma,A=\Gamma\cup\{A\}$，$\vdash A$ 表示 $\varnothing\vdash A$。叶子为假设规则：
$$
\overline{\Gamma\vdash A}\;(\mathrm{Hyp}),\qquad A\in\Gamma .
$$
下列不改变假设表的规则，所有前提与结论中使用同一张 $\Gamma$：
$$
\frac{\Gamma\vdash A\qquad\Gamma\vdash B}{\Gamma\vdash A\wedge B}\;(\wedge I),
\qquad
\frac{\Gamma\vdash A\wedge B}{\Gamma\vdash A}\;(\wedge E_1),
\qquad
\frac{\Gamma\vdash A\wedge B}{\Gamma\vdash B}\;(\wedge E_2),
$$
$$
\frac{\Gamma\vdash A}{\Gamma\vdash A\vee B}\;(\vee I_1),
\qquad
\frac{\Gamma\vdash B}{\Gamma\vdash A\vee B}\;(\vee I_2),
\qquad
\frac{\Gamma\vdash A\to B\qquad\Gamma\vdash A}{\Gamma\vdash B}\;(\to E),
\qquad
\frac{\Gamma\vdash\bot}{\Gamma\vdash B}\;(\bot E).
$$
还有两条规则允许在指定的前提分支里临时增加假设：
$$
\frac{\Gamma,A\vdash B}{\Gamma\vdash A\to B}\;(\to I),
\qquad
\frac{\Gamma\vdash A\vee B\qquad\Gamma,A\vdash C\qquad\Gamma,B\vdash C}
     {\Gamma\vdash C}\;(\vee E).
$$
这里没有 $\bot$ 的引入规则，也没有从 $\neg\neg A$ 直接推出 $A$ 或从零个前提写下 $A\vee\neg A$ 的规则。允许同一假设在树中用多次，也允许某条假设一次不用。若临时加入的 $A$ 本来就在 $\Gamma$ 中，$\Gamma,A=\Gamma$；规则的结论仍保留 $\Gamma$，不会把原先获准使用的 $A$ 删掉。

**引理 2.2（弱化、假设移入与接续）。** 若 $\Gamma\subseteq\Delta$ 且 $\Gamma\vdash A$，则 $\Delta\vdash A$。并且
$$
\Gamma,A\vdash B\quad\Longleftrightarrow\quad \Gamma\vdash A\to B.
$$
特别地，若 $\Gamma\vdash A$ 与 $\Gamma,A\vdash B$，则 $\Gamma\vdash B$。

**证明。** 弱化按树高归纳：旧假设在 $\Gamma$ 里也在 $\Delta$ 里；不改变上下文的规则现在统一用 $\Delta$ 重接；对临时增添 $A$ 或 $B$ 的分支，由 $\Gamma,A\subseteq\Delta,A$ 或 $\Gamma,B\subseteq\Delta,B$ 分别应用归纳，再接上原来的解除规则。假设移入从左向右是 $\to I$。反向把 $\Gamma\vdash A\to B$ 弱化到 $\Gamma,A$，在那里用假设规则取出 $A$，再用 $\to E$。接续结论则先把 $\Gamma,A\vdash B$ 改成 $\Gamma\vdash A\to B$，再和 $\Gamma\vdash A$ 用一次 $\to E$。

**引理 2.3（每棵证明只有有限个外部依赖）。** 若 $\Gamma\vdash C$，则有有限的 $\Gamma_0\subseteq\Gamma$ 使 $\Gamma_0\vdash C$。

**证明。** 按树高归纳。假设叶只需许可它自身的一条公式。不改变假设表的内节点，取各直接前提的有限支持集之并；由引理 2.2 可把各支弱化到共同有限表，再重接旧规则。若末步是 $\to I$，设其上方树在 $\Gamma,A$ 的有限子集 $S$ 下可推，取 $\Gamma_0=S\setminus\{A\}$。$S\subseteq\Gamma_0,A$，所以先弱化再重接 $\to I$。若末步是 $\vee E$，取主支、暂设 $A$ 的支和暂设 $B$ 的支各自的有限支持 $S_0,S_1,S_2$，令
$$
\Gamma_0=S_0\cup(S_1\setminus\{A\})\cup(S_2\setminus\{B\}).
$$
它是 $\Gamma$ 的有限子集，三棵树分别可弱化成使用 $\Gamma_0,\ \Gamma_0,A,\ \Gamma_0,B$，可以重接 $\vee E$。去掉临时假设只是在找外部支持；该假设随后又在相应分支获准使用。

**例题 2.4（靠两条支路得到同一结论）。** 从 $H=(p\to r)\wedge(q\to r)$ 构造 $(p\vee q)\to r$ 的推导。

**解。** 令 $\Delta=\{H,p\vee q\}$。在 $\Delta,p$ 的支路里，从 $H$ 用左合取消去得到 $p\to r$，再用暂许的 $p$ 得 $r$；在 $\Delta,q$ 的支路里取出 $q\to r$，与 $q$ 得 $r$。配上假设 $\Delta\vdash p\vee q$，应用 $\vee E$ 得 $\Delta\vdash r$。最后 $\to I$ 得 $\{H\}\vdash(p\vee q)\to r$。没有从 $p\vee q$ 单独断定哪一支为真：直到获得共同结论前，两支的临时假设一直分开。

## 2.2 蕴涵引入需要旧信息在后续仍成立

**定义 2.5（Kripke 后承）。** 从这里起，Kripke 模型仍由定义 1.1 的偏序、向上闭的原子赋值与定义 1.2 的迫真从句给出，只不再要求世界集有限。记 $\Gamma\models_{\mathrm K} C$，指对任意这样的模型 $\mathcal M$、任意世界 $w$，若 $w$ 迫真 $\Gamma$ 中每一公式，则 $w$ 迫真 $C$。在某一模型的某一世界迫真 $\Gamma$ 却不迫真 $C$，称它给出了这个后承的一个反例。

命题 1.4 的单调性证明对这一定义仍适用。它只依赖原子赋值向上闭和偏序的传递性：原子由赋值保证，合取与析取对子式递推，蕴涵从 $w$ 转到 $v\ge w$ 时只有检查范围缩小，没有用到世界数有限。第一章练习 1.5 关于终点的性质则需要模型有限；无限模型可能没有终点。

**定理 2.6（Kripke 可靠性）。** 对任意公式集 $\Gamma$ 与公式 $C$，若 $\Gamma\vdash C$，则 $\Gamma\models_{\mathrm K} C$。

**证明。** 对推导树的高度归纳，归纳断言同时适用于所有模型和所有世界。固定一个使结论上下文 $\Gamma$ 逐项迫真的世界 $w$，检查末步。

假设规则的结论本来就在 $\Gamma$ 中。合取引入要求同在 $w$ 迫真两支，合取消去取出同在 $w$ 的一支，析取引入选一支，均直接符合定义 1.2。若末步是 $\bot E$，上方树会使 $w\Vdash\bot$，这不可能，所以不存在满足结论上下文的这种 $w$。

对 $\to E$，归纳假设给出 $w\Vdash A\to B$ 且 $w\Vdash A$。$w\le w$ 保证蕴涵从句也检查 $w$，所以 $w\Vdash B$。对 $\to I$，原前提树的判断是 $\Gamma,A\vdash B$。任取 $v\ge w$ 且 $v\Vdash A$。由单调性，$v$ 还迫真每条旧假设；因而在 $v$ 可对上方树用归纳假设，得 $v\Vdash B$。这对每个后续 $v$ 都成立，正是 $w\Vdash A\to B$ 的定义。这里不能只在原来的 $w$ 检查上方推导，因为假设 $A$ 可能要到后续世界才成立。

对 $\vee E$，主支给出 $w\Vdash A\vee B$。若第一支迫真，则 $w$ 迫真 $\Gamma,A$，可对暂设 $A$ 的子树使用归纳假设，得 $w\Vdash C$。若第二支迫真，同样对暂设 $B$ 的树即可。至少一支可用，且所得结论均为 $C$。这覆盖了全部规则。

**例题 2.7（经典成立的链条不一定能写成树）。** 在单一世界的二值语义下，Peirce 式 $((p\to q)\to p)\to p$ 总为真：若 $p$ 真，外层后件便真；若 $p$ 假，$p\to q$ 真而 $p$ 假，外层前件为假。但是在本章的自然演绎中，它不是定理。

**解。** 取两个世界 $r<t$，令 $V(p)=\{t\}$，$V(q)=\varnothing$，其他原子也不分配给任何世界。$t$ 迫真 $p$ 而不迫真 $q$，所以从 $r,t$ 两处看，$p\to q$ 都有反例。因而 $(p\to q)\to p$ 在根 $r$ 迫真：没有一处后续迫真它的前件。但 $r$ 自己不迫真 $p$，所以 $r$ 就使外层蕴涵失败。由定理 2.6，不可能有无假设的推导。可将历史背景与 [Saul A. Kripke，《Semantical Analysis of Intuitionistic Logic I》](https://www.sciencedirect.com/science/article/pii/S0049237X08716859) 对读；本章只处理命题自然演绎的可靠性，下一章才证明反方向。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1**　构造 $(p\to(q\to r))\vdash (p\wedge q)\to r$ 以及 $((p\wedge q)\to r)\vdash p\to(q\to r)$ 的两棵推导。说明哪一步对应哪项临时假设的解除。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2**　只用定义 2.1 的规则，给出 $\neg(A\vee B)$ 与 $\neg A\wedge\neg B$ 的双向推导。指出在 $\vee E$ 的两支中如何得到同一个结论。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3**　给出一个有限 Kripke 模型反驳 $(p\to q)\vee(q\to p)$。再证明：若某个模型中 $\uparrow w$ 的任意两点都可比，则 $w$ 迫真该析取。区分“这段后续可比”与“整个模型线序”。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4**　设 $p_0,p_1,\ldots$ 互异，$\Gamma=\{p_0\}\cup\{p_i\to p_{i+1}:i\ge0\}$。对每个整数 $n\ge1$，给出 $\Gamma\vdash p_n$，并证明若子集 $\Gamma_0\subseteq\Gamma$ 可推出 $p_n$，它必须包含 $p_0$ 和最初的 $n$ 条蕴涵。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5**　证明 $A\to B\vdash\neg B\to\neg A$。再用一个两世界反例说明逆向规则不可用。可以尝试代入 $A=\neg\neg p$、$B=p$。

</div>
