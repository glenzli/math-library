# 第四十五章　怎样逐节点核对一份自然演绎证明

桌上有一份 $P\lor Q$ 的证明。纸上写着两条支路，暂设 $P$ 时向右引入 $Q\lor P$，暂设 $Q$ 时向左引入 $Q\lor P$。两条支路都完成，便可以在外面使用 $Q\lor P$。如果把第二条支路的结论误写为 $P\lor Q$，每条支路单独看仍可能成立，整次析取消去却过不了关。要让程序发现这类错误，就得指定它在每个节点用哪张假设表、从子树取回什么，以及合并前必须比较哪些结论。

## 45.1 假设的位置跟着局部作用域走

[第七章](07_proof_objects_and_conjunction_elimination.md)用名字表示合取证明中的假设，[第八章](08_logical_disjunction_and_elimination.md)在两条支路中分别引入局部假设。检查器可以只记录每个假设在当前列表中的位置。约定把新假设放在表头，位置从零开始。若原表是 $[P]$，暂设 $Q$ 后得到 $[Q,P]$，此时位置 $0$ 指 $Q$，位置 $1$ 才指 $P$。离开这个局部推导，外层仍使用 $[P]$。

**定义 45.1（公式、语境与候选证明树）。** 公式集合 $\mathcal F$ 由原子 $p_i$（$i\in\mathbb N$）、常符号 $\bot$ 和三个二元构造 $A\land B$、$A\lor B$、$A\to B$ 生成，所有树均有限。记 $\neg A$ 为 $A\to\bot$。公式相等指构造、原子编号以及对应子树逐一相同。语境 $\Gamma\in\mathcal F^*$ 是有限公式列表，可以为空，也允许同一公式出现多次。$\Gamma_i$ 在 $0\le i<|\Gamma|$ 时表示位置 $i$ 的公式，$A::\Gamma$ 表示把 $A$ 放到表头。

记 $\mathcal T$ 为由下列构造生成的有限候选证明树集合。表中 $u,v,w$ 都是子树，$A,B$ 是写在节点上的公式，$i\in\mathbb N$。

| 节点 | 记录的操作 |
| --- | --- |
| $\mathsf{var}(i)$ | 引用当前语境的位置 $i$ |
| $\mathsf{lam}(A,u)$ | 暂设 $A$，在子树 $u$ 中推导后件 |
| $\mathsf{app}(u,v)$ | 将 $u$ 所证的蕴含应用于 $v$ 所证的前件 |
| $\mathsf{pair}(u,v)$ | 合并两份证据 |
| $\mathsf{fst}(u)$，$\mathsf{snd}(u)$ | 取出合取的左项、右项 |
| $\mathsf{inl}(B,u)$，$\mathsf{inr}(A,u)$ | 从一侧引入析取，并注明另一侧公式 |
| $\mathsf{case}(u,v,w)$ | 用 $u$ 所证析取的两项，分别在 $v,w$ 中作局部推导 |
| $\mathsf{abort}(A,u)$ | 从 $u$ 给出的矛盾推出指定公式 $A$ |

注释解决了单靠子树无法决定结论的问题。例如，给定 $u$ 所证的 $P$，向左引入可以得到 $P\lor Q$、$P\lor(P\land Q)$ 等不同的公式。其右项要由 $\mathsf{inl}$ 的注释指定。候选树的定义只要求节点构造和参数类型正确，因此允许越界的 $\mathsf{var}(i)$，也允许对子树给出的原子做投影。这些情形由后面的检查拒绝。

用 $\Gamma\vdash u:A$ 表示候选树 $u$ 在语境 $\Gamma$ 下是一份证明 $A$ 的推导。这个判断由以下规则生成。引用要求 $0\le i<|\Gamma|$，此时有 $\Gamma\vdash\mathsf{var}(i):\Gamma_i$。蕴含的引入和消去分别是

$$
\frac{A::\Gamma\vdash u:B}{\Gamma\vdash\mathsf{lam}(A,u):A\to B},
\qquad
\frac{\Gamma\vdash u:A\to B\qquad\Gamma\vdash v:A}
     {\Gamma\vdash\mathsf{app}(u,v):B}.
$$

合取把两项保存在同一节点，两个投影各保留其中一项。

$$
\frac{\Gamma\vdash u:A\qquad\Gamma\vdash v:B}
     {\Gamma\vdash\mathsf{pair}(u,v):A\land B},
\qquad
\frac{\Gamma\vdash u:A\land B}{\Gamma\vdash\mathsf{fst}(u):A},
\qquad
\frac{\Gamma\vdash u:A\land B}{\Gamma\vdash\mathsf{snd}(u):B}.
$$

析取的两种引入各有一个前提。消去的两条支路分别在自己的语境中完成，汇合时共享同一结论 $C$。

$$
\frac{\Gamma\vdash u:A}{\Gamma\vdash\mathsf{inl}(B,u):A\lor B},
\qquad
\frac{\Gamma\vdash u:B}{\Gamma\vdash\mathsf{inr}(A,u):A\lor B},
$$

$$
\frac{\Gamma\vdash u:A\lor B\qquad A::\Gamma\vdash v:C
      \qquad B::\Gamma\vdash w:C}
     {\Gamma\vdash\mathsf{case}(u,v,w):C}.
$$

最后，若 $\Gamma\vdash u:\bot$，对给定的 $A$ 有 $\Gamma\vdash\mathsf{abort}(A,u):A$。每个判断都要有一棵依照这些规则搭出的有限推导。空语境中的假设表没有任何条目，引用规则在此无法应用。在 $\mathsf{lam}$ 和 $\mathsf{case}$ 外面，结论使用原语境，临时假设各自留在引入它的子树中。

## 45.2 从子树算出结论，再核对目标

给定语境和候选树，先问它能推出哪条公式。定义递归函数

$$
\mathsf{syn}:\mathcal F^*\times\mathcal T\longrightarrow
\mathcal F\sqcup\{\mathsf{err}\},
$$

其中 $\mathsf{err}$ 是一个额外的失败值。下表写出各节点的成功条件及返回值。每行列出的条件必须全部满足。任何必需的子调用失败，或者结果形状及等式不符，本次调用就返回 $\mathsf{err}$。

| 待检查节点 | 子树返回值与其他条件 | 返回公式 |
| --- | --- | --- |
| $\mathsf{var}(i)$ | $i<\lvert\Gamma\rvert$ | $\Gamma_i$ |
| $\mathsf{lam}(A,u)$ | $\mathsf{syn}(A::\Gamma,u)=B$ | $A\to B$ |
| $\mathsf{app}(u,v)$ | $\mathsf{syn}(\Gamma,u)=A\to B$ 且 $\mathsf{syn}(\Gamma,v)=A$ | $B$ |
| $\mathsf{pair}(u,v)$ | $\mathsf{syn}(\Gamma,u)=A$ 且 $\mathsf{syn}(\Gamma,v)=B$ | $A\land B$ |
| $\mathsf{fst}(u)$，$\mathsf{snd}(u)$ | $\mathsf{syn}(\Gamma,u)=A\land B$ | 分别为 $A$，$B$ |
| $\mathsf{inl}(B,u)$ | $\mathsf{syn}(\Gamma,u)=A$ | $A\lor B$ |
| $\mathsf{inr}(A,u)$ | $\mathsf{syn}(\Gamma,u)=B$ | $A\lor B$ |
| $\mathsf{case}(u,v,w)$ | $\mathsf{syn}(\Gamma,u)=A\lor B$，$\mathsf{syn}(A::\Gamma,v)=C$，$\mathsf{syn}(B::\Gamma,w)=C$ | $C$ |
| $\mathsf{abort}(A,u)$ | $\mathsf{syn}(\Gamma,u)=\bot$ | $A$ |

表中的 $A,B,C$ 都表示公式。应用节点先算出蕴含，再比较实参的公式与它给定的前件。分支节点先从析取取出 $A,B$，再用对应的扩展语境检查各支，最后比较两条支路返回的公式树。公式树的比较逐层进行，原子处比较编号，遇不同构造立即判为不等，因此对有限公式必定终止。每次递归调用处理的候选树都是原树的真子树，节点数严格减少。引用时做有界列表查找，所以 $\mathsf{syn}$ 对所有候选树和有限语境都有结果。

若外部指定的目标为 $D\in\mathcal F$，定义检查函数 $\mathsf{chk}:\mathcal F^*\times\mathcal T\times\mathcal F\to\{0,1\}$，在 $\mathsf{syn}(\Gamma,u)=D$ 时返回 $1$，其他情形返回 $0$。后一次比较把检查结果绑回原问题要求的公式。

**例 45.2（手算一次析取交换的检查）。** 令 $P,Q$ 是两个不同的原子，取目标 $D=(P\lor Q)\to(Q\lor P)$，候选树为

$$
t=\mathsf{lam}\bigl(P\lor Q,\ \mathsf{case}(\mathsf{var}(0),
     \mathsf{inr}(Q,\mathsf{var}(0)),\ \mathsf{inl}(P,\mathsf{var}(0)))\bigr).
$$

从空语境开始。外层 $\mathsf{lam}$ 让 $\mathsf{case}$ 在 $[P\lor Q]$ 中检查，析取证据 $\mathsf{var}(0)$ 返回 $P\lor Q$。左支的语境是 $[P,P\lor Q]$，子叶取到 $P$，所以 $\mathsf{inr}$ 返回 $Q\lor P$。右支在 $[Q,P\lor Q]$ 中取到 $Q$，$\mathsf{inl}$ 也返回 $Q\lor P$。汇合成功，然后外层在空语境下返回 $D$，故 $\mathsf{chk}([],t,D)=1$。

只保留 $\mathsf{case}$ 子树直接在空语境下检查时，检查器在读取析取证据的第一个 $\mathsf{var}(0)$ 就会遇到越界。若保留整棵树，却把左支子叶改成 $\mathsf{var}(1)$，左支就会返回 $Q\lor(P\lor Q)$，和右支的 $Q\lor P$ 无法汇合。若只把外部目标换成 $(P\lor Q)\to(P\lor Q)$，整棵 $t$ 的推断仍会结束，但返回值与目标不同。这个新目标可以由另一棵树 $\mathsf{lam}(P\lor Q,\mathsf{var}(0))$ 认证。

## 45.3 检查成功恰好对应给定树上的推导

递归表贴近推理规则，但其中也有需要证明的选择。例如 $\mathsf{app}$ 总是先从函数子树取得前件的公式，这会不会错过一份合法推导？解决这个问题需要同时检查两个方向。

**定理 45.3（带注释推导的检查正确性）。** 对任意 $\Gamma\in\mathcal F^*$、$t\in\mathcal T$ 和 $D\in\mathcal F$，

$$
\mathsf{chk}(\Gamma,t,D)=1
\quad\Longleftrightarrow\quad
\Gamma\vdash t:D.
$$

特别地，给定 $\Gamma,t$，至多有一个 $D$ 使这个判断成立。

**证明。** 由 $\mathsf{chk}$ 的定义，只需证明 $\mathsf{syn}(\Gamma,t)=D$ 当且仅当 $\Gamma\vdash t:D$。对 $t$ 的结构归纳，每棵真子树的归纳假设适用于任意语境和返回公式。

- 若 $t=\mathsf{var}(i)$，检查成功恰好要求 $i<|\Gamma|$ 且 $D=\Gamma_i$，这也是引用规则的条件。
- 若 $t=\mathsf{lam}(A,u)$，返回 $D$ 恰好要求存在 $B$ 使 $D=A\to B$，且子调用在 $A::\Gamma$ 中返回 $B$。归纳假设把后一个条件等价为 $A::\Gamma\vdash u:B$，这恰是蕴含引入的前提。反向从推导末端的蕴含引入可读出这个 $B$。
- 对 $t=\mathsf{app}(u,v)$，返回 $D$ 等价于存在 $A$，使两次子调用分别返回 $A\to D$ 和 $A$。用归纳假设，这等价于取得蕴含消去的两个前提。当已有这一规则的推导时，第一个子调用必返回该推导所用的 $A\to D$，所以第二个子调用用来比较的前件恰是推导中的 $A$。
- 对 $\mathsf{pair}(u,v)$，返回 $D$ 的充要条件是两棵子树分别返回 $A,B$，且 $D=A\land B$。两项子调用经归纳假设正对应合取引入的两项前提。对 $\mathsf{fst}(u)$，条件是子调用返回 $D\land B$（某个 $B$）。对 $\mathsf{snd}(u)$，条件是返回 $A\land D$（某个 $A$）。各用一次归纳假设，分别得到左投影和右投影的前提。
- 对 $\mathsf{inl}(B,u)$，条件是子调用返回某个 $A$ 且 $D=A\lor B$。对 $\mathsf{inr}(A,u)$，条件是子调用返回某个 $B$ 且 $D=A\lor B$。经归纳假设，这分别给出左右引入规则的前提，另一侧由树上的注释确定。
- 对 $\mathsf{case}(u,v,w)$，返回 $D$ 恰好要求先在 $\Gamma$ 中得到 $A\lor B$，再在 $A::\Gamma$ 和 $B::\Gamma$ 中都得到 $D$。三次应用归纳假设后，得到析取消去的三项前提。反向读取推导的末条规则时，共同结论已经是同一公式 $D$，故比较通过。
- 对 $\mathsf{abort}(A,u)$，条件是子调用返回 $\bot$ 且 $D=A$，归纳假设把子调用的条件换成 $\Gamma\vdash u:\bot$，这正是矛盾消去的前提，结论由注释固定。

每种树形都只有对应的末条规则，故这些条件也覆盖可能的全部推导。最后，$\mathsf{syn}$ 对固定的 $\Gamma,t$ 只返回一个值。若有两个公式各有一份以 $t$ 为证的推导，它们必须等于这同一个返回值。

这里检查的是已经交来的树。寻找一棵能证明 $D$ 的树，需要另行确定引用、临时假设和每次消去哪条公式。[第一章](01_paper_proof_to_lean.md)中，Lean 策略构造证明项，内核检查得到的项是否具有所声明的类型。第五、六章中的依赖类型和等式传输需要更多规则，以下语义证明仅使用定义 45.1 中的命题构造。

## 45.4 每个通过的推导在有限 Kripke 模型中保真

检查与推导一致之后，还要问规则能保证结论在什么意义下成立。沿用[第十章](10_decidability_classical_logic_and_kripke_examples.md)的有限 Kripke 语义。取任一有限非空偏序 $(W,\le)$，给每个原子 $p_i$ 指派一个向上封闭的子集 $V_i\subseteq W$，定义 $x\Vdash p_i$ 当且仅当 $x\in V_i$。没有状态迫真 $\bot$。合取在 $x$ 迫真要求两项都在 $x$ 迫真，析取要求至少一项在 $x$ 迫真。$x\Vdash A\to B$ 要求每个 $y\ge x$ 若迫真 $A$ 也迫真 $B$。记 $x\Vdash\Gamma$ 为 $\Gamma$ 中每一项均在 $x$ 迫真，空表在每个状态都满足。

**引理 45.4（迫真随状态上升保持）。** 在任一这样的模型中，对任意 $x\le y$ 和任意公式 $A\in\mathcal F$，若 $x\Vdash A$，则 $y\Vdash A$。

**证明。** 对 $A$ 的结构归纳。原子情形由 $V_i$ 向上封闭得到，$\bot$ 没有满足前提的状态。合取的两项分别用归纳假设，析取选在 $x$ 已迫真的那一项用归纳假设。若 $A=B\to C$ 且 $x\Vdash B\to C$，任取 $z\ge y$ 且 $z\Vdash B$。由于 $x\le y\le z$，可把 $z$ 代入 $x$ 处蕴含的定义，得到 $z\Vdash C$。这就给出 $y\Vdash B\to C$。

**定理 45.5（有限 Kripke 保真）。** 若 $\Gamma\in\mathcal F^*$、$t\in\mathcal T$、$D\in\mathcal F$ 满足 $\mathsf{chk}(\Gamma,t,D)=1$，则在上述任一模型的任一状态 $x$，由 $x\Vdash\Gamma$ 可推出 $x\Vdash D$。

**证明。** 用定理 45.3 得到 $\Gamma\vdash t:D$，对这份有限推导归纳。每项归纳假设都可用于该前提语境所满足的任意状态。固定一个满足结论语境的状态 $x$，按末条规则核对。

- 引用时目标是 $\Gamma_i$，由 $x\Vdash\Gamma$ 得到。
- 蕴含引入时，任意取 $y\ge x$ 满足 $y\Vdash A$。由引理 45.4，$y\Vdash\Gamma$，所以 $y\Vdash A::\Gamma$。对子推导应用归纳假设得到 $y\Vdash B$，即 $x\Vdash A\to B$。蕴含消去时两项归纳假设给出 $x\Vdash A\to B$ 和 $x\Vdash A$，在蕴含定义中取 $y=x$，得到 $x\Vdash B$。
- 合取引入时，两棵子推导分别给 $x\Vdash A$ 和 $x\Vdash B$，故 $x\Vdash A\land B$。合取消去时，归纳假设得到 $x\Vdash A\land B$，取出规则指定的分量即可。
- 对左、右析取引入，归纳假设分别给出 $x\Vdash A$ 或 $x\Vdash B$，各自足以推出 $x\Vdash A\lor B$。对析取消去，第一项归纳假设给出 $x\Vdash A\lor B$。若 $x\Vdash A$，用左支在 $x\Vdash A::\Gamma$ 时得到 $x\Vdash D$。若 $x\Vdash B$，用右支在 $x\Vdash B::\Gamma$ 时也得到 $x\Vdash D$。
- 矛盾消去时，若有状态满足语境，子推导的归纳假设会使该状态迫真 $\bot$。定义排除了这种状态，故在每个状态处，从满足语境到迫真结论的蕴含成立。

**例 45.6（只有两个分支，还缺一份析取证明）。** 有人想证明 $(P\to R)\to((\neg P\to R)\to R)$，为此准备了从 $P$ 推出 $R$ 和从 $\neg P$ 推出 $R$ 的两条推导，再直接合并。按二值真值表，当 $R$ 为真，整式为真。当 $R$ 为假，$P$ 为真使 $P\to R$ 为假，$P$ 为假则使 $\neg P\to R$ 为假，两种情形也都使整式为真。

但取两个状态 $x<y$，令两个不同原子 $P,R$ 都只在 $y$ 迫真。两个状态均迫真 $P\to R$，因为只要某个状态迫真 $P$，它也迫真 $R$。两个状态都不迫真 $\neg P$，因为它们都可以用迫真 $P$ 的状态 $y$ 来检验该否定（对 $y$ 本身用 $y\le y$）。所以 $x\Vdash\neg P\to R$，而 $x\nVdash R$。在两层蕴含中都取检验状态为 $x$，可见整式在 $x$ 不迫真。定理 45.5 排除了空语境下通过检查的候选树。这里缺的正是 $\mathsf{case}$ 的第一棵子树，它必须给出析取本身的证明。

检查器总能结束，是因为它只沿有限的树递归。许多可检查算法的递归调用却不直接落在输入的一棵真子树上，这时需要为每次调用找一个严格减少的量。参见[第十一章](11_well_founded_recursion_and_decreasing_measures.md)。

## 习题

[查看本章题解](SOLUTIONS.md#第四十五章)

<div data-mb-exercise="ch45-ex01">

**练习 45.1**　设 $P,Q$ 是两个不同的原子。从空语境推断 $\mathsf{lam}(P,\mathsf{lam}(Q,\mathsf{var}(1)))$ 的公式。在树的其他部分固定时，把最内层的 $1$ 分别改为 $0$ 和 $2$。写出读到假设引用时的语境，并判断三棵树中哪些能通过目标 $P\to(Q\to P)$ 的检查。

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2**　令 $P,Q,R$ 是三个不同的原子。从空语境写一份证书证明 $(P\land(P\to Q))\to(Q\lor R)$，列出每一个节点推断的公式。保持已证明 $Q$ 的子树不变，只把析取引入改成从右侧引入、注释仍为 $R$。新树能推断出什么公式？对原目标的最后一次比较结果如何？

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3**　取互异原子 $P,Q,R$ 和语境 $\Gamma=[P\lor Q,P\to R,Q\to R]$。写一棵以 $\mathsf{case}$ 为根的树证明 $R$，明确两条支路中所用假设的编号。若把左支整棵子树原样搬到右支，指出在哪次比较时失败。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4**　取互异原子 $P,Q$。若把 $\mathsf{case}$ 改成只要两条支路都推断出公式就返回左支的公式，构造一棵在 $[P\lor Q]$ 中会被这个检查器接受为 $P$ 的树。给出一个单状态 Kripke 模型，检验这次接受是否仍保证保真。

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5**　取互异原子 $P,Q$。从空语境构造 $(P\to\bot)\to(P\to Q)$ 的证书，明确哪个子调用必须返回 $\bot$。若在该树的最外层把 $P\to\bot$ 改成 $P\to Q$，其余节点不动，在哪里会失败？按蕴含的语义定义判断修改后的目标 $(P\to Q)\to(P\to Q)$ 是否在任一有限 Kripke 模型的任一状态迫真，再给出该目标的一份证书。

</div>
