# 第四十三章　类型怎样保证闭程序还能继续求值

把一个布尔值当成函数应用，表达式的外形符合上一章的原始语法，但求值没有合适的规则。在执行之前检查每个应用的两边，可以发现这种用法。还要证明检查结果能够跟随求值步骤，否则一次代换就可能把原先合格的程序变成用法不合格的程序。

本章先规定索引如何从类型上下文取类型，再证明重命名和代换在什么条件下保类型。最后，我们将这些规则读成一个可执行的类型检查过程，说明它接受什么，以及拒绝的精确含义。

## 43.1 上下文与局部规则

沿用[第四十二章](42_boolean_lambda_small_step_and_scope.md)的原始项、类型与按值求值关系。类型上下文 $\Gamma=(A_0,\ldots,A_{d-1})$ 是按最近绑定在前排列的有限类型表。$\Gamma[n]$ 是下标 $n$ 的类型，只在 $0\le n<d$ 时有定义。记 $C::\Gamma$ 为把新类型 $C$ 放到最前。判断式 $\Gamma\vdash t:A$ 表示该上下文中 $t$ 具有类型 $A$。

类型判断由如下规则生成。这里 $A,B$ 是类型，$s,t,u$ 是原始项。

$$
\frac{\Gamma[n]=A}{\Gamma\vdash\underline n:A}\qquad
\frac{}{\Gamma\vdash\mathsf{tt}:\mathsf B}\qquad
\frac{}{\Gamma\vdash\mathsf{ff}:\mathsf B}
$$

$$
\frac{A::\Gamma\vdash t:B}{\Gamma\vdash\lambda[A].t:A\to B}\qquad
\frac{\Gamma\vdash s:A\to B\quad\Gamma\vdash t:A}{\Gamma\vdash(s\,t):B}
$$

$$
\frac{\Gamma\vdash s:\mathsf B\quad\Gamma\vdash t:A\quad\Gamma\vdash u:A}
{\Gamma\vdash\mathsf{if}(s,t,u):A}.
$$

每种原始项的最外层语法决定了末条规则。于是从给定判断读取规则前提是合法的，例如应用可推出左项有一个函数类型、右项恰有其参数类型。按推导归纳，任何 $\Gamma\vdash t:A$ 都使 $t$ 在深度 $|\Gamma|$ 有作用域。变量规则保证索引有效，函数规则给函数体多一层，其他规则不改变所需深度。特别地，空上下文中可赋型的项自动为闭项。

**命题 43.1（值的类型形状）。** 若 $v$ 是值且 $\Gamma\vdash v:\mathsf B$，则 $v$ 是 $\mathsf{tt}$ 或 $\mathsf{ff}$。若 $\Gamma\vdash v:A\to B$，则 $v$ 为 $\lambda[A].t$，且 $A::\Gamma\vdash t:B$。

**证明。** 值只有两种布尔常量和函数三类写法。两常量的唯一类型规则给出 $\mathsf B$；函数的规则给出箭头类型。布尔和箭头由不同的类型构造形成。两个箭头类型相等时，它们的参数类型和返回类型分别相等，故函数的注解及函数体判断如所述。证毕。

## 43.2 代换前先核对新环境

**引理 43.2（有类型重命名与弱化）。** 给定索引映射 $\rho$ 和上下文 $\Gamma,\Delta$。若每当 $\Gamma[n]=A$ 都有 $\Delta[\rho(n)]=A$，那么由 $\Gamma\vdash t:B$ 可推出 $\Delta\vdash\operatorname{ren}_\rho(t):B$。特别地，对任意类型 $C$，有 $C::\Gamma\vdash \operatorname{wk}(t):B$。

**证明。** 按 $\Gamma\vdash t:B$ 的推导归纳。变量情形直接用假定的下标关系，两常量的规则不依赖上下文。应用的两个子判断分别适用归纳假设，再以应用规则合并。条件的判断项和两个分支也分别适用归纳假设，原检查中的布尔与分支同型条件仍在。若 $t=\lambda[C].u$，归纳所需的上下文是 $C::\Gamma$ 和 $C::\Delta$，映射为 $\rho^+$。索引 0 两边均指向 $C$。索引 $n+1$ 原指向 $\Gamma[n]$，映到 $\rho(n)+1$ 后指向 $\Delta[\rho(n)]$，二者同型。因此可对函数体使用归纳假设，再构造函数判断。弱化取 $\Delta=C::\Gamma$ 与 $\rho(n)=n+1$，立即满足前提。证毕。

**引理 43.3（有类型的同时代换）。** 设每个在 $\Gamma$ 中有定义的 $\Gamma[n]=A$ 都满足 $\Delta\vdash\sigma(n):A$。若 $\Gamma\vdash t:B$，则 $\Delta\vdash t[\sigma]:B$。

**证明。** 同样按类型推导归纳。变量恰由代换的前提得到新判断；常量原样可赋型。应用使用函数与实参的归纳假设，两者仍匹配在同一个参数类型上。条件使用三个归纳假设，再由条件规则得到原返回类型。函数情形设 $t=\lambda[C].u$，其前提为 $C::\Gamma\vdash u:D$。所需的同时代换是 $\sigma^+$，目标上下文为 $C::\Delta$。索引零代入 $\underline0$，在新上下文正有类型 $C$。索引 $n+1$ 原类型为 $\Gamma[n]$，而 $\sigma^+(n+1)=\operatorname{wk}(\sigma(n))$。由给定前提和引理 43.2 的弱化，它在 $C::\Delta$ 中仍有原类型。于是由归纳假设得到 $C::\Delta\vdash u[\sigma^+]:D$，再作函数引入完成。证毕。

这个引理直接给出求值使用的代换。若 $A::\Gamma\vdash t:B$ 且 $\Gamma\vdash v:A$，取 $\sigma_v(0)=v,\ \sigma_v(n+1)=\underline n$。索引零在新上下文由实参提供，从索引 $n+1$ 降到 $n$ 时类型恰为 $\Gamma[n]$。因此

$$
\Gamma\vdash t[v/0]:B.
$$

## 43.3 保持、进展与有限可达状态

**定理 43.4（类型保持）。** 若 $\Gamma\vdash t:A$ 且 $t\longrightarrow t'$，则 $\Gamma\vdash t':A$。

**证明。** 按一步求值的推导归纳。对于应用左侧的步，将应用判断按末规则拆成函数与实参判断。用归纳假设保持左侧的箭头类型，原右侧判断仍可用，再作应用。应用右侧的一步也一样，归纳假设保持实参类型，左侧的类型不变。若一步是 $((\lambda[B].u)\,v)\longrightarrow u[v/0]$，应用规则和函数规则给出 $B::\Gamma\vdash u:A$ 及 $\Gamma\vdash v:B$，所以代换结论给出 $\Gamma\vdash u[v/0]:A$。若条件的判断项走一步，由归纳假设仍具有布尔类型，原两分支保持共同类型 $A$。若一步是按布尔常量选择一个分支，原条件规则已经给出该分支的类型为 $A$。这些涵盖全部小步规则。证毕。

**定理 43.5（闭项进展）。** 若 $\varnothing\vdash t:A$，则 $t$ 是值，或者存在 $t'$ 使 $t\longrightarrow t'$。

**证明。** 按空上下文中的类型推导归纳。变量规则在空上下文无法使用。两个布尔常量和函数本身都是值。若是应用，两个子项均在空上下文中可赋型。先对左项用归纳假设，若能走，则整项向左侧走一步。若左项是值，它因具有箭头类型而必为函数，这是命题 43.1 的第二种情形。此时对右项应用归纳假设，若它能走，整项可以在右侧走；若已是值，可以执行参数代换。若是条件，对布尔判断项使用归纳假设。它要么能走，要么由值的类型形状是某个布尔常量，于是相应选支规则可用。证毕。

对从空上下文良型项出发的任意有限求值序列，反复使用保持定理可知每步之后类型仍为原类型。因此序列若到达一个没有下一步的项，进展定理迫使它是值，不能是堵住项。例如初始类型为 $\mathsf B$ 时，任何这样的最终值必为 $\mathsf{tt}$ 或 $\mathsf{ff}$。这条结论限制的是可达的终止状态。是否一定在有限时间到达某个值，需要另证所有这样的序列都有限。

## 43.4 用语法计算类型

类型规则还给出一个递归检查过程 $\operatorname{check}(\Gamma,t)$。它返回一个类型或拒绝。箭头类型的相等按两棵类型语法树逐项比较。

| 项的外形 | 递归检查及返回结果 |
| --- | --- |
| $\underline n$ | 索引有效时返回 $\Gamma[n]$，否则拒绝。 |
| $\mathsf{tt}$ 或 $\mathsf{ff}$ | 返回 $\mathsf B$。 |
| $\lambda[C].u$ | 在 $C::\Gamma$ 内检查 $u$，若返回 $D$ 则返回 $C\to D$。 |
| $(s\,t)$ | 检查 $s,t$，前者须返回 $C\to D$，后者须返回同一 $C$，成功时返回 $D$。 |
| $\mathsf{if}(s,t,u)$ | 检查三项，$s$ 须返回 $\mathsf B$，两分支须返回相同类型，成功时返回该类型。 |

一项所需的任一递归检查拒绝，或所列类型条件失配，整项即拒绝。对有限语法树递归必停。对每个项的结构归纳，检查返回 $A$ 时，可从子项推导和表中的条件组合同一条类型规则，构造 $\Gamma\vdash t:A$；反过来，若有此判断，读取它的末规则，各前提按归纳必使相应的子检查返回那些类型，也使本项成功并返回 $A$。变量和常量直接由类型规则给出这两个方向。故检查恰好识别可赋型的项，也证明固定上下文内同一项的类型唯一。

例如 $\mathsf{if}(\mathsf{tt},\mathsf{ff},(\mathsf{tt}\,\mathsf{ff}))$ 在运行时直接返回 $\mathsf{ff}$。静态检查仍会拒绝它，因为第三项的应用左侧没有箭头类型。拒绝在这里是说不存在所给规则下的类型推导。检查整个语法树，才使一次成功的检查能够保证任意后续求值步骤都满足保持与进展。

## 习题

<div data-mb-exercise="ch43-ex01">

**43.1** 在空上下文中用语法检查以下四个项，逐步写出类型表或指出拒绝的确切位置。它们是 $\lambda[\mathsf B].\lambda[\mathsf B].\underline1$，$\lambda[\mathsf B\to\mathsf B].\lambda[\mathsf B].(\underline1\,\underline0)$，$\lambda[\mathsf B].(\underline0\,\underline0)$ 及 $\lambda[\mathsf B].\lambda[\mathsf B].\underline2$。

</div>

<div data-mb-exercise="ch43-ex02">

**43.2** 取 $\Gamma=(\mathsf B)$、$C=\mathsf B\to\mathsf B$ 和 $v=\lambda[\mathsf B].\underline1$。给应用 $((\lambda[C].\lambda[\mathsf B].\underline1)\,v)$ 赋型，算出它的一步结果，并直接核对结果中的索引及类型。

</div>

<div data-mb-exercise="ch43-ex03">

**43.3** 在 $\Gamma=(\mathsf B)$ 中，检查 $\underline0$ 与 $\mathsf{if}(\underline0,\mathsf{tt},\mathsf{ff})$ 均有类型，说明它们为何没有求值步骤。再把第二项作为一个参数类型为 $\mathsf B$ 的函数体，应用于 $\mathsf{ff}$，列出求值结果。

</div>

<div data-mb-exercise="ch43-ex04">

**43.4** 设一个错误的检查器仅要求条件判断项为 $\mathsf B$，并把第一个分支的类型作为返回类型，漏掉分支同型检查。用 $s=\mathsf{if}(\mathsf{ff},\mathsf{tt},\lambda[\mathsf B].\underline0)$ 说明保持为何失败。再把 $s$ 用作另一个条件的判断项，使错误检查器通过但求值堵住。

</div>

<div data-mb-exercise="ch43-ex05">

**43.5** 设某个空上下文中类型为 $\mathsf B$ 的项在有限步后到达无下一步的项。根据本章结果，证明它只能是两个布尔常量之一。再用正文最后的例子说明，能在某次运行中返回布尔值为何仍不足以推断通过该静态检查。

</div>
