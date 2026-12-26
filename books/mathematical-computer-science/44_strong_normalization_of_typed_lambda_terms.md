# 第四十四章　有类型的布尔函数为什么每条归约路都走得完

把 $I=\lambda[\mathsf B].\underline0$ 放进另一个函数，得到 $F=\lambda[\mathsf B].(I\,\underline0)$。按[第四十二章](42_boolean_lambda_small_step_and_scope.md)的按值规则，$F$ 已经是值。若允许在函数体内替换实参，$F$ 还可走一步，化成 $\lambda[\mathsf B].\underline0$。两项在[第四十三章](43_static_type_safety_and_checking.md)的空上下文中都具有类型 $\mathsf B\to\mathsf B$。

类型保持与进展告诉我们，闭项按值计算时，每个可达状态都有下一步或已经是值。一连串合法步骤仍可能无限继续。现在把可以走的步扩大到整棵项树，问一个更强的问题：给定一个可赋型的项，不论先选哪一处归约，是否总会停？

## 44.1 在任意子项处归约

沿用第四十二章的有限原始项、索引和避免捕获的代换。记 $t\rightsquigarrow t'$ 为由以下三条根规则及相容规则生成的一步**全归约**。

$$
\begin{aligned}
((\lambda[A].b)\,a)&\rightsquigarrow b[a/0],\
\mathsf{if}(\mathsf{tt},p,q)&\rightsquigarrow p,\
\mathsf{if}(\mathsf{ff},p,q)&\rightsquigarrow q.
\end{aligned}
$$

相容规则允许在应用的任一子项、条件的任一子项以及函数体内走一步，保留外面的构造及其余子项。第一条是 $\beta$ 归约，参数 $a$ 可以是任意原始项。按值求值的每一步都包含在 $\rightsquigarrow$ 中，因为它的根规则都在这里，其上下文限制只缩小了可走的位置。开头的 $F\rightsquigarrow I$ 使用函数体内的一次 $\beta$ 归约。

没有全归约后继的项称为**正规形**。若不存在从 $t$ 出发的无限链 $t=t_0\rightsquigarrow t_1\rightsquigarrow\cdots$，称 $t$ **强规范化**，记作 $t\in\mathrm{SN}$。第四十二章的原始项 $\Omega=(D\,D)$ 满足 $\Omega\rightsquigarrow\Omega$。因此 $\mathsf{if}(\mathsf{tt},\mathsf{ff},\Omega)$ 既能一步到正规形 $\mathsf{ff}$，也能每次选择在第三个子项归约，得到无限链。到达正规形的某条有限路线无法保证所有路线都有限。

**引理 44.1（全归约保类型，强规范化项有有限归约高度）。** 若 $\Gamma\vdash t:A$ 且 $t\rightsquigarrow t'$，则 $\Gamma\vdash t':A$。任意原始项 $t$ 属于 $\mathrm{SN}$ 当且仅当它的每个一步后继属于 $\mathrm{SN}$。对 $t\in\mathrm{SN}$，从 $t$ 出发的有限归约链的长度有最大值 $h(t)\in\mathbb N$。若 $t\rightsquigarrow t'$，则 $h(t')<h(t)$。

**证明。** 按一步规则归纳。根处的 $\beta$ 步使用第四十三章引理 43.3，取同时代换在 0 处为实参，其余索引各减一。该引理对任意同型实参成立。根处的选支沿用条件类型规则中所选分支的类型。对相容步，将外层构造的类型判断拆开；在应用的一侧或条件的一项用归纳假设保持其子项类型，再按原规则合成。函数体的步在添加参数类型后的上下文内应用归纳假设，再用函数引入规则。

若某个后继有无限链，可在链首接上原来的一步。反过来，任意无限链的第二项就是一个有无限链的后继。每棵项树只有有限个位置，每处至多匹配一条根规则，因此一步后继有限。若 $t$ 的有限归约链长度无界，那么至少有一个后继的有限链长度无界，否则有限个后继的长度界加一便是 $t$ 的长度界。每次按原项树的位置顺序选取第一个长度无界的后继，便可构造无限链。故强规范化时长度有界；零步链总存在，因而有最大长度。给从 $t'$ 出发的最长链在前面接一步，得 $h(t)\ge 1+h(t')$。正规形的高度为零。证毕。

不能直接用项树大小充当这个高度。取 $G=\lambda[\mathsf B\to\mathsf B].\lambda[\mathsf B].(\underline1\,(\underline1\,\underline0))$。在 $(G\,F)$ 根处归约，得到 $\lambda[\mathsf B].(F\,(F\,\underline0))$。$F$ 中的绑定仍然各在本地，原来只写了一份的实参现在有了两份。每个项构造记为一个节点时，应用从 13 个节点变为 14 个。需要找到一种能管住这类代换的性质。

## 44.2 代换怎样跟随归约

在函数体内走一步后，再给函数传参，与先传参再在对应位置走一步，应得到相同的式子。证明这个事实需要核对移位。记 $a::\sigma$ 为在 0 处取 $a$、在 $n+1$ 处取 $\sigma(n)$ 的同时代换，另记 $\iota(n)=\underline n$。于是 $t[a/0]=t[a::\iota]$。本节各式在所有原始项上成立。

**引理 44.2（代换复合与一步归约）。** 给定原始项 $t,a$ 与同时代换 $\sigma,\tau$，有

$$
(t[\sigma])[\tau]=t[n\mapsto\sigma(n)[\tau]],
\qquad
(t[\sigma^+])[a/0]=t[a::\sigma].
$$

若 $t\rightsquigarrow t'$，则 $t[\sigma]\rightsquigarrow t'[\sigma]$。因此若某个 $t[\sigma]$ 属于 $\mathrm{SN}$，则 $t$ 属于 $\mathrm{SN}$。

**证明。** 先核对重命名与代换的两种混合式。对任意索引映射 $\rho,\eta$，按项的结构归纳有 $\operatorname{ren}_\rho(\operatorname{ren}_\eta(t))=\operatorname{ren}_{\rho\circ\eta}(t)$，因为两次提升的复合在 0 处仍取 0，在 $n+1$ 处取 $\rho(\eta(n))+1$。令 $S(n)=n+1$。由 $\rho^+\circ S=S\circ\rho$，得到

$$
\operatorname{ren}_{\rho^+}(\operatorname{wk}(v))
=\operatorname{wk}(\operatorname{ren}_\rho(v)).
$$

按项的结构归纳还得到

$$
\begin{aligned}
(\operatorname{ren}_\rho(t))[\tau]&=t[n\mapsto\tau(\rho(n))],\\
\operatorname{ren}_\rho(t[\sigma])&=t[n\mapsto\operatorname{ren}_\rho(\sigma(n))].
\end{aligned}
$$

两式在变量上直接读出两边的值，在常量上两边都保留原项，在应用和条件上分别对各子项使用归纳假设。在函数体内，第一式左侧用 $\rho^+$ 和 $\tau^+$，故代换在 0 处取 $\underline0$，在 $n+1$ 处取 $\operatorname{wk}(\tau(\rho(n)))$，恰为右侧代换的提升。第二式的函数体在 0 处也取 $\underline0$，在 $n+1$ 处取 $\operatorname{ren}_{\rho^+}(\operatorname{wk}(\sigma(n)))$，由上式正是右侧代换的提升值。

取 $\rho=S$，这两条混合式给出
$(\operatorname{wk}(v))[\tau^+]=v[n\mapsto\operatorname{wk}(\tau(n))]=\operatorname{wk}(v[\tau])$。
现在对第一条代换复合式作结构归纳。变量、常量和应用、条件直接由递归规则处理。穿过函数时须比较 $n\mapsto\sigma^+(n)[\tau^+]$ 与 $n\mapsto\sigma(n)[\tau]$ 的提升。两者在 0 处取 $\underline0$，在 $n+1$ 处分别取 $(\operatorname{wk}(\sigma(n)))[\tau^+]$ 与 $\operatorname{wk}(\sigma(n)[\tau])$，已证两者相等。又因 $\iota^+=\iota$，按结构归纳有 $v[\iota]=v$。第一条混合式给出 $(\operatorname{wk}(v))[a/0]=v[\iota]=v$。将 $\sigma^+$ 和 $a::\iota$ 代入复合式，在 0 处得到 $a$，在 $n+1$ 处得到原来的 $\sigma(n)$，这就是第二条代换式。

对归约作规则归纳。原步若为根处 $\beta$，代换后的左侧在根处收缩成 $(b[\sigma^+])[a[\sigma]/0]=b[a[\sigma]::\sigma]$。原步的右侧先收缩再代换得到 $(b[a/0])[\sigma]$，由复合式也是 $b[a[\sigma]::\sigma]$。两条根处选支保持不变，因为代换保留布尔常量。应用和条件的相容步直接沿相应子项应用归纳假设，函数体内使用提升后的 $\sigma^+$。于是原项的无限链若存在，就能在每一项施加同一个代换，得到代换后项的无限链。即使一步的两端恰巧相同，已构造的仍是该规则允许的一步。证毕。

## 44.3 一个函数要经得起哪些输入

仅知道函数与参数各自强规范化，尚未得到它们的应用强规范化。原始项 $D$ 的函数体 $(\underline0\,\underline0)$ 无步可走，所以 $D$ 本身已经是正规形，但 $(D\,D)$ 会无限归约。用类型来规定参数必须通过的检验，可以把应用所需的性质放进函数类型的定义。

Tait 的可归约性方法从类型的结构给出检验。对每个类型 $A$，在**所有原始项**中递归定义可归约项的集合 $\mathcal R_A$。

$$
\mathcal R_{\mathsf B}=\mathrm{SN},
\qquad
\mathcal R_{A\to B}=\{s\mid \forall a\in\mathcal R_A,\ (s\,a)\in\mathcal R_B\}.
$$

这个定义按有限类型树递归。$\mathcal R_A$ 的记号只表示所列归约性质，可赋型性仍用 $\Gamma\vdash t:A$ 表示。比如 $\underline0$ 在原始语法上没有后继，这个事实不取决于它在哪张上下文中查类型。证明中把变量、应用和条件都称为**中性项**，按最外层形状判定，其中可以有可收缩式。中性项用作函数时，应用的根处不会立即出现 $\beta$ 步。

**引理 44.3（可归约项的三条性质）。** 对每个类型 $A$，

1. 若 $s\in\mathcal R_A$，则 $s\in\mathrm{SN}$。
2. 若 $s\in\mathcal R_A$ 且 $s\rightsquigarrow s'$，则 $s'\in\mathcal R_A$。
3. 若 $s$ 是中性项，且每个一步后继都属于 $\mathcal R_A$，则 $s\in\mathcal R_A$。

**证明。** 对类型结构同时归纳。基类型 $\mathsf B$ 处，第一条由定义得到，第二、三条来自引理 44.1 关于强规范化后继的刻画。

设类型为 $A\to B$，三条性质已在 $A,B$ 成立。为证第一条，选 $\underline0$ 作为测试参数。变量是中性且无后继，由 $A$ 的第三条性质，$\underline0\in\mathcal R_A$。若 $s\in\mathcal R_{A\to B}$，则 $(s\,\underline0)\in\mathcal R_B$，由 $B$ 的第一条性质，该应用强规范化。$s$ 的任何无限链都可沿应用左侧成为这项的无限链，所以 $s$ 强规范化。

为证第二条，任取 $a\in\mathcal R_A$。有 $(s\,a)\in\mathcal R_B$ 及 $(s\,a)\rightsquigarrow(s'\,a)$，由 $B$ 的第二条性质，$(s'\,a)\in\mathcal R_B$，这对每个测试参数都成立。

为证第三条，设中性项 $s$ 的每个后继 $s'$ 都属于 $\mathcal R_{A\to B}$。任取 $a\in\mathcal R_A$，以有限高度 $h(a)$ 归纳证明 $(s\,a)\in\mathcal R_B$。该高度存在，因为 $A$ 的第一条性质使 $a$ 强规范化。由于 $s$ 的最外层不是函数抽象，应用的后继只有两类。$(s'\,a)$ 属于 $\mathcal R_B$，因为 $s'$ 已满足箭头类型的要求。$(s\,a')$ 也属于 $\mathcal R_B$，因为 $A$ 的第二条性质给 $a'\in\mathcal R_A$，且 $h(a')<h(a)$，可用高度归纳。$(s\,a)$ 本身是中性项，故 $B$ 的第三条性质给出所求。综上，$s$ 满足 $\mathcal R_{A\to B}$ 的定义。证毕。

变量属于每个 $\mathcal R_A$。布尔常量也没有归约后继，因而属于 $\mathcal R_{\mathsf B}$。接下来要证函数与条件这两类构造能把各子项的保证合成起来。

**引理 44.4（函数与条件的可归约性）。** 若对任意 $a\in\mathcal R_A$ 都有 $b[a/0]\in\mathcal R_B$，则 $\lambda[A].b\in\mathcal R_{A\to B}$。若 $s\in\mathcal R_{\mathsf B}$ 且 $p,q\in\mathcal R_C$，则 $\mathsf{if}(s,p,q)\in\mathcal R_C$。

**证明。** 对函数，取测试参数 $\underline0\in\mathcal R_A$，由前提与引理 44.3 得 $b[\underline0/0]\in\mathrm{SN}$。由引理 44.2 反推 $b\in\mathrm{SN}$。对任意测试参数 $a\in\mathcal R_A$，以 $h(b)+h(a)$ 归纳证明 $((\lambda[A].b)\,a)\in\mathcal R_B$，其中归纳命题对所有满足前提的函数体与测试参数成立。这个应用是中性项，检查其全部后继即可。根处收缩的后继 $b[a/0]$ 由前提保证。若函数体走到 $b'$，对每个测试参数 $w\in\mathcal R_A$，引理 44.2 给出 $b[w/0]\rightsquigarrow b'[w/0]$，再由可归约项对一步封闭得到 $b'[w/0]\in\mathcal R_B$。于是 $b'$ 继承了量化的前提，且 $h(b')<h(b)$。若参数走到 $a'$，则 $a'\in\mathcal R_A$ 且 $h(a')<h(a)$。后两类后继由高度归纳得到可归约性，再用引理 44.3 的第三条性质推出当前应用的可归约性。

对条件，用 $h(s)+h(p)+h(q)$ 归纳。这三个高度由引理 44.3 的第一条性质保证。若一步在根处选支，后继是已在 $\mathcal R_C$ 中的 $p$ 或 $q$。若一步进入任何子项，该子项凭第二条性质仍在原来的可归约集合中，其高度下降，其余两项不变，故可用归纳假设。所有后继均在 $\mathcal R_C$，而条件是中性项，第三条性质给出结论。证毕。

## 44.4 从代换实例回到开项和闭项

给变量代入任何符合测试要求的项，再看整个式子是否仍通过测试。这样的归纳陈述允许在进入函数时任意挑选一项当作新增参数。

**定理 44.5（基本引理与强规范化）。** 若 $\Gamma\vdash t:A$，且同时代换 $\sigma$ 满足对每个 $\Gamma[n]=C$ 均有 $\sigma(n)\in\mathcal R_C$，则 $t[\sigma]\in\mathcal R_A$。特别地，对任意上下文 $\Gamma$，每个 $\Gamma\vdash t:A$ 的项均强规范化。

**证明。** 对类型推导归纳。变量直接用代换的前提；两个布尔常量由归约高度为零进入 $\mathcal R_{\mathsf B}$。应用使用两个归纳假设，左侧满足箭头类型的检验，右侧给出它所需的测试参数。条件对三个子项用归纳假设，再用引理 44.4 的条件结论。

对函数 $t=\lambda[C].b$，函数体的类型判断为 $C::\Gamma\vdash b:D$。任取 $a\in\mathcal R_C$，$a::\sigma$ 满足函数体的代换前提，因为索引 0 对应参数 $a$，索引 $n+1$ 沿用 $\sigma(n)$。由归纳假设 $b[a::\sigma]\in\mathcal R_D$。引理 44.2 把此项写成 $(b[\sigma^+])[a/0]$。因此代换后的函数体 $b[\sigma^+]$ 对每个测试参数都满足引理 44.4 的函数前提，得到 $\lambda[C].b[\sigma^+]\in\mathcal R_{C\to D}$，正是 $t[\sigma]$ 的结论。

最后取恒等代换 $\iota$。每个在上下文中有效的变量都属于其指定类型的可归约集合，故 $t=t[\iota]\in\mathcal R_A$。由引理 44.3 的第一条性质，$t$ 强规范化。这个选择在空上下文以及有任意有限个自由变量的上下文中都可使用。证毕。

**推论 44.6（闭项按值求值终止）。** 若 $\varnothing\vdash t:A$，则第四十二章的按值求值在有限步后停在一个类型为 $A$ 的值。若 $A=\mathsf B$，这个值是 $\mathsf{tt}$ 或 $\mathsf{ff}$。

**证明。** 按值求值的每步都是全归约的一步，由定理 44.5 与引理 44.1，求值步骤数至多是 $h(t)$。沿这些步用定理 43.4 保持闭项的原类型。在没有下一步的位置，定理 43.5 保证当前项是值。布尔类型的值由命题 43.1 给出形状。证毕。

例如，具有类型 $\mathsf B$ 的开项 $\mathsf{if}(\underline0,\mathsf{tt},\mathsf{ff})$ 在上下文 $(\mathsf B)$ 中已经是正规形。选好一个布尔常量代入后，条件才会执行选支。强规范化适用于原开项和代入后的闭项，闭项进展在后者上再给出相应的布尔结果。

## 习题

<div data-mb-exercise="ch44-ex01">

**44.1** 取本章的 $I=\lambda[\mathsf B].\underline0$ 与 $G=\lambda[\mathsf B\to\mathsf B].\lambda[\mathsf B].(\underline1\,(\underline1\,\underline0))$。给 $G$ 与 $(G\,I)$ 赋型。把 $(G\,I)$ 按值求到终点，再从同一项用全归约求到正规形。最后列出 $((G\,I)\,\mathsf{tt})$ 的按值步骤。

</div>

<div data-mb-exercise="ch44-ex02">

**44.2** 在 $\Gamma=(\mathsf B)$ 中取 $r=((\lambda[\mathsf B].\lambda[\mathsf B].\mathsf{if}(\underline2,\underline1,\underline0))\,\underline0)$。设 $\sigma(0)=\mathsf{ff}$、$\sigma(n+1)=\underline n$。分别计算先收缩 $r$ 的根再作 $\sigma$、先作 $\sigma$ 再收缩根的结果。指出三个原始索引各指向哪里，并将所得闭项在函数体内再归约一步。

</div>

<div data-mb-exercise="ch44-ex03">

**44.3** 对 $s=\mathsf{if}(\mathsf{tt},(I\,\mathsf{ff}),(I\,\mathsf{tt}))$ 列出三个不同的全归约一步后继。求精确高度 $h(s)$，给出达到该长度的归约链，并与 $s$ 的按值步数比较。

</div>

<div data-mb-exercise="ch44-ex04">

**44.4** 在另一个语言中添加 $\mathsf{fix}[A](f)$。其类型规则由 $\Gamma\vdash f:A\to A$ 推出 $\Gamma\vdash\mathsf{fix}[A](f):A$，根步为 $\mathsf{fix}[A](f)\rightsquigarrow(f\,\mathsf{fix}[A](f))$。证明这条根步保类型，并令 $X=\mathsf{fix}[\mathsf B](I)$，写出从同型闭项 $X$ 出发的全归约循环。若也把同一根步加入按值规则，给出一条从 $X$ 开始的无限按值链。

</div>

<div data-mb-exercise="ch44-ex05">

**44.5** 对空上下文中类型为 $\mathsf B\to\mathsf B$ 的闭项，按其应用于 $\mathsf{tt},\mathsf{ff}$ 的两个按值结果分类。证明恰有四类，给出各类的有类型代表。再找出两个不同的全归约正规形，它们落在同一类。

</div>
