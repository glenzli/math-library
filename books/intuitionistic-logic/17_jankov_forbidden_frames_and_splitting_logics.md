# 第十七章　禁止一个有限框架，为什么会把逻辑分成两边

两个世界的链已足以让排中失败，但较大的框架本身不必长得像这条链。它可能只在某个世界以上，通过合并一些后续世界，才显出同样的反例结构。这一章给出判断这种情况的精确条件，并证明一个更强的结论：若某个中间逻辑接受了在指定有限框架上失败的公式，它也不得不接受排除该框架的特征公式。

## 17.1 同态怎样反着作用在世界上

对偏序 $\mathcal X,\mathcal F$，称保序映射 $p:\mathcal X\to\mathcal F$ 为**有界态射**，若对每个 $x\in\mathcal X$ 与 $y\ge p(x)$，存在 $x'\ge x$ 满足 $p(x')=y$。这个提升条件就是第十三章要求的「把目标的未来接回来」。

**命题 17.1（有限目标上的对应）。** 若 $\mathcal F$ 是有限非空偏序，Heyting 同态 $h:\operatorname{Up}(\mathcal F)\to\operatorname{Up}(\mathcal X)$ 恰为某个有界态射的逆像 $p^{-1}$。同态 $h$ 单射当且仅当 $p$ 满射。

**证明。** 固定 $x\in\mathcal X$，所有满足 $x\in h(U)$ 的上集 $U$ 组成真素滤子：保端点给出真假，保交、并给出滤子与素性。由于 $\mathcal F$ 有限，该滤子中所有集合的交 $U_x$ 仍在滤子中，因此非空。将 $U_x$ 写为其所有极小元的主上集之并，素性说明其中至少一个主上集已经在滤子中。由 $U_x$ 的最小性，它就等于这一个主上集，所以存在唯一的 $p(x)$ 满足 $x\in h(U)$ 当且仅当 $p(x)\in U$。若 $x\le x'$，包含 $x$ 的 $h(U)$ 也包含 $x'$，取 $U=\uparrow p(x)$ 即知 $p(x)\le p(x')$。

为证提升，给 $p(x)\le y$，取 $U=\uparrow y,\ V=U\setminus\{y\}$，二者均向上闭。因为 $y$ 是 $U\setminus V$ 中的未来见证，$p(x)\notin U\Rightarrow V$。$h$ 保蕴涵说明存在 $x'\ge x$ 落在 $h(U)\setminus h(V)$，故 $p(x')=y$。反向，有界态射的逆像显然保交并、端点；在蕴涵从句中，保序把源的未来送到目标未来，提升则把目标的反见证拉回源，所以保蕴涵。如 $p$ 满射，则逆像反映集合相等，$h$ 单射；如果某个 $y$ 不在像内，刚才的 $U,V$ 有相同逆像但不同，$h$ 不是单射。

## 17.2 特征公式检测的是上锥的满像

取有限**有根**框架 $\mathcal F$，这里根 $r$ 是最小元，记 $A_{\mathcal F}=\operatorname{Up}(\mathcal F)$。每个真子上集都不含 $r$，最大一个为 $\mathcal F\setminus\{r\}$。因此可定义 $\chi_{\mathcal F}=\chi_{A_{\mathcal F}}$。在框架 $\mathcal X$ 的某点 $w$，称公式失败，是指有一种原子上集赋值让 $w$ 不迫真它。

**定理 17.2（框架形式的 Jankov 判据）。** $\chi_{\mathcal F}$ 在 $\mathcal X$ 的点 $w$ 失败，当且仅当存在 $u\ge w$，且从 $\uparrow u$ 有满的有界态射到 $\mathcal F$。源框架 $\mathcal X$ 不需要有限，也不需要有根。

**证明。** 若 $w$ 不迫真 $\Delta_{A_{\mathcal F}}\to p_{\omega_A}$，就有 $u\ge w$ 迫真前件而不迫真后件。限制到 $\uparrow u$，不会改变锥内世界的任何未来，因此不会改变它们对公式的迫真。前件由单调性在此锥处处成立，即其代数值是顶。于是抄表给 $A_{\mathcal F}\to\operatorname{Up}(\uparrow u)$ 的同态；$p_{\omega_A}$ 在 $u$ 不成立，使 $\omega_A$ 的像不是顶。引理 16.2 给嵌入，命题 17.1 给所求满态射。

反向，给定这样的 $p:\uparrow u\to\mathcal F$，在锥上赋 $p_a$ 的值为 $p^{-1}(a)$。这些上集也都是整个 $\mathcal X$ 的上集，所以可直接把它们作为全框架中的原子赋值。逆像保持 Heyting 运算，故锥的前件处处真。由于 $p$ 保序且满，$p(u)$ 是 $\mathcal F$ 的最小元 $r$，不属于 $\omega_A=\mathcal F\setminus\{r\}$。因此 $u$ 不迫真后件，$w$ 即不迫真相应蕴涵。

定理要求的是**某个生成上锥的满有界像**，不是找到一个诱导子序。比如菱形框架去掉共同顶点，剩余点构成叉形诱导子序，却不能在原框架的任一上锥得到这个叉形有界像：任何满保序像都得有一个共同顶点，而叉形的两片叶子没有共同上界。

## 17.3 一条反例导出一条新增公理

记 $\operatorname{Log}(\mathcal F)$ 为在 $\mathcal F$ 上所有赋值、所有世界都迫真的公式集。中间逻辑 $\mathcal L$ 含有直觉主义命题逻辑 $\mathrm{IPC}$，包含于经典命题逻辑，对一致代入和分离规则封闭。这里 $\mathrm{IPC}+\chi_{\mathcal F}$ 表示加入该公理及其全部代入实例所生成的逻辑。

**定理 17.3（相对于一个有限根框架的分裂）。** 任一中间逻辑 $\mathcal L$ 恰满足以下二者之一：
$$
\mathcal L\subseteq\operatorname{Log}(\mathcal F),
\qquad\text{或}\qquad
\chi_{\mathcal F}\in\mathcal L .
\tag{17.1}
$$
若 $\mathcal F$ 至少有两点，后一条件就是 $\mathrm{IPC}+\chi_{\mathcal F}\subseteq\mathcal L$，而 $\mathrm{IPC}+\chi_{\mathcal F}$ 本身也是中间逻辑。

**证明。** 两者不可能同时成立，因为 $\chi_{\mathcal F}$ 在 $\mathcal F$ 上失败（用恒等有界态射即可），而 $\operatorname{Log}(\mathcal F)$ 不含它。若第一条件不成立，取 $\varphi\in\mathcal L$ 在 $\mathcal F$ 上的反赋值，视为在 $A=A_{\mathcal F}$ 中给出 $\varphi$ 的值 $a<1_A$。对 $\varphi$ 每个原子 $x$，若它在该赋值中取值 $a_x$，就同时代入 $x\mapsto p_{a_x}$，记结果为 $\varphi^\sigma$。构造抄表变量时可选不同于 $\varphi$ 原子的名字。

现在任取 Heyting 代数 $H$ 及赋值 $\nu$，令 $d=\nu(\Delta_A)$。在 $H_{\le d}$ 中，$c\mapsto\pi_d(\nu(p_c))$ 是同态 $h$，因为抄表各式都被送到顶。按 $\varphi$ 的结构归纳，代入式的值在商中是 $h(a)$。由于 $a\le\omega_A$，得
$$
d\wedge\nu(\varphi^\sigma)=h(a)\le h(\omega_A)=d\wedge\nu(p_{\omega_A})\le\nu(p_{\omega_A}).
$$
由伴随性质，这正说明 $\varphi^\sigma\to(\Delta_A\to p_{\omega_A})$ 在任意 $H$ 中为顶。由第四章的代数完备性，该蕴涵在 IPC 可证。$\varphi\in\mathcal L$ 的代入实例仍在 $\mathcal L$，用分离规则得到 $\chi_{\mathcal F}\in\mathcal L$。最后，若 $\mathcal F$ 至少有两点，则 $A$ 至少有三个元素；由定理 16.3，它不可能嵌入二元 Bool 代数的同态像，故 $\chi_{\mathcal F}$ 经典有效，加入它确成中间逻辑。若 $\mathcal F$ 只有一点，它的逻辑就是经典逻辑；此时第二分支在中间逻辑中为空，并不声称有一个不一致的中间逻辑。

这样，一个有限根框架给出两条清楚的边界：最大的保留它的逻辑是 $\operatorname{Log}(\mathcal F)$，而从 IPC 出发排除它所需的最弱公理扩张是 $\mathrm{IPC}+\chi_{\mathcal F}$（当后者仍在中间逻辑范围内）。这不是说所有中间逻辑都能由这些公式公理化。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 若 $\mathcal F$ 是单点框架，说明 $\chi_{\mathcal F}$ 为什么在任意非空框架的任一点都能被反驳。它是否等于「任一赋值下恒为假」？

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 取二点链 $\mathcal C_2$。证明 $\chi_{\mathcal C_2}$ 在 $w$ 失败恰当 $\uparrow w$ 至少有两个点，并与排中式的点态有效性比较。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 令 $\mathcal F$ 是二叶叉。对于有限框架，证明某个给定上锥能满有界地映到 $\mathcal F$，恰当该上锥有至少两个极大点。证充分性时可以给这些极大点着两种颜色。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 对二叶叉 $\mathcal F$，证明 $\mathrm{IPC}+\chi_{\mathcal F}$ 与加入弱排中 $\neg p\vee\neg\neg p$ 的中间逻辑相同。提示：将运算表的两个原子与最大真下元分别代成 $\neg p,\neg\neg p,\neg p\vee\neg\neg p$，核对蕴涵。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 写 $\mathcal C_m$ 为有 $m$ 个点的有限链。证明 $\mathcal C_m$ 验证 $\chi_{\mathcal C_n}$ 当且仅当 $m<n$，进而证明 $\operatorname{Log}(\mathcal C_{n+1})$ 真包含于 $\operatorname{Log}(\mathcal C_n)$。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
