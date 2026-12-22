# 第十四章　Scott 连续函数的空间也能逐步逼近吗

有向逼近不只发生在输入上，规则本身也可能增加信息：一个函数先只在少数条件下给出结果，另一个函数在这些条件上给得更多。若把函数也排成偏序，能否在同一论证里同时逼近“用哪个规则”和“给哪个输入”？本章证明求值确实能保留这两种逼近，并在代数情形下找出足够用的有限阶梯规则。

## 14.1 逐点上确界仍然连续

沿用第十一章：有向集非空，一个 dcpo 有所有有向上确界，Scott 连续指保序且保持这些上确界。对两个 dcpo $D,E$，记 $\mathcal C(D,E)$ 为 Scott 连续映射组成的集合，按逐点比较 $f\le g$ 定序。

**命题 14.1（函数空间是 dcpo）。** 若 $\mathcal F\subseteq\mathcal C(D,E)$ 有向，则其上确界逐点给出：
$$
F(x)=\bigvee_{f\in\mathcal F}f(x).
\tag{14.1}
$$

**证明。** 对每个 $x$，$\{f(x):f\in\mathcal F\}$ 有向，故式 (14.1) 有意义，且 $F$ 保序。若 $A\subseteq D$ 有向，则全部混合值 $\{f(a):f\in\mathcal F,a\in A\}$ 也有向：先分别在函数族和输入族中找共同上界，再用保序性。于是
$$
F(\bigvee A)=\bigvee_{f\in\mathcal F}\bigvee_{a\in A}f(a)
=\bigvee_{a\in A}\bigvee_{f\in\mathcal F}f(a)=\bigvee_{a\in A}F(a).
$$
中间两式都是同一个混合族的上确界。故 $F$ Scott 连续。它是最小逐点上界，也就是函数空间的上确界。$\square$

## 14.2 让规则和输入一起变化

乘积 $D\times E$ 取坐标序，其有向上确界按坐标计算。以下始终讨论这个 dcpo 的 Scott 连续性，不需要断言它的 Scott 拓扑等于两个 Scott 拓扑的普通乘积。

**定理 14.2（求值与柯里化）。** 求值映射
$$
\operatorname{ev}:\mathcal C(D,E)\times D\longrightarrow E,\qquad (f,x)\longmapsto f(x)
$$
Scott 连续。对任意 dcpo $C$，Scott 连续的 $h:C\times D\to E$ 与 Scott 连续的 $\widehat h:C\to\mathcal C(D,E)$ 一一对应，公式为 $\widehat h(c)(x)=h(c,x)$。

**证明。** 求值保序。设有向族 $\mathcal U\subseteq\mathcal C(D,E)\times D$ 的两个投影为 $\mathcal F,A$。由 (14.1) 和各函数的连续性，求值于上确界得到所有混合项 $f(a)$ 的上确界。任取一个混合项，其 $f$ 来自 $\mathcal U$ 中一个点，其 $a$ 来自另一个点；由有向性，有同一项 $(g,b)\in\mathcal U$ 同时盖住这两个点，于是 $f(a)\le g(b)$。所以混合项的上确界等于原有向族求值的上确界。原族不必包含所有混合对，在这一步要用共同上界而非直接把两项配对。

若 $h$ Scott 连续，固定 $c$ 的截面是 Scott 连续函数。对 $C$ 中的有向族，固定 $x$ 应用 $h$ 的连续性并用 (14.1)，便知 $c\mapsto\widehat h(c)$ 保持有向上确界，也保序。反过来，由 Scott 连续的 $\widehat h$ 出发，映射 $(c,x)\mapsto(\widehat h(c),x)$ 保有向上确界，和求值复合即得 Scott 连续的 $h$。两个构造按逐点定义互为逆。$\square$

## 14.3 紧阶梯组成有限近似

额外设 $D$ 为代数 dcpo，$E$ 为代数完备格，底元记作 $\bot_E$。对 $D$ 中紧元 $a$、$E$ 中紧元 $b$，定义阶梯函数
$$
s_{a,b}(x)=
\begin{cases}
b,&a\le x,\\
\bot_E,&a\not\le x.
\end{cases}
\tag{14.2}
$$
它 Scott 连续：若有向族的上确界已盖住 $a$，紧性说明已有一项盖住 $a$；否则所有值都在底元。对 Scott 连续的 $f$，还可直接检验
$$
s_{a,b}\le f\quad\Longleftrightarrow\quad b\le f(a).
\tag{14.3}
$$
反向用 $f$ 保序；正向在 $a$ 处代入。有限个阶梯可以取逐点并。事实上因为 $E$ 完备，任意一族 Scott 连续函数的逐点并也连续：在验证保有向并时，两个并可调换，因为都等于全部混合值的并。任意下确界便可定义为全体连续下界的并；并不能据此声称任意交也逐点计算。

**定理 14.3（有限阶梯恰是紧元）。** 在上述代数假设下，$\mathcal C(D,E)$ 是代数完备格，其紧元恰是有限个 (14.2) 的逐点并，空并表示常底函数。

**证明。** 若 $s_{a,b}\le\bigvee\mathcal F$ 且 $\mathcal F$ 有向，由 (14.3) 与 (14.1)，$b\le\bigvee_{f\in\mathcal F}f(a)$。紧性给某个 $f\in\mathcal F$ 满足 $b\le f(a)$，这恰表示阶梯已被此项盖住。有限个紧元的并仍紧：分别找到有向族的命中项，再找一个同时盖住它们的项。空并也紧，因为有向族非空。

固定 $f$。对任一 $x$，用 $D$ 的代数性将 $x$ 写成下方紧元 $a$ 的有向并，得到 $f(x)=\bigvee_{a\le x,\ a\text{ 紧}}f(a)$；再用 $E$ 的代数性将每个 $f(a)$ 写成下方紧元 $b$ 的并。这些 $b$ 正是满足 $s_{a,b}\le f$ 的阶梯在 $x$ 处能给出的值。因此 $f$ 是所有下方阶梯的逐点并，也是所有下方有限阶梯并的有向上确界。若 $f$ 本身紧，后一有向族中已有一个盖住它，而每项又都不超过它，所以它就是其中一项。$\square$

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 从三点链 $0<a<1$ 到二点链 $0<1$，列出全部 Scott 连续函数及其逐点顺序。哪些是紧元，怎样写成阶梯？

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 设 $D=\mathcal P(\mathbb N)$，$E=\{0,1\}$。令 $f_n(A)=1$ 当且仅当 $n\in A$。证明每个 $f_n$ 连续，但它们的逐点交不连续，并求函数格里的真正下确界。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 在同样的 $D,E$ 中，函数 $f(A)=1$ 当且仅当 $2\in A$ 或 $\{1,3\}\subseteq A$。写成有限阶梯并。再证明 $g(A)=\mathbf1_{\{A\ne\varnothing\}}$ 连续却不紧。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 在通常序的 $D=[0,1]$ 上取 $0<a\le1$，令 $s(x)=\mathbf1_{\{a\le x\}}$。说明它不 Scott 连续。将条件改为 $a<x$ 后，给一个直接利用有向上确界的证明。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 对 dcpo $D,E,F$，用求值与柯里化证明复合 $\mathcal C(E,F)\times\mathcal C(D,E)\to\mathcal C(D,F)$ Scott 连续。

</div>

[查看本章题解](SOLUTIONS.md#第十四章)
