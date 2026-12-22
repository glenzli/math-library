# 第十一章　Jónsson 项怎样把同余分配律搬进等式

在一个同余格里，若 $a,c$ 都处于同一条 $\alpha$ 的等价类中，又能用 $\beta,\gamma$ 交替连接，连接它们的路却可能离开原来的 $\alpha$ 类。要证分配律，就要换一条始终留在这个类里的路。如何找新路？一个办法是用若干三元项，把旧路的每个中间点送到同一条 $\alpha$ 类中，再把这些变形的路接起来。

[第六章](06_congruence_lattices_and_malcev_terms.md)用 Mal'cev 项对调两步同余，[第八章](08_finite_congruence_chinese_remainder.md)把分配律作为有限拼接的一条额外条件。本章给出分配律自己的项判据。它不是“再来一个两步置换”的说法，而是用项保证重造后的整条路径不越界。

## 11.1　分配律要换的是哪一条路径

本章仍取固定有限元运算签名、非空底集的代数。“有限元”指每个基本运算的输入个数有限，不要求签名中只有有限多个运算。记同余格为 $\operatorname{Con}(\mathbf A)$，交为 $\wedge$、并为 $\vee$，其中并的有限路径描述见命题 6.1。

称等式类 $\mathcal V$ **同余分配**，若它的每个代数都具有分配的同余格。要验证这一点，只需证对每个代数和任意三条同余，
$$
\alpha\wedge(\beta\vee\gamma)
\subseteq(\alpha\wedge\beta)\vee(\alpha\wedge\gamma).
\tag{11.1}
$$
反向包含总成立：右边的两项都同时包含在 $\alpha$ 和 $\beta\vee\gamma$ 中。选一个属于左边的 $(a,c)$，其含义为 $a\,\alpha\,c$，且存在一条从 $a$ 到 $c$ 的有限路径，每步属于 $\beta$ 或 $\gamma$。右边则要求存在一条新路径，每步不仅满足原来两种关系之一，还同时满足 $\alpha$。新路径不必保留原中间点，也不必和原路径一样短。

**定义 11.1（Jónsson 项）。** 一列三元项 $t_0(x,y,z),\ldots,t_N(x,y,z)$ 称为等式类 $\mathcal V$ 的 Jónsson 项，若在整个 $\mathcal V$ 中满足
$$
\begin{aligned}
t_0(x,y,z)&\approx x,\qquad t_N(x,y,z)\approx z,\\
t_i(x,y,x)&\approx x &&(0\le i\le N),\\
t_i(x,x,z)&\approx t_{i+1}(x,x,z) &&(0\le i<N,\ i\text{ 偶}),\\
t_i(x,z,z)&\approx t_{i+1}(x,z,z) &&(0\le i<N,\ i\text{ 奇}).
\end{aligned}
\tag{11.2}
$$
这里 $N$ 是一个固定的非负整数，对所有代数、元素和关系都使用同一列项。两个相邻项要在某一端的输入下给出同一个值；偶数索引对齐左端 $y=x$，奇数索引对齐右端 $y=z$。中间恒等式 $t_i(x,y,x)\approx x$ 才是保证每段都留在 $\alpha$ 类里的条件。

## 11.2　从项的两端接出一条新路

**定理 11.2（Jónsson 判据）。** 对固定签名的非空代数等式类 $\mathcal V$，同余分配当且仅当 $\mathcal V$ 有一列 Jónsson 项。

**证明。** 先假设有这些项。取 $\mathbf A\in\mathcal V$，并取一对位于 (11.1) 左边的元素 $a,c$。设
$$
a=b_0,b_1,\ldots,b_\ell=c
$$
为 $\beta,\gamma$ 的路径；记右边的同余为 $\rho=(\alpha\wedge\beta)\vee(\alpha\wedge\gamma)$。对每个 $i$，保持第一、三输入为 $a,c$，只把第二输入沿这条路径移动：
$$
t_i(a,b_0,c),\ t_i(a,b_1,c),\ \ldots,\ t_i(a,b_\ell,c).
$$
这里项记号表示在 $\mathbf A$ 中的求值。由于 $c\,\alpha\,a$，每一个这样的值都与 $t_i(a,b_j,a)=a$ 同属一条 $\alpha$ 类。原路径若在某一步使用 $\beta$，则该步的新值仍 $\beta$ 相关，因为同余与项运算相容；若原来用 $\gamma$，同样保住 $\gamma$。因此新路径的每一步落在 $\alpha\wedge\beta$ 或 $\alpha\wedge\gamma$ 中。

特别地，记 $L_i=t_i(a,a,c)$ 和 $R_i=t_i(a,c,c)$，则 $L_i\,\rho\, R_i$。由 (11.2)，偶数 $i$ 有 $L_i=L_{i+1}$，奇数 $i$ 有 $R_i=R_{i+1}$。因为 $\rho$ 是等价关系，每一对相邻索引的两端就都在同一个 $\rho$ 类里。于是 $L_0=a$ 与 $L_N=c$ 同类，得到 (11.1)。

反向假设整个等式类同余分配。在自由代数 $\mathbf F=F_{\mathcal V}(x,y,z)$ 中令
$$
\alpha=\operatorname{Cg}_{\mathbf F}(\{(x,z)\}),\qquad
\beta=\operatorname{Cg}_{\mathbf F}(\{(x,y)\}),\qquad
\gamma=\operatorname{Cg}_{\mathbf F}(\{(y,z)\}).
$$
自由元 $x,z$ 在 $\alpha$ 中，且 $x\,\beta\,y\,\gamma\,z$，故 $(x,z)\in\alpha\wedge(\beta\vee\gamma)$。由分配律，可取一条从 $x$ 到 $z$ 的路径，每步属于 $\alpha\wedge\beta$ 或 $\alpha\wedge\gamma$。在需要变换步号奇偶的地方插一个原地不动的步骤；因为相等关系同时包含于两条边关系，这总可使第 $i$ 步在 $i$ 偶时属于 $\alpha\wedge\beta$、在 $i$ 奇时属于 $\alpha\wedge\gamma$。为每个路径点选一个项代表 $t_i$，首尾直接用变量 $x,z$。若 $x=z$ 在自由代数里已经相同，则在整个等式类中有 $x\approx z$，可取单项 $t_0=x$，也满足端点条件。

所有路径点都与 $x$ 在同一个 $\alpha$ 类中。任对 $\mathbf A\in\mathcal V$ 作赋值并把 $x,z$ 送到同一个元素，相应的自由代数同态核包含 $\alpha$，故 $t_i(x,y,x)\approx x$。对偶数步骤，把 $x,y$ 赋成同一个元素，则核包含 $\beta$，给出 $t_i(x,x,z)\approx t_{i+1}(x,x,z)$。对奇数步骤把 $y,z$ 赋成同一个元素，核包含 $\gamma$，得到另一组恒等式。因为代数和赋值任意，这些都是整个等式类中的项恒等式。故所选项构成 (11.2)。

这个判据判断的是**一个等式类中统一**可用的项。单个代数的同余格分配，还不意味着由它生成的等式类同余分配；自由代数中的测试可能发现它自身的同余格里看不到的障碍。

## 11.3　多数项是最短的非平凡例子

**定义 11.3（多数项）。** 一个三元项 $m$ 若满足
$$
m(x,x,z)\approx x,\qquad m(x,y,x)\approx x,\qquad
m(x,z,z)\approx z,
$$
就称为多数项（majority term）。它的作用是：三个输入中至少两个相等时，输出这个重复值。三个输入各异时，不要求有对称性或任何特定输出。由定理 11.2，取 $t_0=x,t_1=m,t_2=z$，就得到同余分配。

**例题 11.4（格本身不分配，也可能有分配的同余格）。** 在任意格上考虑
$$
m(x,y,z)=(x\wedge y)\vee(x\wedge z)\vee(y\wedge z).
$$
当两个输入都为 $u$、另一个为 $v$ 时，右侧为 $u\vee(u\wedge v)$，由吸收律就是 $u$，不需要格本身分配。因此格的等式类同余分配，包含五元菱形格和五元五边形格在内。这里比较的是 $\operatorname{Con}(\mathbf A)$ 的分配性，而不是底集 $A$ 自带的格运算是否分配。

多数项也不要求同余可置换。三元素链 $0<1<2$ 的格代数有上述多数项；相邻块划分 $\alpha=\{\{0,1\},\{2\}\}$ 与 $\beta=\{\{0\},\{1,2\}\}$ 都是同余，因为将凸的块压成两元素链，商映射单调、因而保持最大值与最小值。两步路 $0\,\alpha\,1\,\beta\,2$ 存在，但从 $0$ 先走 $\beta$ 只会留在 $0$，再走 $\alpha$ 也到不了 $2$。因此分配与置换是不同的要求，不应把一种项见证替换成另一种。

**例题 11.5（只留下交，见证未必能留下）。** 对交换、结合、幂等的二元交运算，任一项在等式类中等于它实际出现的变量的一个非空交。如果三元项 $t$ 满足 $t(x,y,x)\approx x$，它就不能含 $y$，否则在二元素链中令 $x=1,y=0$ 会得到 $0$。所以每个 Jónsson 项只能选 $x$、$z$ 或 $x\wedge z$。这样的项不依赖中间变量，(11.2) 的相邻等式无论在哪一端检验，都强迫 $t_i\approx t_{i+1}$。最终会推出 $x\approx z$，与二元素半格矛盾。故交半格的等式类不是同余分配；练习 11.3 给出一个直接的有限反例。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 设等式类中至少有一个两元素或更大的代数。证明 Jónsson 项不能只有一项或两项；证明它有恰好三项的一列，当且仅当它有多数项。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 对偶表达式 $m'(x,y,z)=(x\vee y)\wedge(x\vee z)\wedge(y\vee z)$ 是否也是任意格上的多数项？在五元菱形格 $M_3$ 中取三个不同的中间元，分别计算本章的 $m$ 和 $m'$，判断两者在格的等式类中是否恒等。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 取自由交半格在三个生成元 $x,y,z$ 上的七个元素，以非空变量子集表示，运算在表示中为并集。令 $\alpha,\beta,\gamma$ 分别为识别 $x=z$、$x=y$、$y=z$ 所生成的同余。说明为何 $(x,z)$ 属于 $\alpha\wedge(\beta\vee\gamma)$，但不属于 $(\alpha\wedge\beta)\vee(\alpha\wedge\gamma)$。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 在空签名中，令 $\mathbf A$ 是一个两点代数，也就是没有基本运算的集合。说明 $\operatorname{Con}(\mathbf A)$ 分配，但它生成的等式类并不同余分配。用一个三点代数具体核对。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 若从 (11.2) 中删除全部 $t_i(x,y,x)\approx x$，证明剩余条件在任何签名中都能由三个变量项来满足。再指出定理 11.2 的正向证明具体在哪一处因此失效。

</div>
