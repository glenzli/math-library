# 第六章　同余格与 Mal'cev 项

一个代数可以有许多种取商方式。给定两个同余，只同时接受两边都认可的等同，得到一个更细的商；若允许交替使用两边的等同，就得到一个更粗的商。交替使用一般要走好几步。什么时候只需先用一种同余、再用另一种，就能走完所需的两步？答案并不只在同余关系表里，也可能写在代数的某个三元项里。

## 6.1 同余怎样取交、怎样取并合

记 $\operatorname{Con}(\mathbf A)$ 为代数 $\mathbf A$ 的所有同余，按包含排序。最低的是相等关系 $\Delta_A$，最高的是全关系 $\nabla_A=A\times A$。对一族同余，记其下确界为 $\bigwedge$，上确界为 $\bigvee$。上确界不是简单取关系的并：例如集合上的两个分组可能让 $a$ 与 $b$ 同组、$b$ 与 $c$ 同组，但在两者的并中 $a$ 与 $c$ 仍未同组，传递性失败。

**命题 6.1（同余格的上下确界）。** $\operatorname{Con}(\mathbf A)$ 是完全格，即每族同余都有下确界与上确界。下确界是关系的交；在上确界中，$a$ 与 $b$ 等同，当且仅当存在一条有限链
$$
a=c_0,c_1,\ldots,c_\ell=b
$$
使每一对相邻元素属于给定族中的某一个同余。允许长度 $\ell=0$，因而空族的上确界为 $\Delta_A$。空族的下确界为 $\nabla_A$。

**证明。** 交关系仍是等价关系；若两组输入逐项在交中相关，则应用同一个基本运算的结果在给定的每一个同余里都相关，所以在交中也相关。于是交是同余，且由包含关系直接是下确界。

再令 $\rho$ 为有限链关系。长度零、反转链、拼接链，分别给出反身、对称、传递。要验证 $\rho$ 与一个 $n$ 元运算相容，设 $a_i\,\rho\,b_i$ 对每个输入位置成立。逐位置换元：先沿第一位置的链把 $a_1$ 换成 $b_1$，固定其余输入不动；再处理下一位置，直到所有位置都换完。在每一步，变动的那对输入属于族中某个同余，未变动的输入当然与自身属于该同余，所以这一步的输出也属于同一个同余。因为只有有限个位置，每条链也有限，总输出链有限。因此输出属于 $\rho$，零元运算则只需反身性。这证明 $\rho$ 是同余。它包含给定各同余，而任何包含它们的同余必由传递性包含所有有限链，所以是最小上界。

这个描述也解释了第二、四章中使用的“生成的同余”：给定任意一组元素对 $E\subseteq A^2$，所有含 $E$ 的同余的交，是包含这些元素对的最小同余，记为 $\operatorname{Cg}_{\mathbf A}(E)$。含 $E$ 的同余总至少有全关系。若已知 $E$ 是一族同余的并，命题 6.1 就把这次生成简化为有限链操作。

## 6.2 什么时候只需走两步

对关系 $\alpha,\beta$，以下固定记号的次序：
$$
a\,(\alpha\circ\beta)\,c
\quad\Longleftrightarrow\quad
\text{存在 }b,\ a\,\alpha\,b\ \text{且}\ b\,\beta\,c .
$$
也就是说，在这个记号里先走 $\alpha$，再走 $\beta$。两条同余称为**可置换**，若 $\alpha\circ\beta=\beta\circ\alpha$。这说的是关系复合，不是 $\alpha,\beta$ 在同余格中的交或并是否可交换；后两种运算按格定义总是可交换的。

**命题 6.2（可置换等价于两步给出并）。** 对任意同余 $\alpha,\beta$，
$$
\alpha\circ\beta=\beta\circ\alpha
\quad\Longleftrightarrow\quad
\alpha\vee\beta=\alpha\circ\beta .
$$

**证明。** 先设两条同余可置换。复合 $\rho=\alpha\circ\beta$ 反身，因为可以选中间元素等于端点。由于两条关系都对称，$\rho$ 的逆关系是 $\beta\circ\alpha=\rho$，故 $\rho$ 对称。若 $a\alpha b\beta c$ 且 $c\alpha d\beta e$，将中间 $b\beta c\alpha d$ 置换，得到一个 $u$，使 $b\alpha u\beta d$。于是 $a\alpha u\beta e$，得传递性。对基本运算的两组输入，逐个选择复合关系的中间元，再对所有中间元应用基本运算；由 $\alpha,\beta$ 的相容性，所得值就是输出间的中间元。所以 $\rho$ 是同余。

$\rho$ 包含 $\alpha,\beta$，因为可以令另一段是恒等的一步；另一方面，任何 $\alpha$ 后接 $\beta$ 的链都在 $\alpha\vee\beta$ 内。因此两者相等。反过来，若 $\rho=\alpha\vee\beta$，则 $\rho$ 对称，其逆关系仍是 $\rho$。而逆关系为 $\beta\circ\alpha$，所以两条同余可置换。

**推论 6.3（可置换给出模格律）。** 若 $\mathbf A$ 的任两条同余都可置换，则当 $\alpha\subseteq\gamma$ 时，
$$
\alpha\vee(\beta\wedge\gamma)=(\alpha\vee\beta)\wedge\gamma .
$$
因此 $\operatorname{Con}(\mathbf A)$ 是模格。

**证明。** 左边的两项 $\alpha$ 与 $\beta\wedge\gamma$ 都包含于 $\gamma$ 且都包含于 $\alpha\vee\beta$，故左边包含于右边。反过来，设 $(a,c)$ 属于右边。由命题 6.2，存在 $b$ 使 $a\alpha b\beta c$。因为 $\alpha\subseteq\gamma$ 且 $a\gamma c$，由 $\gamma$ 的对称性和传递性知 $b\gamma c$。这就把链改写为 $a\alpha b\,(\beta\wedge\gamma)c$，故 $(a,c)$ 属于左边。

两个方向的包含分别来自格的大小关系和关系的中间见证。后面的练习会给出这条模格律成立、但分配律不成立的例子，说明不能任意加强这里的结论。

## 6.3 一个三元项怎样提供中间元素

固定一个等式类 $\mathcal V$。一个三元项 $p(x,y,z)$ 称为 $\mathcal V$ 的 **Mal'cev 项**，若在整个 $\mathcal V$ 中有恒等式
$$
p(x,y,y)\approx x,\qquad p(x,x,y)\approx y .
$$
这里要求的是同一个写在签名里的项，不是对每个代数任意选一个新的三元函数。它的作用是把一段 $\alpha$ 后接 $\beta$ 的链改成相反次序。

**定理 6.4（Mal'cev 判据）。** 对固定签名下的非空代数的等式类 $\mathcal V$，以下条件等价：

1. $\mathcal V$ 中每个代数的每两条同余都可置换。
2. $\mathcal V$ 有一个 Mal'cev 项。

**证明。** 若有这样的项，取 $\mathbf A\in\mathcal V$ 和 $a\alpha b\beta c$。令 $d=p^{\mathbf A}(a,b,c)$。同余与所有项运算相容，这可从基本运算相容性按项的高度归纳。于是
$$
d\,\beta\,p^{\mathbf A}(a,c,c)=a,\qquad
d\,\alpha\,p^{\mathbf A}(b,b,c)=c .
$$
利用 $\beta$ 的对称性，得到 $a\beta d\alpha c$。故 $\alpha\circ\beta\subseteq\beta\circ\alpha$；交换两条同余再做一次得反包含。

反过来，假设每个代数中的同余都可置换。取 $\mathcal V$ 中由三个变量 $x,y,z$ 自由生成的代数 $\mathbf F$，由第四章命题 4.7 构造。用同一字母表示变量在 $\mathbf F$ 中的像。令
$$
\alpha=\operatorname{Cg}_{\mathbf F}(\{(x,y)\}),\qquad
\beta=\operatorname{Cg}_{\mathbf F}(\{(y,z)\}).
$$
因为 $x\alpha y\beta z$，可置换性给出某个 $w\in F$，使 $x\beta w\alpha z$。取一个由 $x,y,z$ 写成的项 $p$ 代表 $w$，这是自由商构造中每个元素都有项代表的结果。

对任意 $\mathbf B\in\mathcal V$ 和任意 $a,b\in B$，先令 $x\mapsto a,y\mapsto b,z\mapsto b$。这个赋值延拓为 $h:\mathbf F\to\mathbf B$，其核同余包含 $(y,z)$，也就包含 $\beta$。所以 $x\beta w$ 迫使 $a=p^{\mathbf B}(a,b,b)$。再用赋值 $x\mapsto a,y\mapsto a,z\mapsto b$，新的同态核包含 $\alpha$；由 $w\alpha z$，有 $p^{\mathbf B}(a,a,b)=b$。这两个式子对任意 $\mathbf B,a,b$ 成立，证明同一个项 $p$ 在整个 $\mathcal V$ 上满足所需恒等式。

例如群的签名含乘法、逆元和单位，项 $p(x,y,z)=xy^{-1}z$ 满足 $p(x,y,y)=x$ 与 $p(x,x,y)=y$。在模的加法签名中同一个构造写成 $x-y+z$。判据的反向却不必从任一具体代数的运算表里猜项：在三元自由代数里取出一个关系中间元，它的项代表已经给出了整个等式类共用的见证。

## 6.4 两个商可以拼到什么程度

对同余 $\alpha,\beta$，令 $\gamma=\alpha\vee\beta$。自然映射 $\mathbf A/\alpha\to\mathbf A/\gamma$ 和 $\mathbf A/\beta\to\mathbf A/\gamma$ 分别把一个类送到它所在的更大类。称两个类**相容**，若它们在 $\mathbf A/\gamma$ 的像相等；相容类对组成代数
$$
\mathbf A/\alpha\times_{\mathbf A/\gamma}\mathbf A/\beta .
$$
它的底集是普通积中满足这一个约束的子集。约束在基本运算下保持，因为两张到共同商的映射都是同态；常元也满足约束。它非空，因为任取 $a\in A$ 可用同一个 $a$ 取得相容的两类。

**命题 6.5（相容商的拼接判据）。** 自然同态
$$
\mathbf A/(\alpha\wedge\beta)\longrightarrow
\mathbf A/\alpha\times_{\mathbf A/\gamma}\mathbf A/\beta,\qquad
[a]_{\alpha\wedge\beta}\longmapsto([a]_\alpha,[a]_\beta)
$$
始终是单射。它为同构，当且仅当 $\alpha,\beta$ 可置换。

**证明。** 若两个代表在交关系下等价，则它们在两个商中的类分别相同，所以公式良定义；反向也成立，故是单射。运算在商中按代表元计算，在积中逐坐标计算，所以公式给出同态。任意给定的相容对写成 $([a]_\alpha,[c]_\beta)$，相容等价于 $a\gamma c$。它来自某个共同代表 $b$，恰好要求 $a\alpha b\beta c$。因而满性等价于 $\gamma\subseteq\alpha\circ\beta$。反向包含本来成立，所以满性等价于 $\gamma=\alpha\circ\beta$，由命题 6.2 正是可置换性。满射且单射的同态的逆仍保运算，故为同构。

**例题 6.6（两个投影只保留共同的第三坐标）。** 设 $\mathbf A$ 是域 $k$ 上的加法模 $k^3$。令 $\alpha$ 按第一、三坐标相等划分类，$\beta$ 按第二、三坐标相等划分类。计算 $\gamma$，说明自然映射的像。

**解。** 两条关系分别是两个坐标投影同态的核，所以是同余。它们的交为相等关系。若 $a=(x,y,z)$、$c=(u,v,w)$ 能用 $\alpha,\beta$ 的链连接，则 $z=w$，因为每一步都保留第三坐标。反过来，若 $z=w$，取 $b=(x,v,z)$，则 $a\alpha b\beta c$；所以 $\gamma$ 恰是第三坐标相等。两个商分别写成 $(x,z)$ 和 $(y,z)$，相容恰好是后面的 $z$ 相同。因此自然映射的像是所有 $((x,z),(y,z))$，而不是普通积中所有 $((x,z),(y,w))$。这正体现了“可以拼接所有**相容**的商数据”与“随意搭配两个商的值”的区别。

对照资料：[Burris 与 Sankappanavar，A Course in Universal Algebra：同余与 Mal'cev 条件](https://math.uwaterloo.ca/~snburris/htdocs/ualg.html)。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　三元素链 $\{0,1,2\}$ 用最小值和最大值作基本运算。令 $\alpha$ 的类为 $\{0,1\},\{2\}$，$\beta$ 的类为 $\{0\},\{1,2\}$。证明这两条关系是同余，计算 $\alpha\wedge\beta,\alpha\vee\beta$，并找出一对属于 $\alpha\circ\beta$ 但不属于 $\beta\circ\alpha$ 的元素。相容的哪一对商类无法拼接？

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　对群 $G$ 的正规子群 $N$，定义 $a\mathrel{\theta_N}b$ 当且仅当 $ab^{-1}\in N$。证明这是群签名上的同余，且每个群同余由其单位元的类这样得到。若 $N,M$ 都正规，证明 $\theta_N\wedge\theta_M=\theta_{N\cap M}$，以及 $\theta_N\vee\theta_M=\theta_{NM}$。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　取 $\mathbb F_2^2$，签名保留向量加法、常元 $0$ 和每个标量的乘法。用两个向量的差是否在指定子空间内来定义同余。证明这些关系给出全部同余，且格的交、并合对应子空间的交与和。说明这个同余格满足模格律，却不满足分配律。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　在加法代数 $\mathbb Z$ 上取“模 $4$ 同余”与“模 $6$ 同余”。求它们的交与并合，并写出命题 6.5 对应的两个商的拼接公式。具体找出同时模 $4$ 余 $1$、模 $6$ 余 $3$ 的类，说明解在哪个模数下唯一。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　设 $\mathbf L$ 为二元素链格，$\mathcal V$ 为它生成的等式类。证明 $\mathbf L$ 自身的任两条同余都可置换，但 $\mathcal V$ 没有 Mal'cev 项。请通过 $\mathbf L^2$ 中的一个子代数解释这个区别。

</div>
