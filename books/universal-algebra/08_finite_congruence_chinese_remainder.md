# 第八章　同余的中国剩余定理与有限拼接

只给整数的模 $6$ 余数与模 $10$ 余数时，两个余数在模 $2$ 下必须相等。试着再给一个模 $21$ 余数：只检查每对余数在共同的商里是否一致，够不够保证存在一个整数满足全部要求？在整数上够，在一些同样允许两种同余换序的代数上却不够。本章把这一区别归结为同余格中的一条分配律。

## 8.1　一张表里有哪些相容条件

沿用[第六章](06_congruence_lattices_and_malcev_terms.md)的记号：$\alpha\wedge\beta$ 是两个同余的交，$\alpha\vee\beta$ 是同时包含二者的最小同余；在 $\alpha\circ\beta$ 中，先走 $\alpha$，再走 $\beta$。$\mathbf A$ 为非空代数，$A$ 为底集。

**定义 8.1（商数据与逐对相容）。** 给定有限列同余 $\theta_1,\ldots,\theta_n$，在第 $i$ 个商中指定一个类 $c_i=[a_i]_{\theta_i}$。称这些指定值**逐对相容**，如果对任意 $i,j$，$c_i,c_j$ 映到共同商 $\mathbf A/(\theta_i\vee\theta_j)$ 后相等，即
$$
a_i\,(\theta_i\vee\theta_j)\,a_j.
$$
这里使用的是指定的商类，而非特选的代表：更换 $a_i$ 的代表只会沿 $\theta_i$ 移动，而 $\theta_i\subseteq\theta_i\vee\theta_j$。若存在 $a\in A$ 同时满足 $[a]_{\theta_i}=c_i$，称 $a$ 为共同代表。

存在共同代表必然逐对相容，因为 $a_i$ 与 $a$ 在 $\theta_i$ 下等同，$a$ 与 $a_j$ 在 $\theta_j$ 下等同，两步都包含在 $\theta_i\vee\theta_j$ 中。若共同代表存在，它也恰好确定一个模 $\bigwedge_i\theta_i$ 的类：两个共同代表在每条 $\theta_i$ 下都等同，反过来，沿这个交关系换代表也不改变任何指定值。空列的交取 $\nabla_A$，所以空列有共同代表，且 $A$ 中所有元素在该商中只占一类。

**命题 8.2（两项与独立条件）。** 对两条同余 $\alpha,\beta$，任意逐对相容的数据均有共同代表，恰当且仅当 $\alpha,\beta$ 可置换。若已知它们可置换，并且 $\alpha\vee\beta=\nabla_A$，则两个商中任选一类都能同时实现。

**证明。** 第一条就是命题 6.5：写作 $([a]_\alpha,[b]_\beta)$ 的两项数据同时可实现，当且仅当有 $u$ 使 $a\alpha u\beta b$。要求对所有 $a(\alpha\vee\beta)b$ 都存在这样的 $u$，正是 $\alpha\vee\beta=\alpha\circ\beta$，它与可置换等价。若并等于全关系，任何两类在共同商中都相同，因而自动相容。

## 8.2　为什么第三条同余需要分配律

**定理 8.3（有限同余拼接的判据）。** 对非空代数 $\mathbf A$，下列条件等价：
1. 任意有限列同余的逐对相容商数据都有共同代表。
2. 任意三条同余的逐对相容商数据都有共同代表，允许同余重复。
3. $\mathbf A$ 上任两条同余都可置换，并且 $\operatorname{Con}(\mathbf A)$ 是分配格。

在这三个等价条件成立时，令 $\eta=\bigwedge_i\theta_i$，则自然映射
$$
\mathbf A/\eta\longrightarrow\prod_{i=1}^n\mathbf A/\theta_i,\qquad
[a]_\eta\longmapsto([a]_{\theta_i})_i
$$
把左侧同构到所有逐对相容元组组成的子代数。

**证明。** 从第 1 项到第 2 项直接限制列表长度。为由第 2 项推出第 3 项，先取三条同余为 $\alpha,\beta,\nabla_A$。若前两项的商数据相容，则再指定全关系商中的唯一类，自动与前两项都相容。因此任意两项相容数据可以拼接，由命题 8.2 得任两条同余都可置换。

现在任取 $\alpha,\beta,\gamma$，以及满足
$$
x\,\bigl((\gamma\vee\alpha)\wedge(\gamma\vee\beta)\bigr)\,y
$$
的两个元素。考虑三项 $([x]_\alpha,[x]_\beta,[y]_\gamma)$。前两项用的是同一个 $x$，它们相容；其余两对正由上式保证相容。若 $u$ 是共同代表，则 $x\,(\alpha\wedge\beta)\,u$ 且 $u\,\gamma\,y$，于是 $x$ 和 $y$ 在 $(\alpha\wedge\beta)\vee\gamma$ 下等同。由此得到
$$
(\gamma\vee\alpha)\wedge(\gamma\vee\beta)\subseteq\gamma\vee(\alpha\wedge\beta).
$$
反向包含总成立，因为右侧的两项 $\gamma,\alpha\wedge\beta$ 都包含在 $\gamma\vee\alpha$ 与 $\gamma\vee\beta$ 中。这就是并对交的分配律；它也蕴含交对并的分配律，因为
$$
(x\wedge y)\vee(x\wedge z)
=\bigl((x\wedge y)\vee x\bigr)\wedge\bigl((x\wedge y)\vee z\bigr)
=x\wedge(x\vee z)\wedge(y\vee z)
=x\wedge(y\vee z)
$$
是任意格元素 $x,y,z$ 应用已证律与吸收律所得。因而同余格是分配格。

最后由第 3 项推出第 1 项。空列和一项的情形直接成立；两项见命题 8.2。设前 $n-1$ 项已用共同代表 $b$ 拼好，记 $\eta_0=\bigwedge_{i<n}\theta_i$。对每个 $i<n$，由 $b\theta_i a_i$ 和逐对相容性，$b$ 与 $a_n$ 属于同一个 $\theta_i\vee\theta_n$ 类。分配律给出
$$
\bigwedge_{i<n}(\theta_i\vee\theta_n)=\eta_0\vee\theta_n,
$$
所以 $b$ 与 $a_n$ 也在这个并下等同。由可置换性和命题 6.2，可选 $u$ 使 $b\eta_0 u\theta_n a_n$。第一步同时保留了前 $n-1$ 个商值，第二步说明 $u$ 已符合最后一个商值。这样完成归纳。

最后的映射是同态，因为每个坐标都是自然商映射；全体坐标相等恰好意味着在 $\eta$ 下等同，故它单射。其像中的数据总逐对相容，而刚才证明每个逐对相容元组都在像中。因此这些元组构成子代数，映射到该像为同构。

**例题 8.4（整数的三个余数）。** 在加法群 $\mathbb Z$ 中，模 $d$ 的同余由两元素之差属于 $d\mathbb Z$ 给出。模 $d$ 与模 $e$ 的并是模 $\gcd(d,e)$，因为生成的子群是 $d\mathbb Z+e\mathbb Z$；交是模 $\operatorname{lcm}(d,e)$，因为需要同时被 $d,e$ 整除。对正整数，$\gcd$、$\operatorname{lcm}$ 在每个素数指数上的运算分别是 $\min$、$\max$，因此分配律成立；把零子群 $0\mathbb Z$ 的各指数理解为 $+\infty$，也涵盖它。群的同余可置换由第六章的 Mal'cev 项给出，所以定理 8.3 可用。

例如指定模 $6$、$10$、$21$ 的余数分别是 $1,3,16$。两两的最大公因数是 $2,3,1$，相应的余数确实相等。先同时满足前两项，检验 $13$ 是一个解，而两解之差须被 $6$、$10$ 同时整除，所以全部为 $13+30k$；再要求 $13+30k\equiv16\pmod{21}$，即 $3k\equiv1\pmod7$，所以 $k\equiv5\pmod7$，得到 $163+210\mathbb Z$。唯一性是模最小公倍数 $210$，不是在整数中只剩一个解。

## 8.3　能换序，还不一定能一起拼

**例题 8.5（任意两项能拼，三项不能同取）。** 令 $\mathbf A$ 为向量空间 $\mathbb F_2^2$，取三个到 $\mathbb F_2$ 的线性读数
$$
p_1(x,y)=x,\qquad p_2(x,y)=y,\qquad p_3(x,y)=x+y.
$$
以 $\theta_i=\ker p_i$ 记它们的**核同余**，即读数相等的元素对，而不是零向量的原像。对任意两项，两个不同的非零线性形式在二维空间上线性无关，所以任意一对读数均能同时实现；特别地，任意两项指定值逐对相容。三项却不能同时取成 $(0,0,1)$，因为前两个零已经迫使 $x+y=0$。

原因不是同余不能换序：模的加法给出了 Mal'cev 项 $x-y+z$。而是在 $\theta_1,\theta_2,\theta_3$ 中任两条的交为相等关系、并为全关系。交为相等关系，是因为任两个线性形式的读数组合都为单射；并为全关系，是因为任意两项商数据都可以实现，因而按定义 8.1 都映到共同商中的同一类。因此
$$
\theta_3\vee(\theta_1\wedge\theta_2)=\theta_3
\ne\nabla_A
=(\theta_3\vee\theta_1)\wedge(\theta_3\vee\theta_2).
$$
缺少的恰是归纳拼接时那条分配律。反过来，只有分配律也不够：三元素链的格同余按两个切口的保留与去掉组成一个布尔格（见练习 7.1 的区间证明），但第六章练习 6.1 给出一对不置换的同余。两种条件在证明中有明确且不同的作用。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 求同时模 $8$ 余 $5$、模 $12$ 余 $1$、模 $18$ 余 $7$ 的全部整数。若只把模 $18$ 的余数改为 $3$，哪一对商数据不再相容？

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 在向量空间 $k^3$ 取三个投影 $(x,y,z)\mapsto(y,z),(x,z),(x,y)$。求任两条核同余的并合及对应的共同商，并描述三个商的逐对相容元组。为什么这些相容元组都能实现，即使 $\operatorname{Con}(k^3)$ 一般不分配？

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 在定理 8.3 的条件下，若任两条不同位置的同余并合都是全关系，证明商 $\mathbf A/(\bigwedge_i\theta_i)$ 自然同构于全部商的整个直积。对加法群 $\mathbb Z/60\mathbb Z$，应用到模 $3,4,5$ 的同余，求同时给出余数 $(1,3,2)$ 的元素。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 在四元素链 $0<1<2<3$ 中，令 $\alpha$ 的类为 $\{0,1\},\{2,3\}$，$\beta$ 的类为 $\{0\},\{1,2\},\{3\}$，$\gamma$ 的类为 $\{0,1,2\},\{3\}$。证明它的同余格分配，并计算 $\alpha\vee\beta,\alpha\vee\gamma,\beta\vee\gamma$。构造一组逐对相容而没有共同代表的三项商数据。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 对加法群 $\mathbb Z$，在模 $2^n$ 的商中指定 $r_n=\sum_{0\le 2j<n}2^{2j}$ 的剩余类，其中 $n=1,2,\ldots$，求和下标 $j$ 是整数。证明任取有限多项都有共同代表，却没有整数同时实现全部数据。指出定理 8.3 哪个条件限制了它的结论。

</div>
