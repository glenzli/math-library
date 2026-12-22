# 第八章　泛包络代数与 PBW 定理

Lie 代数只规定两个元素的括号，并没有规定怎样把三个元素相乘。若要用结合代数中的交换子实现这些括号，最直接的办法是允许所有字，再把 $xy-yx$ 和给定的 $[x,y]$ 认成同一个元素。但这些等式会不会连原来的一次字也一并压没？关键在于三字同时出现两个可交换的位置时，两种消元次序是否一致；Jacobi 恒等式正好管住这个冲突。

## 8.1　用本原元给括号一个结合代数的家

固定域 $k$。设 $\mathfrak g$ 是有限维 Lie 代数，括号双线性、满足 $[x,x]=0$ 和 Jacobi 恒等式。用 $[x,x]=0$ 的写法是为了也涵盖特征 $2$；它蕴含 $[x,y]=-[y,x]$。设 $T(\mathfrak g)$ 为张量代数，将 $\mathfrak g$ 视为它的一次分量。

**定义 8.1（泛包络代数）。** 令
$$
U(\mathfrak g)=T(\mathfrak g)\big/\bigl(xy-yx-[x,y]:x,y\in\mathfrak g\bigr),
\tag{8.1}
$$
括号外的圆括号表示生成的双边理想。记 $\iota:\mathfrak g\to U(\mathfrak g)$ 为自然线性映射。因为定义关系，$\iota$ 把 Lie 括号送成结合代数中的交换子。若一个线性映射 $\varphi:\mathfrak g\to A$ 将 Lie 括号送成含幺结合代数 $A$ 的交换子，则依张量代数的自由性质，$\varphi$ 唯一延拓为 $T(\mathfrak g)\to A$ 的保幺代数映射，而且该映射杀掉所有定义关系。因此它唯一经 $U(\mathfrak g)$ 分解。这是「泛」所指的性质，并不先假定 $\iota$ 单射。

**命题 8.2（泛包络的 Hopf 结构）。** $U(\mathfrak g)$ 有一个 Hopf 结构，使各 $\iota(x)$ 本原；乘法、单位和 $\Delta,\varepsilon,S$ 都从 $T(\mathfrak g)$ 下传。

**证明。** [第四章](04_connected_graded_antipodes_and_duals.md)已经给 $T(\mathfrak g)$ 构造了 Hopf 结构，其中每个一次字都是本原元。[第三章](03_grouplike_and_primitive_elements.md)命题 3.5 说明本原元的交换子仍本原，故 $xy-yx-[x,y]$ 是两个本原元的差，也是本原元。由[第七章](07_hopf_ideals_and_group_quotients.md)命题 7.4，这些元素生成 Hopf 理想。取 Hopf 商即得结论。尤其
$$
\Delta(\iota(x))=\iota(x)\otimes1+1\otimes\iota(x),\quad
\varepsilon(\iota(x))=0,\quad S(\iota(x))=-\iota(x).
$$
乘法及反极在更长的字上由各自的相容规则决定。后文无歧义时，直接用 $x$ 表示 $\iota(x)$。

## 8.2　每个字都可以重排

选 $\mathfrak g$ 的一组有序基 $x_1,\ldots,x_n$。在张量代数里遇见相邻的逆序对 $x_jx_i$（$j>i$），可以用式 (8.1) 进行一次替换
$$
x_jx_i\ \longmapsto\ x_ix_j+[x_j,x_i],
\tag{8.2}
$$
其中右侧的括号按选定基展开为一次字的线性组合。若替换位于一个较长的字内，保留其前缀与后缀。

给一个字记录二元组「字长、逆序对数」，按字长优先进行比较。右侧的交换项保持字长，却使逆序对数减 $1$：被交换的两个位置相邻，与字中其他位置的逆序总数不变。括号项则把两个位置变成一个，字长严格变小。因此每个产生的字都比原字小。沿这次序归纳，任何字都能被换成若干个有序字的线性组合。有序字是
$$
x_1^{a_1}\cdots x_n^{a_n},\qquad a_i\ge0 ,
$$
其中所有指数为零时取空字 $1$。到这一步只得到张成；若不同消元顺序给出不同的有序组合，不能把它们直接叫作基。

## 8.3　Jacobi 恒等式消除唯一的重叠冲突

**定理 8.3（Poincaré–Birkhoff–Witt 定理）。** 全部有序字在 $U(\mathfrak g)$ 中的像组成一组 $k$-基。特别地，$\iota:\mathfrak g\to U(\mathfrak g)$ 是单射。

**证明。** 按上一节的次序作强归纳，为每个自由字赋予一个有序组合 $N(w)$，并证明其不依赖第一处选哪个逆序对。若字已排序，令 $N(w)=w$。否则任取一次替换，对输出中较小的字分别取已确定的 $N$ 并线性求和。要比较两处可选的替换，只需讨论这两处的位置关系。

两处若不相交，先在一处替换，再按线性在另一处替换，两种顺序得到完全相同的组合：两个局部替换作用在不同的字段内，一处的两个字母是否被换成括号项，不改变另一处。中间出现的每个字都较小，其 $N$ 已与选择无关，故两种第一步给出同一个 $N(w)$。

两处若重叠，原字局部为 $xyz$，其中 $x>y>z$ 按基的次序排列。先换左对，再在三字项上依次交换，得到
$$
zyx+[y,z]x+y[x,z]+[x,y]z.
$$
先换右对，同样将三字项排好，则得到
$$
zyx+z[x,y]+[x,z]y+x[y,z].
$$
这些计算都保留原字在三字外的前后文。两式之差在局部只剩三个长度二的交换子。对这些比原字短的项，归纳假设允许我们先在这对位置使用式 (8.2)：若一对已经有序，就对反序项使用该式；若两字相同，交换子与括号均为零。按双线性展开，可将三个交换子分别换成对应的 Lie 括号。于是两式正规化后的差等于在相同前后文中正规化
$$
[[y,z],x]+[y,[x,z]]+[[x,y],z],
$$
这由 Jacobi 恒等式等于零。两项三字交换已经排出的 $zyx$ 恰相消。所有可能的首步比较至此完成，故归纳给出了唯一的 $N(w)$。

将 $N$ 线性延拓到张量代数。用相邻对的同一比较，$N$ 在任意前后文中均把 $xy-yx$ 与 $[x,y]$ 送到同一结果；先对基向量验证，再双线性延拓。因此式 (8.1) 中的双边理想整个落在 $\ker N$ 中。反过来，每次替换都由定义关系给出，所以每个字在 $U(\mathfrak g)$ 中与其 $N(w)$ 同类。于是有序字张成 $U(\mathfrak g)$；若有序字的一个线性组合在商中为零，它属于定义理想，再施 $N$ 既应为零又保持逐项不变，故每个系数都为零。特别地，各一次字独立，$\iota$ 单射。

这一证明不除以任何正整数。对换相邻字的代价是低一阶的括号，决定重排是否一致的不是域的特征，而是括号是否满足 Jacobi 恒等式。

## 8.4　最高次项里的本原元

记 $F_dU$ 为由长度至多 $d$ 的字张成的子空间，约定 $F_{-1}U=0$，令 $\operatorname{gr}U=\bigoplus_{d\ge0}F_dU/F_{d-1}U$。定义关系的交换误差低一阶，所以各一次符号在 $\operatorname{gr}U$ 中可交换。用 PBW 基逐次取最高阶，有序字的符号在每阶构成一组基，因此
$$
\operatorname{gr}U(\mathfrak g)\cong \operatorname{Sym}(\mathfrak g).
\tag{8.3}
$$
这是分次代数同构，不是说原来的 $U(\mathfrak g)$ 就可交换。余乘保存张量积的**总长度**过滤，即将 $F_d U$ 送入 $\sum_{i+j\le d}F_iU\otimes F_jU$；这是因为每个一次字的两个余乘项各有总长度一。由 PBW 的张量基可知该过滤的分次张量空间就是 $\operatorname{gr}U\otimes\operatorname{gr}U$。在式 (8.3) 下，余乘在每个一次符号上仍为本原余乘。

**推论 8.4（零特征时的本原空间）。** 若 $\operatorname{char}k=0$，则 $U(\mathfrak g)$ 的本原元恰是 $\iota(\mathfrak g)$。若 $\operatorname{char}k=p>0$ 且 $\mathfrak g\ne0$，则本原空间严格包含 $\iota(\mathfrak g)$。

**证明。** 对一个非零本原元 $h$，取其最高长度 $d$。因本原元的余单位是零，$h$ 不能只是非零常数，故 $d\ge1$。由刚才的余乘过滤，$h$ 的最高次符号 $P$ 在 $\operatorname{Sym}(\mathfrak g)$ 中仍是本原元。把两份变量记为 $X,Y$，即有 $P(X+Y)=P(X)+P(Y)$。令 $Y=X$，利用 $P$ 齐次，得到 $(2^d-2)P(X)=0$。在特征零且 $d>1$ 时不可能，所以 $d=1$。此时 $h$ 是常数和一次字的和，再用 $\varepsilon(h)=0$ 去掉常数，得到 $h\in\iota(\mathfrak g)$。逆向由构造即得。

在特征 $p>0$，任一非零基向量 $x$ 的幂 $x^p$ 是本原元：在 $\Delta(x)=x\otimes1+1\otimes x$ 中两项交换，且二项式的中间系数在 $k$ 中为零。PBW 基表明 $x^p$ 是一个真正的 $p$ 次有序字，不属于长至多一的空间。这给出严格包含。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 设 $\mathfrak g=kx\oplus ky$ 的括号为零。给出 $U(\mathfrak g)$ 的 Hopf 代数形式，并分别在特征零、特征 $p>0$ 时求出全部本原元。提示：若多项式 $f$ 在两个变量上满足加法公式，可将 $(x,y)$ 分解为 $(x,0)+(0,y)$。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 设 $\mathfrak g$ 有基 $x<y<z$，唯一可能非零的基本括号为 $[x,y]=z$，且 $z$ 中心。将 $y^2x^2$ 展开为有序字的组合，再计算 $\Delta(xy)$ 和 $S(xy)$，后者也写成有序形式。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 设 $\mathfrak g=kx\oplus kh$，$[h,x]=x$。证明在 $U(\mathfrak g)$ 中有 $hx^m=x^m(h+m)$，以及 $h^m x=x(h+1)^m$ 对所有 $m\ge0$ 成立。在特征 $p>0$ 时证明 $x^p$、$h^p-h$ 都是中心的本原元。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 设 $\mathfrak a$ 是 $\mathfrak g$ 的 Lie 理想。证明从 $U(\mathfrak g)$ 到 $U(\mathfrak g/\mathfrak a)$ 的自然映射是满射 Hopf 态射，且核是由 $\iota(\mathfrak a)$ 生成的双边理想。把一组 $\mathfrak a$ 的基扩为 $\mathfrak g$ 的基，用 PBW 基解释哪些有序字落入核、哪些在商中留下。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 证明在任意特征下，$U(\mathfrak g)$ 中唯一的群状元是 $1$。再直接检查它的余乘是余交换的，说明这不要求 $U(\mathfrak g)$ 的乘法交换。

</div>
