# 第六十章：把群胚跨度合成变成矩阵乘法

集合的跨度能给矩阵：每个中间对象贡献一条从源到目标的路径，连接两段路径对应矩阵乘法。群胚也可这么做，但有两个位置容易数错：矩阵元素要沿带权纤维求和，路径相接还要指定中间对象的同构。我们把两种权重当场展开并验证它们精确吻合，再看为什么反转跨度得到的是加权伴随而非直接转置。

## 60.1 矩阵的一列记录一个源同构类

沿用上一章的有限群胚和宇宙约定。对有限群胚 $\mathcal X$，记 $V(\mathcal X)$ 为在 $\pi_0(\mathcal X)$ 上取值于有理数的函数空间。写 $a_{\mathcal X}(x)$ 为对象 $x$ 的自同构群阶。

**定义 60.1.** 对有限群胚跨度（span）$\mathcal X\xleftarrow{p}\mathcal M\xrightarrow{q}\mathcal Y$，定义线性算子 $T_{\mathcal M}:V(\mathcal X)\to V(\mathcal Y)$。它在目标同构类 $[y]$ 的值由 $q$ 的同伦纤维给出：

$$
(T_{\mathcal M}f)([y])=
\sum_{[m,\beta]\in\pi_0(\mathcal M_y)}
\frac{f([p(m)])}{|\operatorname{Aut}_{\mathcal M_y}(m,\beta)|}.
\tag{60.1}
$$

目标代表更换成同构对象时，后复合同构给出两个纤维的等价，且不改变 $f([p(m)])$，故 (60.1) 定义良好。把源和目标的同构类依次当列、行，用上一章按中间同构类拆分纤维的计算得到矩阵元素

$$
K_{\mathcal M}(y,x)=a_{\mathcal Y}(y)
\sum_{\substack{[m]\in\pi_0(\mathcal M)\\ {[p(m)]}=[x],\ [q(m)]=[y]}}
\frac{1}{a_{\mathcal M}(m)}.
\tag{60.2}
$$

这个公式也表明：若中间群胚等价且两个到端点的函子在等价下自然同构，得到同一矩阵，因为中间类、自同构群阶和两端同构类都保持。恒等跨度的两条边均为恒等函子，只有相同的行、列才出现项，唯一贡献为 $a_{\mathcal X}(x)/a_{\mathcal X}(x)=1$，所以得到恒等矩阵。

## 60.2 相接的路径必须指定如何对齐中间对象

再给一个跨度 $\mathcal Y\xleftarrow{r}\mathcal N\xrightarrow{s}\mathcal Z$。将它与前一个跨度相接的中间群胚是同伦拉回 $\mathcal M\times^h_{\mathcal Y}\mathcal N$。它的对象是 $(m,n,\eta)$，其中 $\eta:q(m)\xrightarrow{\sim}r(n)$；箭头 $(m,n,\eta)\to(m',n',\eta')$ 由原来两边的箭头 $u:m\to m'$、$v:n\to n'$ 组成，要求 $\eta'\circ q(u)=r(v)\circ\eta$。复合由两边的复合给定，对端点的函子分别取 $p(m)$ 和 $s(n)$。

**定理 60.2（计数与合成）.** 对上述两个跨度，

$$
T_{\mathcal M\times^h_{\mathcal Y}\mathcal N}=T_{\mathcal N}T_{\mathcal M}.
\tag{60.3}
$$

**证明.** 固定一对中间同构类 $[m]$、$[n]$，其在 $\mathcal Y$ 的像须有同一个类 $[y]$，否则没有可选的中间同构。有同一类时，保留一对代表对象并允许所有 $\eta$，所得全子群胚与拉回中对应部分等价：任一对同类对象先用两条同构换回代表，连同中间同构一并运输即可。在这一部分，群 $\operatorname{Aut}_{\mathcal M}(m)\times\operatorname{Aut}_{\mathcal N}(n)$ 在集合 $\operatorname{Iso}_{\mathcal Y}(q(m),r(n))$ 上作用，把 $\eta$ 送至 $r(v)\circ\eta\circ q(u)^{-1}$。集合大小为 $a_{\mathcal Y}(y)$，因此其群胚基数为

$$
\frac{a_{\mathcal Y}(y)}{a_{\mathcal M}(m)a_{\mathcal N}(n)}.
$$

拉回由有限个这样的部分组成，故也有限。对固定输入类 $[x]$ 和输出类 $[z]$，(60.2) 将每一部分的群胚基数乘 $a_{\mathcal Z}(z)$，再在所有吻合的部分求和。先按 $[y]$ 分组，两个分量的和拆开，恰好得到

$$
K_{\mathcal M\times^h_{\mathcal Y}\mathcal N}(z,x)
=\sum_{[y]\in\pi_0(\mathcal Y)}K_{\mathcal N}(z,y)K_{\mathcal M}(y,x).
$$

这就是 (60.3) 的矩阵形式。这里中间的自同构因子来自中间同构的选择，不来自改变矩阵基。

## 60.3 反向跨度对应哪个伴随

**命题 60.3.** 用正定双线性型

$$
\langle f,g\rangle_{\mathcal X}=
\sum_{[x]\in\pi_0(\mathcal X)}\frac{f([x])g([x])}{a_{\mathcal X}(x)}
$$

给函数空间加权。将 $\mathcal M$ 的两条边对换得到反向跨度 $\mathcal M^{\mathrm{op}}$。它满足 $\langle T_{\mathcal M}f,g\rangle_{\mathcal Y}=\langle f,T_{\mathcal M^{\mathrm{op}}}g\rangle_{\mathcal X}$。

**证明.** 将左边按 (60.2) 展开，目标权重 $1/a_{\mathcal Y}(y)$ 刚好消去矩阵公式的因子 $a_{\mathcal Y}(y)$。于是左边等于对 $\mathcal M$ 的各同构类求和，项为 $f([p(m)])g([q(m)])/a_{\mathcal M}(m)$。按源类而非目标类分组，便得到右边，因为反向矩阵中出现的因子 $a_{\mathcal X}(x)$ 同样与源的权重抵消。

**例 60.4.** 源群胚是离散两点 $x_0,x_1$，目标是 $BC_2$。中间群胚取 $*\amalg BC_2$，两个分量分别送到 $x_0$、$x_1$；右边从点分量送入目标，另一分量用恒等。直算 (60.2) 给 $K_{\mathcal M}=(2,1)$，而反向矩阵是 $K_{\mathcal M^{\mathrm{op}}}=(1,1/2)^{\mathsf T}$，故相接一次在源空间得到

$$
K_{\mathcal M^{\mathrm{op}}}K_{\mathcal M}
=\begin{pmatrix}2&1\\1&1/2\end{pmatrix}.
$$

左上角的二就来自两个点分量相接时的两条中间同构；右下角的二分之一来自两个带阶二自同构的分量对齐后保留下来的权。若把反向跨度误作普通转置，这两个数都不同。这里限于有限群胚与有理值函数，一般无限群胚的求和还需额外收敛条件。

## 练习

[查看本章答案](SOLUTIONS.md#第六十章)

<div data-mb-exercise="ct-60-1">

**练习 60.1.** 在离散有限群胚中分别以矩阵 $\begin{pmatrix}1&2\\0&1\end{pmatrix}$ 和 $\begin{pmatrix}3&1\end{pmatrix}$ 给两个跨度的中间对象数。直接按两条中间路径的端点配对计数，求合成矩阵，并核对 (60.3)。

</div>

<div data-mb-exercise="ct-60-2">

**练习 60.2.** 取跨度 $*\leftarrow BC_3\to BC_6$，其中右边同态送生成元到 $2\pmod6$。求正向和反向的矩阵各自唯一的元素，并用两个函数空间的权重直接核对其伴随关系。

</div>

<div data-mb-exercise="ct-60-3">

**练习 60.3.** 令 $q:*\to BC_2$；把跨度 $*\xleftarrow{\operatorname{id}}*\xrightarrow{q}BC_2$ 和其反向复合。分别计算严格拉回与同伦拉回的群胚基数，并说明哪一个吻合两个线性算子的乘积。

</div>

<div data-mb-exercise="ct-60-4">

**练习 60.4.** 设函数 $h$ 在 $\mathcal M$ 的类上取值，函数 $g$ 在 $\mathcal Y$ 的类上取值。记 $q_!$ 为按 (60.1) 沿 $q$ 求和的运算，在纤维上逐项证明 $q_!(h\,q^\ast g)=q_!(h)g$，其中 $h\,q^\ast g$ 是逐点乘积。

</div>

<div data-mb-exercise="ct-60-5">

**练习 60.5.** 用自然余数同态组成跨度 $BC_2\leftarrow BC_6\to BC_3$，以及 $BC_3\leftarrow BC_{12}\to BC_4$。分别算两个单元素矩阵，再直接从拉回的对象和自同构群求合成矩阵，核对二者相乘。

</div>
