# 第五十六章　正合列与分裂：核与像如何组成一条可追踪的信息链

一个线性映射的核说明哪些方向被丢掉，像说明哪些方向能够传递。如果把多个映射排成一列，并要求前一个映射的像恰是后一个映射的核，就得到正合列。有限维向量空间中的短正合列总能通过选基分裂为直和，但分裂通常并不唯一。本章将这些结论作为具体线性代数构造证明，并进一步推导长有限正合列的交错维数公式、短正合列间交换图的同构判据。

## 56.1 正合性的定义与维数

固定有限维 $\mathbb F$-向量空间，其中底域为实数或复数。对线性映射组成的链
$$
\cdots\longrightarrow V_{i-1}\xrightarrow{d_{i-1}}V_i
\xrightarrow{d_i}V_{i+1}\longrightarrow\cdots
$$
称它在 $V_i$ 处正合，如果 $\operatorname{ran}d_{i-1}=\ker d_i$。若在每个所列位置均正合，称为正合列。特别地，正合意味着 $d_i d_{i-1}=0$；反过来仅有复合为零只能推出像包含于核，不保证它们相等。

若一个序列从零空间开始，$0\to U$ 的像为零；要求它在 $U$ 处正合，就等价于下一映射单射。类似地，如果序列以 $W\to0$ 结束，后者的核为整个 $W$；要求在 $W$ 处正合，就等价于前一映射满射。因此一个短正合列
$$
0\longrightarrow U\xrightarrow{i}V\xrightarrow{p}W\longrightarrow0 \tag{56.1}
$$
具体包含 $i$ 单射、$p$ 满射及 $\operatorname{ran}i=\ker p$ 三个条件。将 $i(U)$ 与 $U$ 识别，第一同构定理给 $V/i(U)\cong W$。于是 (56.1) 可以被看作某个子空间及相应商空间的具体记录。

**命题 56.1（短正合列维数）。** 若 (56.1) 正合，则
$$
\dim V=\dim U+\dim W.
$$

**证明。** 由 $i$ 单射，$\dim\operatorname{ran}i=\dim U$，又由正合性等于 $\dim\ker p$。$p$ 满射给 $\operatorname{rank}p=\dim W$。把两个维数代入 $V$ 上的秩–零度定理即得结论。$\square$

**例 56.2。** 取 $i:\mathbb R\to\mathbb R^3$ 为 $i(t)=(t,t,t)$，$p:\mathbb R^3\to\mathbb R^2$ 为 $p(x,y,z)=(x-z,y-z)$。$i$ 单射，$p$ 满射，而
$$
\ker p=\{(t,t,t):t\in\mathbb R\}=\operatorname{ran}i.
$$
所以得到短正合列。它正确地将三维空间分为一个被 $p$ 丢掉的方向和二维输出。与之对比，若只取 $i(t)=(t,0,0)$、$p(x,y,z)=z$，则仍有 $pi=0$ 且两端的单射满射成立，但 $\ker p$ 是二维平面，严格大于 $\operatorname{ran}i$，所以这不是短正合列。

## 56.2 选取截面得到分裂

固定一个短正合列 (56.1)。称线性映射 $s:W\to V$ 为 $p$ 的截面，如果 $p s=\operatorname{id}_W$；称线性映射 $r:V\to U$ 为 $i$ 的退缩，如果 $r i=\operatorname{id}_U$。

**定理 56.3（短正合列的线性分裂）。** 对有限维向量空间中的任意短正合列 (56.1)，总存在线性截面 $s$，并且对于任意这样的截面，
$$
V=i(U)\oplus s(W),\qquad
\Phi:U\oplus W\to V,\quad \Phi(u,w)=i(u)+s(w)
$$
为同构。相应存在唯一退缩 $r:V\to U$ 使 $r i=\operatorname{id}_U,\ r s=0$。

**证明。** 取 $W$ 任一基 $w_1,\ldots,w_m$。由于 $p$ 满射，可为每个 $j$ 选 $v_j\in V$ 使 $p(v_j)=w_j$。将这些基向量的值线性延拓，得到 $s:W\to V,\ s(w_j)=v_j$；在基上有 $ps=\operatorname{id}_W$，故在全空间成立。

现在对任意这样的截面与任意 $v\in V$，写
$$
v=\bigl(v-s(pv)\bigr)+s(pv).
$$
第一项被 $p$ 送为零，故属于 $i(U)$；第二项属于 $s(W)$。若 $i(u)=s(w)$，作用 $p$ 得 $0=w$，所以 $i(u)=0$；由 $i$ 单射得 $u=0$。因此直和成立，且 $\Phi$ 线性双射。每个 $v=i(u)+s(w)$ 具有唯一的 $(u,w)$，定义 $r(v)=u$ 就得到所述退缩；由直和唯一性，这种满足两个条件的退缩唯一。$\square$

在选定 $s$ 后，$i r$ 与 $s p$ 是两块的互补投影，且
$$
i r+s p=\operatorname{id}_V,\qquad
(i r)(s p)=(s p)(i r)=0.
$$
这些公式由唯一分解逐向量验证。它们就是第五十一章所讨论的直和投影在短正合列中的实例。

反过来也可以先选择退缩：若给定 $r i=\operatorname{id}_U$，则 $V=i(U)\oplus\ker r$。因为任何 $v$ 写为 $i(rv)+(v-i(rv))$，第二项在 $\ker r$ 中；交为零，因为 $r(i(u))=u$。由 $\ker p=i(U)$，$p|_{\ker r}$ 单射，且通过这一分解和 $p$ 的满射性知它也满射到 $W$。所以取其逆就是一个截面 $s$，并满足 $rs=0$。这证明截面、相容退缩和选定的直和补空间是三种等价描述。

## 56.3 分裂并不唯一：差映射的完整形式

固定一个截面 $s_0:W\to V$。

**命题 56.4（全部截面的参数化）。** 任意截面 $s:W\to V$ 都有且仅有一种表示
$$
s=s_0+i a,\qquad a\in\operatorname{Hom}_{\mathbb F}(W,U).
$$

**证明。** 若 $s$ 为截面，则 $p(s-s_0)=ps-ps_0=0$，所以 $(s-s_0)(W)\subseteq\ker p=i(U)$。因 $i:U\to i(U)$ 为同构，可定义唯一线性映射 $a=i^{-1}|_{i(U)}\circ(s-s_0)$，使 $s-s_0=ia$。反过来任意 $a:W\to U$ 都给 $p(s_0+ia)=ps_0+pia=\operatorname{id}_W$，故产生截面。$\square$

因此虽然每一条有限维向量空间的短正合列都分裂，具体分裂一般没有天然的唯一性。选择不同截面，并不改变原有的两个映射 $i,p$ 或正合关系，而是改变输出方向在中间空间中所选的代表元。若 $\dim U=r,\dim W=s$，差映射空间有维数 $rs$；当两端都非零时，至少有多种选择。

**例 56.5。** 取 $\mathbb R^2$ 中 $i(t)=(t,0)$、$p(x,y)=y$。一个截面为 $s_0(t)=(0,t)$，所有截面都可写为 $s_c(t)=(ct,t)$（$c\in\mathbb R$）。与 $s_c$ 相容的退缩是 $r_c(x,y)=x-cy$，且
$$
(x,y)=(x-cy,0)+(cy,y).
$$
随着 $c$ 改变，投影到 $i(U)$ 的斜度改变，但被 $p$ 消去的空间和输出空间保持不变。

## 56.4 有限正合列的交错维数

设一条包含两端零空间的有限正合列为
$$
0\longrightarrow V_0\xrightarrow{d_0}V_1
\xrightarrow{d_1}\cdots\xrightarrow{d_{m-1}}V_m
\longrightarrow0 .
$$
约定 $r_{-1}=r_m=0$，对 $0\le i<m$ 记 $r_i=\operatorname{rank}d_i$。

**定理 56.6（交错维数公式）。** 有
$$
\sum_{i=0}^m(-1)^i\dim V_i=0.
$$

**证明。** 对每个固定下标 $0\le i\le m$，正合性使进入 $V_i$ 的前一映射的像等于离开 $V_i$ 的后一映射的核，故该核的维数为 $r_{i-1}$；然后秩–零度给 $\dim V_i=r_{i-1}+r_i$。在两端，此公式因零映射的秩为零而同样成立。于是
$$
\sum_{i=0}^m(-1)^i\dim V_i
=\sum_{i=0}^m(-1)^i r_{i-1}
+\sum_{i=0}^m(-1)^i r_i=0,
$$
因为每个内部秩 $r_j$ 分别以互为相反数的系数 $(-1)^{j+1},(-1)^j$ 各出现一次。$\square$

短正合列维数公式就是 $m=2$ 的特例。若只知道相邻映射的复合为零，却没有正合性，则每个位置可能有某个属于核但没有前像的方向，不能无条件得到交错和为零。

## 56.5 两个短正合列之间如何传递同构

有时需要比较两个短正合列
$$
0\longrightarrow U\xrightarrow{i}V\xrightarrow{p}W\longrightarrow0,\qquad
0\longrightarrow U'\xrightarrow{i'}V'\xrightarrow{p'}W'\longrightarrow0.
$$
给定线性映射 $a:U\to U'$、$b:V\to V'$、$c:W\to W'$，假设它们满足两条交换关系
$$
bi=i'a,\qquad p'b=cp.
$$
这些条件表达了：先从端部进入中间再转换，与先转换端部再进入中间是一致的；中间转换后读出的输出，也与先读出再转换一致。

**定理 56.7（短正合列的同构判据）。** 若以上两行正合、两个方块交换，且 $a,c$ 都是同构，则 $b$ 是同构。

**证明。** 先证 $b$ 单射。若 $b(v)=0$，则 $c(p(v))=p'b(v)=0$，由 $c$ 单射得 $p(v)=0$。第一行正合，故 $v=i(u)$ 对某个 $u\in U$ 成立。再由第一交换式，$0=b(i(u))=i'(a(u))$。$i'$、$a$ 都单射，故 $u=0$，所以 $v=0$。

再证满射。任取 $v'\in V'$，由 $c$ 满射可选 $w\in W$ 使 $c(w)=p'(v')$；由 $p$ 满射可选 $v_0\in V$ 使 $p(v_0)=w$。于是
$$
p'(v'-b(v_0))=p'(v')-c(p(v_0))=0.
$$
由第二行正合，存在 $u'\in U'$ 使 $v'-b(v_0)=i'(u')$。因 $a$ 满射，选 $u\in U$ 使 $a(u)=u'$。利用第一交换式，
$$
b(v_0+i(u))=b(v_0)+i'(a(u))=v'.
$$
故 $b$ 满射，结合单射得同构。$\square$

这个证明没有要求先选择两列的兼容分裂。它直接沿着像、核和交换关系追踪向量，在更一般的代数结构中也形成常用的图表追踪思想。

## 习题

<div data-mb-exercise="ch56-ex01">

**56.1** 对 $i:\mathbb R\to\mathbb R^3,\ i(t)=(t,0,t)$ 和 $p:\mathbb R^3\to\mathbb R^2,\ p(x,y,z)=(x-z,y)$，验证它们组成短正合列，并直接构造一个截面。

</div>

<div data-mb-exercise="ch56-ex02">

**56.2** 沿用上一题的 $p$，取截面 $s(a,b)=(a,b,0)$。求满足 $ri=\operatorname{id}_{\mathbb R},rs=0$ 的退缩 $r$，验证 $ir+sp$ 为 $\mathbb R^3$ 上的恒等映射。

</div>

<div data-mb-exercise="ch56-ex03">

**56.3** 取短正合列中的 $i(t)=(t,0,0)$、$p(x,y,z)=(y,z)$。写出所有线性截面 $s:\mathbb R^2\to\mathbb R^3$ 的形式，并求每种截面对应的退缩。

</div>

<div data-mb-exercise="ch56-ex04">

**56.4** 已知有限正合列 $0\to V_0\to V_1\to V_2\to V_3\to0$ 中 $\dim V_0=2,\ \dim V_1=5,\ \dim V_3=4$。求 $\dim V_2$ 及三条连接非零空间的映射的秩，并构造一个具有这些维数的正合列。

</div>

<div data-mb-exercise="ch56-ex05">

**56.5** 上下两行均取短正合列 $0\to\mathbb R\xrightarrow{i}\mathbb R^2\xrightarrow{p}\mathbb R\to0$，其中 $i(t)=(t,0)$、$p(x,y)=y$。若 $a(t)=2t$、$c(t)=3t$，求满足 $bi=ia,\ pb=cp$ 的全部中间线性映射 $b$ 的矩阵，并验证它必为同构。

</div>
