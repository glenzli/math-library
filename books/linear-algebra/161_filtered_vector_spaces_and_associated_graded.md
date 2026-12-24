# 第一百六十一章　有限滤过、适配基与伴随分次空间

把一个线性空间分成若干直和分量时，各分量既有确定的维数，又是实际选定的子空间。如果只知道一系列逐渐增大的子空间，则每次增加了多少方向仍是固有信息，而这些方向具体选成哪个补空间却需要额外决定。本章研究这种称为滤过的结构，说明如何选择适配基并记录各层商空间。然后考虑保持滤过的线性映射，比较映射本身的秩与它在各层留下的秩，并用严格性条件说明两者什么时候完全一致。这个区分在研究多层次线性问题时尤其重要，因为仅阅读同层映射可能遗漏降到较低层的非零像。

## 161.1 滤过与适配基

设 $V$ 为数域 $\mathbb F$ 上的有限维线性空间。称一列子空间
$$
0=F_0V\subseteq F_1V\subseteq\cdots\subseteq F_rV=V
\tag{161.1}
$$
为一个有限递增滤过，其中 $r\ge1$，允许连续两层相等。一个有序基称为适配此滤过，若每个 $F_iV$ 都由基中的一个前缀张成。

**命题161.1。** 每个有限递增滤过都有适配基。更具体地，可以选择子空间 $E_i\subseteq F_iV$，使
$$
F_iV=F_{i-1}V\oplus E_i
=\bigoplus_{k=1}^iE_k,\qquad 1\le i\le r.
$$

**证明。** 在 $F_iV$ 内选择 $F_{i-1}V$ 的任意线性补空间 $E_i$，由有限维空间基的扩充保证存在。从 $F_0V=0$ 出发，反复代入各层直和，得到第二个等号。依次连接 $E_1,\ldots,E_r$ 各自的任意有序基，便得到所需适配基。若 $F_iV=F_{i-1}V$，则取 $E_i=0$ 即可，不需增加向量。$\square$

注意 $E_i$ 的选择不是滤过本身的一部分。因此定义伴随分次空间
$$
\operatorname{gr}_i^F V=F_iV/F_{i-1}V,\qquad
\operatorname{gr}^F V=\bigoplus_{i=1}^r\operatorname{gr}_i^F V.
$$
每层商空间都不依赖补空间的选择，且 $\dim\operatorname{gr}_i^F V=\dim F_iV-\dim F_{i-1}V$。求和消去中间维数，得 $\dim\operatorname{gr}^F V=\dim V$。选定命题中的分裂以后，每个 $E_i$ 通过商映射与第 $i$ 层商空间同构，于是能得到 $V$ 与 $\operatorname{gr}^F V$ 的一个线性同构，但这个同构一般不由滤过唯一确定。

## 161.2 保滤过映射与分次映射

设 $V,W$ 分别有长度同为 $r$ 的滤过 $F,G$。线性映射 $f:V\to W$ 称为保滤过，若
$$
f(F_iV)\subseteq G_iW\qquad(0\le i\le r).
$$
它在第 $i$ 层诱导线性映射
$$
\operatorname{gr}_if:F_iV/F_{i-1}V\longrightarrow
G_iW/G_{i-1}W,\quad [v]\longmapsto[f(v)].
$$
如果代表改变了 $F_{i-1}V$ 中的向量，其像改变的是 $G_{i-1}W$ 中的向量，故定义良好。各层诱导映射作直和，称为 $\operatorname{gr}f$。在两个保滤过映射可复合时，逐层取代表可知 $\operatorname{gr}(gf)=(\operatorname{gr}g)(\operatorname{gr}f)$。

若两个空间都取适配基并按从低到高的层分块，则第 $i$ 个输入块的像只可能出现在编号不大于 $i$ 的输出块中。因此 $f$ 的矩阵是分块上三角形式（各对角块允许为矩形），而 $\operatorname{gr}_if$ 正由第 $i$ 个对角块表示。对角块之外的非零项仍可能对 $f$ 的整体秩作贡献。

## 161.3 严格性与秩的准确比较

对保滤过映射 $f$，记 $I=\operatorname{im}f$。称 $f$ 是严格的，若
$$
f(F_iV)=I\cap G_iW\qquad(0\le i\le r).
\tag{161.2}
$$
这个条件的含义不是 $f$ 的秩一定满，而是属于较低输出层的每一个像，都能在对应输入层内找到一个原像。

**定理161.2。** 对任意保滤过映射 $f$，
$$
\operatorname{rank}(\operatorname{gr}f)\le \operatorname{rank}f.
\tag{161.3}
$$
等号成立当且仅当 $f$ 严格。

**证明。** 记 $U_i=f(F_iV)$，$I_i=I\cap G_iW$。每层分次像由 $[u]$（$u\in U_i$）组成，作为 $G_iW/G_{i-1}W$ 的子空间，包含于 $I_i$ 在同一商空间中的像。后一个像与 $I_i/I_{i-1}$ 自然同构，因为 $I_i\cap G_{i-1}W=I_{i-1}$。所以
$$
\operatorname{rank}(\operatorname{gr}_if)
\le \dim I_i-\dim I_{i-1}.
$$
对所有 $i$ 求和，左边是分次映射的秩，右边由 $I_0=0,I_r=I$ 消去中间项而成为 $\dim I$，得到 (161.3)。

若 $f$ 严格，各层 $U_i=I_i$，每个不等式都是等式。反过来，若总秩相等，每层的非负维数差都必须为零。因此上述两个嵌套的像子空间逐层相等，即
$$
I_i=U_i+I_{i-1}.
$$
从 $U_0=I_0=0$ 开始归纳，假设 $I_{i-1}=U_{i-1}$，并利用 $U_{i-1}\subseteq U_i$，便得到 $I_i=U_i$。所以 $f$ 严格。$\square$

**例161.3。** 令 $V=W=\mathbb R^2$，两边均取第一层 $\mathbb Re_1$，第二层为全空间。若 $f(e_1)=0,f(e_2)=e_1$，它保滤过而非严格，因为 $f(F_1V)=0$ 但 $I\cap G_1W=\mathbb Re_1$。两个分次映射全零，然而 $f$ 的秩为一。被分次映射遗漏的正是第二层降入第一层的像。

## 161.4 子空间和商空间的诱导滤过

若 $U$ 是 $V$ 的子空间，定义
$$
F_iU=U\cap F_iV,\qquad F_i(V/U)=(F_iV+U)/U.
$$
它们分别为子空间与商空间的诱导滤过。包含 $a:U\hookrightarrow V$ 和商映射 $b:V\to V/U$ 都是严格保滤过映射。

**命题161.4。** 上述定义使得每个次数 $1\le i\le r$ 上的序列
$$
0\longrightarrow\operatorname{gr}_iU
\xrightarrow{\operatorname{gr}_ia}\operatorname{gr}_iV
\xrightarrow{\operatorname{gr}_ib}\operatorname{gr}_i(V/U)
\longrightarrow0
$$
正合。

**证明。** 若 $u\in F_iU$ 在 $\operatorname{gr}_iV$ 的像为零，则 $u\in F_{i-1}V$，故 $u\in F_{i-1}U$。因此第一个映射单射。第二个映射满射，因为商空间第 $i$ 层的所有代表都可从 $F_iV$ 取出。

若 $v\in F_iV$ 的类落在第二个映射的核中，则 $v+U$ 已属于 $F_{i-1}(V/U)$。由后者定义，可写 $v=v_0+u$，其中 $v_0\in F_{i-1}V$、$u\in U$。由于 $v_0,v\in F_iV$，得到 $u\in F_iU$，所以 $[v]=[u]$ 属于第一个映射的像。反向显然成立，因为 $u$ 在原商空间中就是零。故各处均正合。$\square$

这个结论说明，在使用诱导滤过的短正合列中，取分次空间不会丢失该层的核、像关系。若中间两个映射只是任意保滤过而不具严格性，不能直接作此断言。

## 习题

<div data-mb-exercise="ch161-ex01">

**161.1** 在 $\mathbb R^4$ 中取滤过 $0\subseteq\operatorname{span}(e_1,e_2)\subseteq\operatorname{span}(e_1,e_2)\subseteq\mathbb R^4$，给出适配基和各层分次维数，并解释中间重复层如何处理。

</div>

<div data-mb-exercise="ch161-ex02">

**161.2** 两边均采用 $\mathbb R^2$ 的标准两层滤过。设 $f(e_1)=2e_1,f(e_2)=e_1+3e_2$。写出两个分次映射，计算整体秩并判断严格性。

</div>

<div data-mb-exercise="ch161-ex03">

**161.3** 采用同一标准两层滤过，设 $f(e_1)=e_1,f(e_2)=e_1$。求两层分次映射的秩，直接核对严格性，并解释为什么非单射并不妨碍严格性。

</div>

<div data-mb-exercise="ch161-ex04">

**161.4** 设 $V=\mathbb R^3$，滤过由标准基的各前缀组成，且 $U=\operatorname{span}(e_1+e_2)$。计算 $U$ 与 $V/U$ 各层分次空间的维数，验证逐层维数相加关系。

</div>

<div data-mb-exercise="ch161-ex05">

**161.5** 证明若保滤过映射 $f$ 的分次映射是同构，则 $f$ 本身是同构且严格，进而证明逆映射也保持反向的滤过。

</div>
