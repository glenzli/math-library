# 第一百六十一章　有限滤过向量空间及其伴随分次

有限递增滤过给出一列嵌套子空间及其逐层维数增量，但各层补空间须另行选取。本章研究有限递增滤过，说明如何选择适配基并构造伴随分次空间。然后考虑保持滤过的线性映射，比较保滤过映射与其诱导分次映射的秩，证明两秩相等的充要条件为严格性。仅知道分次映射可能不足以恢复原映射的秩，因为像可能落在较低输出层。

## 161.1 有限递增滤过与适配基

设 $V$ 为数域 $\mathbb F$ 上的有限维线性空间。称一列子空间
$$
0=F_0V\subseteq F_1V\subseteq\cdots\subseteq F_rV=V
\tag{161.1}
$$
为一个有限递增滤过，其中 $r\ge1$，允许连续两层相等。一个有序基称为适配此滤过，若每个 $F_iV$ 都由有序基中的初始向量组张成。

**命题 161.1（适配基的存在性）。** 每个有限递增滤过都有适配基。具体而言，可以选择子空间 $E_i\subseteq F_iV$，使
$$
F_iV=F_{i-1}V\oplus E_i
=\bigoplus_{k=1}^iE_k,\qquad 1\le i\le r.
$$

**证明。** 在 $F_iV$ 内选择 $F_{i-1}V$ 的任意线性补空间 $E_i$，由有限维空间基的扩充保证存在。从 $F_0V=0$ 出发，逐层展开直和，得到第二个等号。按层次拼接 $E_1,\ldots,E_r$ 各自的任意有序基，即可得到所需适配基。若 $F_iV=F_{i-1}V$，则取 $E_i=0$ 即可，该层不增加基向量。$\square$

子空间 $E_i$ 的选取通常不由滤过唯一决定。因此定义伴随分次空间
$$
\operatorname{gr}_i^F V=F_iV/F_{i-1}V,\qquad
\operatorname{gr}^F V=\bigoplus_{i=1}^r\operatorname{gr}_i^F V.
$$
每个分次空间不依赖补空间的选择，且 $\dim\operatorname{gr}_i^F V=\dim F_iV-\dim F_{i-1}V$。对各层维数差求和，得 $\dim\operatorname{gr}^F V=\dim V$。选定上述分裂后，每个 $E_i$ 通过商映射与第 $i$ 层商空间同构，从而得到 $V$ 与 $\operatorname{gr}^F V$ 的一个线性同构，但这个同构一般不由滤过唯一确定。

## 161.2 保滤过映射及其诱导分次映射

设 $V,W$ 分别有长度同为 $r$ 的滤过 $F,G$。线性映射 $f:V\to W$ 称为保滤过，若
$$
f(F_iV)\subseteq G_iW\qquad(0\le i\le r).
$$
它在第 $i$ 层诱导线性映射
$$
\operatorname{gr}_if:F_iV/F_{i-1}V\longrightarrow
G_iW/G_{i-1}W,\quad [v]\longmapsto[f(v)].
$$
若代表元之差属于 $F_{i-1}V$，则相应像之差属于 $G_{i-1}W$，故定义良好。取各层诱导映射的直和，称为 $\operatorname{gr}f$。在两个保滤过映射可复合时，逐层取代表可知 $\operatorname{gr}(gf)=(\operatorname{gr}g)(\operatorname{gr}f)$。

若两个空间都取适配基并按层号递增分块，则第 $i$ 个输入块的像只可能位于编号不大于 $i$ 的输出块中。因此 $f$ 的矩阵是分块上三角形式（各对角块允许为矩形），而 $\operatorname{gr}_if$ 由第 $i$ 个对角块表示。对角块之外的非零项仍可能对 $f$ 的整体秩作贡献。

## 161.3 严格性与分次秩比较

对保滤过映射 $f$，记 $I=\operatorname{im}f$。称 $f$ 是严格的，若
$$
f(F_iV)=I\cap G_iW\qquad(0\le i\le r).
\tag{161.2}
$$
严格性并不要求 $f$ 满秩，而是要求落在每个输出滤过层的像均能在相应输入滤过层内取得原像。

**定理 161.2（分次秩及严格性判据）。** 对任意保滤过映射 $f$，
$$
\operatorname{rank}(\operatorname{gr}f)\le \operatorname{rank}f.
\tag{161.3}
$$
等号成立当且仅当 $f$ 严格。

**证明。** 记 $U_i=f(F_iV)$，$I_i=I\cap G_iW$。每层分次像由 $[u]$（$u\in U_i$）组成，作为 $G_iW/G_{i-1}W$ 的子空间，包含于 $I_i$ 在同一商空间中的像。后一像与 $I_i/I_{i-1}$ 自然同构，因为 $I_i\cap G_{i-1}W=I_{i-1}$。所以
$$
\operatorname{rank}(\operatorname{gr}_if)
\le \dim I_i-\dim I_{i-1}.
$$
对所有 $i$ 求和，左边是分次映射的秩，右边由 $I_0=0,I_r=I$ 化为 $\dim I$，得到 (161.3)。

若 $f$ 严格，各层 $U_i=I_i$，每个不等式都是等式。反过来，若总秩相等，每层的非负维数差都必须为零。因此各商空间中的两个嵌套像子空间相等，即
$$
I_i=U_i+I_{i-1}.
$$
从 $U_0=I_0=0$ 开始归纳，假设 $I_{i-1}=U_{i-1}$，并利用 $U_{i-1}\subseteq U_i$，即可得到 $I_i=U_i$。所以 $f$ 严格。$\square$ 上述比较还给出逐层秩损失的精确式：$\operatorname{rank}f-\operatorname{rank}(\operatorname{gr}f)=\sum_{i=1}^r\dim(I_i/(U_i+I_{i-1}))$。事实上，第 $i$ 层分次像是 $(U_i+I_{i-1})/I_{i-1}$（嵌入 $G_iW/G_{i-1}W$），而 $I_i/I_{i-1}$ 是像的诱导分次空间；两者维数差即上述商的维数。对各层求和便得公式，所有这些商为零等价于严格性。

**例 161.3（分次秩下降的反例）。** 令 $V=W=\mathbb R^2$，两边均取第一层 $\mathbb Re_1$，第二层为全空间。若 $f(e_1)=0,f(e_2)=e_1$，它保滤过而非严格，因为 $f(F_1V)=0$ 但 $I\cap G_1W=\mathbb Re_1$。两个分次映射全零，然而 $f$ 的秩为一。分次映射未记录第二层映入第一层的非零像。

## 161.4 诱导滤过与分次短正合列

若 $U$ 是 $V$ 的子空间，定义
$$
F_iU=U\cap F_iV,\qquad F_i(V/U)=(F_iV+U)/U.
$$
它们分别为子空间与商空间的诱导滤过。包含 $a:U\hookrightarrow V$ 和商映射 $b:V\to V/U$ 都是严格保滤过映射。

**命题 161.4（诱导滤过短正合列）。** 在上述诱导滤过下，每个次数 $1\le i\le r$ 上的序列
$$
0\longrightarrow\operatorname{gr}_iU
\xrightarrow{\operatorname{gr}_ia}\operatorname{gr}_iV
\xrightarrow{\operatorname{gr}_ib}\operatorname{gr}_i(V/U)
\longrightarrow0
$$
正合。

**证明。** 若 $u\in F_iU$ 在 $\operatorname{gr}_iV$ 的像为零，则 $u\in F_{i-1}V$，故 $u\in F_{i-1}U$。因此第一个映射单射。第二个诱导映射满射，因为商空间第 $i$ 层的元素均可由 $F_iV$ 取得代表元。

若 $v\in F_iV$ 的类属于第二个映射的核，则 $v+U$ 属于 $F_{i-1}(V/U)$。由后者定义，可写 $v=v_0+u$，其中 $v_0\in F_{i-1}V$、$u\in U$。由 $v_0,v\in F_iV$ 得 $u\in F_iU$，所以 $[v]=[u]$ 属于第一个映射的像。反向包含成立，因为 $u$ 在原商空间中就是零。故各处均正合。$\square$

因此取伴随分次保持这一诱导滤过短正合列的逐层正合性。若中间两个映射只是任意保滤过而不具严格性，则不能保证取分次后正合。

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
