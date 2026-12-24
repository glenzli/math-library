# 第八十三章：在两个图表之间插入一条有方向的时间

两个函子往往不相同，但可以同时画进一张图：原图放在时间零，改后的图放在时间一；在每个对象处加一条竖边，再要求每条原箭头旁的方块能交换。在范畴的神经里，这些方块不必被当作额外的规则，它们就是一个单纯柱的两个三角面。问题是：仅有两张端点图和一批竖边，什么时候真的能填完这个柱？我们会先在普通范畴中给出完整答案，再看一个普通有向路径为什么不会自动提供反向或连续拼接的单条同伦。

前置：[普通神经与复合](82_ordinary_nerves_and_segal_reconstruction.md)、[自然变换](01_categories_functors_natural_transformations.md)。

## 柱中的每个单形自带一张时间表

令 $\Delta[1]_n=\operatorname{Hom}_{\Delta}([n],[1])$。一个 $n$ 维时间表 $\tau:[n]\to[1]$ 必须弱递增：沿单形的顶点可以从零走到一，但不能走回来。柱 $X\times\Delta[1]$ 逐度取积，因此它的第 $n$ 度元素是 $(x,\tau)$，其中 $x\in X_n$。给定 $f,g:X\to Y$，从 $f$ 到 $g$ 的一条**有向单纯同伦**是单纯映射
$$
H:X\times\Delta[1]\longrightarrow Y,\qquad
H_n(x,\underline 0)=f_n(x),\quad H_n(x,\underline 1)=g_n(x).
$$
这里 $\underline 0,\underline 1$ 是在当前 $[n]$ 上的常值时间表。每个 $\theta:[m]\to[n]$ 都应满足
$$
H_m(\theta^*x,\tau\circ\theta)=\theta^*H_n(x,\tau).
$$
两端条件只规定常值时间表的读数；混合时间表是另外的数据，不能从端点任意插值。如果固定一个子单纯集 $A\subseteq X$，并要求柱在 $A$ 上恒定，应明确要求 $H|_{A\times\Delta[1]}=f|_A\circ\operatorname{pr}_A$；仅有 $f|_A=g|_A$ 不会阻止 $A$ 上的点沿非平凡回路走一圈。

## 柱上的函子恰好记录自然方块

**定理 83.1**　给定普通范畴 $\mathcal C,\mathcal D$ 以及函子 $F,G:\mathcal C\to\mathcal D$，变换 $F\Rightarrow G$ 与从 $NF$ 到 $NG$ 的有向单纯同伦一一对应。

**证明。** 逐度看，$\mathcal C\times[1]$ 中的一串箭头就是 $\mathcal C$ 中的一串箭头加一个弱递增时间表；此对应与所有序映射限制相容，所以
$$
N(\mathcal C\times[1])\cong N\mathcal C\times\Delta[1].
$$
由神经的全忠实性，柱映射对应唯一的函子 $T:\mathcal C\times[1]\to\mathcal D$，端点要求恰使其在两个时刻限制为 $F,G$。对每个对象 $c$ 取 $\eta_c=T(1_c,0\to1)$。任固定 $a:c\to d$，积范畴的混合箭头 $(a,0\to1)$ 可先走横边再走竖边，也可顺序对调。因此
$$
T(a,0\to1)=G(a)\circ\eta_c=\eta_d\circ F(a).
$$
恰好得到每条原箭头的自然性。反过来，给自然变换 $\eta$，设置 $T(c,0)=F(c),\,T(c,1)=G(c)$，同一时间的箭头由原函子给出，混合箭头用上式。合成的时间只能是 $(0,0,0),(1,1,1),(0,0,1),(0,1,1)$。前两类由函子性满足；若固定可合成的 $a:c\to d,b:d\to e$，在 $(0,0,1)$ 中，混合部分的合成是 $\eta_e F(b)F(a)=\eta_e F(ba)$；在 $(0,1,1)$ 中是 $G(b)G(a)\eta_c=G(ba)\eta_c$。两种都等于定义的混合箭头，恒等箭头亦由端点函子保留。两个构造互逆，因为混合箭头的取值已被分解强制。$\square$

例如把一个偏序视作范畴，则 $F(c)\le G(c)$ 的逐点比较自动满足自然性：两个合成若存在，就是同一对端点间唯一的箭头。对于有平行箭头的范畴，存在每个 $\eta_c$ 还不够；方块两路必须给出**同一条**箭头。另一个例子是终对象 $t$：每个 $c$ 有唯一箭头 $c\to t$，这些箭头自然给出 $\operatorname{id}_{\mathcal C}\Rightarrow\operatorname{const}_t$，从而得到神经通向常值点的柱。若是始对象，则方向反过来。

## 一条柱不是任意折线的缩写

对 $X=\Delta[0]$，一条柱仅是一条有向边，包含恒等的退化边。在 $Y=\Delta[1]$，有从 $0$ 到 $1$ 的一条边，反向没有。若 $Y$ 由两条 $\Delta[1]$ 在一个端点拼接，非退化边只有 $a\to b$ 与 $b\to c$，那么前后两条柱都有，却没有从 $a$ 到 $c$ 的**单条**柱，因为此拼接不新增边。这里不声称该关系在任意目标上对称或传递，也不把柱存在当作神经中的自然同构。

若目标是普通神经，则自然变换可以合成。更具体地，两个连续变换给出 $\mathcal C\times[2]\to\mathcal D$：用两个分量的复合规定时间 $0\to2$，各横边和混合边按上面的规则处理。对第三条时间边的这一约定并不是在任意单纯集都自动拥有的操作。可进一步参考 Kerodon 的[同伦定义与 Kan 情形](https://kerodon.net/tag/00TR)及[自然变换章节](https://kerodon.net/tag/01DF)；本章只证明普通范畴和一般柱的直接边界。

## 习题

<div data-mb-exercise="ct-83-1">

**83.1** 把 $[2],[3]$ 都当作偏序范畴，取 $F(j)=j,\ G(j)=j+1$。写出自然变换，并求柱在源箭头 $0\to2$ 配时间 $(0,1)$、以及源路径 $0\to1\to2$ 配时间 $(0,0,1)$ 上的两个值。

</div>

<div data-mb-exercise="ct-83-2">

**83.2** 取两条边拼成的 $Y$，非退化边为 $a\to b,b\to c$。完整列出从单点到 $Y$ 的三个映射之间哪些有单条有向同伦，并解释它怎样分别反驳对称性与传递性。

</div>

<div data-mb-exercise="ct-83-3">

**83.3** 目标 $\mathcal D$ 是四顶点方框生成的自由范畴，边为 $a\to b,a\to c,b\to d,c\to d$，没有给两条合成路径加等式。令 $F,G:[1]\to\mathcal D$ 分别选横边 $a\to b,c\to d$。两条竖边能构成自然变换吗？对目标加上什么最小关系会改变答案？

</div>

<div data-mb-exercise="ct-83-4">

**83.4** 设 $A=N\mathcal C'$，其中 $\mathcal C'\subseteq\mathcal C$ 是一个未必满的子范畴。若 $F|_{\mathcal C'}=G|_{\mathcal C'}$，证明对应柱在 $A$ 上恒定，当且仅当每个 $c\in\mathcal C'$ 上的 $\eta_c$ 是恒等。为什么只核对这些分量已经够了？

</div>

<div data-mb-exercise="ct-83-5">

**83.5** 给定 $F\xRightarrow{\eta}G\xRightarrow{\nu}K$。写出 $\mathcal C\times[2]$ 中任意混合箭头 $(a,0\to2)$ 的取值并核对方向，说明 $\Delta[2]$ 的三条时间边如何对应三个自然变换。

</div>
