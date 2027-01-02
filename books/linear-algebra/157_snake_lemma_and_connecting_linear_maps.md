# 第一百五十七章　蛇引理与核、余核的连接映射

由两条短正合列构成的交换图中，三个竖直映射的核与余核一般不分别构成短正合列。由右侧核到左侧余核的连接映射可将两列连接为一条正合列。本章详细构造这个连接映射，证明其定义良好及六项序列的正合性。这一交换图的图追踪方法也是构造上同调长正合列的基础。

## 157.1 短正合列的交换图

设所有向量空间均为同一数域 $\mathbb R$ 或 $\mathbb C$ 上的有限维向量空间，给定两条短正合列
$$
0\longrightarrow A\xrightarrow{i}B\xrightarrow{p}C\longrightarrow0,
\qquad
0\longrightarrow A'\xrightarrow{i'}B'\xrightarrow{p'}C'\longrightarrow0.
$$
这里 $i,i'$ 单射，$p,p'$ 满射，且 $\operatorname{im}i=\ker p$、$\operatorname{im}i'=\ker p'$。另给三个线性映射
$$
f:A\to A',\qquad g:B\to B',\qquad h:C\to C'
$$
使相应两个方块交换，即
$$
gi=i'f,\qquad p'g=hp.
\tag{157.1}
$$
例如 $a\in\ker f$ 时 $gi(a)=i'f(a)=0$，故 $i$ 限制得到映射 $\ker f\to\ker g$。同理 $p$ 限制得到映射 $\ker g\to\ker h$。记 $\operatorname{coker}f=A'/\operatorname{im}f$，其余两个余核类似定义。映射 $i',p'$ 也诱导余核之间的线性映射
$$
\overline i':[a']\mapsto[i'(a')],\qquad
\overline p':[b']\mapsto[p'(b')].
$$
这些定义良好，因为若改换 $a'$ 或 $b'$ 的代表元，由 (157.1) 可知相应像之差属于目标余核所商去的子空间。

## 157.2 连接映射的构造与良定义性

为从 $\ker h$ 到 $\operatorname{coker}f$ 构造连接映射，固定 $c\in\ker h$。由于 $p$ 满射，存在 $b\in B$ 使 $p(b)=c$。由交换图，
$$
p'g(b)=hp(b)=h(c)=0,
$$
所以 $g(b)\in\ker p'=\operatorname{im}i'$。又 $i'$ 为单射，存在唯一 $a'\in A'$ 满足 $i'(a')=g(b)$。令
$$
\delta(c)=a'+\operatorname{im}f\in\operatorname{coker}f.
\tag{157.2}
$$

**命题 157.1（连接映射的良定义性与线性）。** 连接映射 $\delta:\ker h\to\operatorname{coker}f$ 定义良好且线性。

**证明。** 若改选提升 $\widetilde b$，仍有 $p(\widetilde b)=c$，则 $\widetilde b-b\in\ker p=\operatorname{im}i$，从而存在 $a\in A$ 使 $\widetilde b=b+i(a)$。由 (157.1)，
$$
g(\widetilde b)=g(b)+gi(a)=i'(a')+i'f(a)=i'(a'+f(a)).
$$
由于 $i'$ 单射，新的 $A'$ 中代表元是 $a'+f(a)$，在商空间 $\operatorname{coker}f$ 中与原代表元相同。故不依赖提升的选择。

对 $c_1,c_2\in\ker h$，可分别选提升 $b_1,b_2$，任取标量 $s,t$，$sb_1+tb_2$ 是 $sc_1+tc_2$ 的提升。对应的 $A'$ 中代表元是原代表元的相应线性组合。因此 $\delta(sc_1+tc_2)=s\delta(c_1)+t\delta(c_2)$，故连接映射为线性映射。$\square$

该构造从右侧的 $C$ 中的元素出发，提升至 $B$，再沿竖直映射作用 $g$，最后沿下行单射回取左侧 $A'$；这一折线路径即蛇引理的图追踪。对余核取商后，连接映射不再依赖提升。

![蛇引理的两条短正合列构成交换图。连接映射从右侧 h 的核取元素 c，沿满射 p 反向选提升 b，作用 g 得 g(b)，沿下行单射 i′ 在其像内取唯一原像 a′，最终在左侧余核取类 δ(c)。虚线表示取原像，非全局逆映射。](assets/snake-lemma-connecting-map.svg)

图 157.1　蛇引理的连接映射。上部实线箭头为原交换图，下部箭头显示一次图追踪；两个虚线步骤分别使用满射性和左侧单射的像等于核的性质。改换提升仅使最后代表元相差前一映射的像。

## 157.3 六项正合列

**定理 157.2（蛇引理）。** 在上述条件下，序列
$$
0\longrightarrow\ker f\xrightarrow{i}\ker g
\xrightarrow{p}\ker h\xrightarrow{\delta}
\operatorname{coker}f\xrightarrow{\overline i'}
\operatorname{coker}g\xrightarrow{\overline p'}
\operatorname{coker}h\longrightarrow0
\tag{157.3}
$$
正合。

**证明。** 逐项证明前一个映射的像等于后一个映射的核。

在 $\ker f$ 和 $\ker g$ 处，$i$ 仍单射，且若 $b\in\ker g$ 满足 $p(b)=0$，则 $b=i(a)$。由 $0=g(b)=i'f(a)$ 与 $i'$ 单射得 $f(a)=0$。故 $b$ 来自 $\ker f$，反向包含由 $pi=0$ 及交换关系直接得到。

在 $\ker h$ 处，若 $c=p(b)$ 且 $g(b)=0$，连接映射构造中的代表元为零，故 $\delta(c)=0$。反过来若 $\delta(c)=0$，选择提升 $b$ 及代表元 $a'$ 如 (157.2)。由 $a'\in\operatorname{im}f$，存在 $a$ 满足 $f(a)=a'$。于是 $g(b-i(a))=i'(a')-i'f(a)=0$，且 $p(b-i(a))=c$。故 $c$ 属于 $\ker g$ 在 $p$ 下的像。

在 $\operatorname{coker}f$ 处，若 $[a']=\delta(c)$，先选取 $c$ 的提升 $b_0$ 及其对应的代表元 $a_0'$，满足 $i'(a_0')=g(b_0)$。对给定代表元 $a'$，由 $[a']=[a_0']$ 得 $a'-a_0'=f(a)$ 对某个 $a\in A$ 成立。于是 $b=b_0+i(a)$ 仍提升 $c$，且 $g(b)=i'(a')$。故 $\overline i'([a'])=0$。反过来若 $\overline i'([a'])=0$，则存在 $b\in B$ 使 $i'(a')=g(b)$。令 $c=p(b)$，有 $h(c)=p'g(b)=p'i'(a')=0$，所以 $c\in\ker h$。由连接映射定义 $\delta(c)=[a']$，得到所需反向包含。

在 $\operatorname{coker}g$ 处，若 $[b']=\overline i'([a'])$，则 $\overline p'([b'])=0$，因为 $p'i'=0$。反过来若 $\overline p'([b'])=0$，则 $p'(b')=h(c)$ 对某个 $c\in C$ 成立。选 $b\in B$ 使 $p(b)=c$，由交换图有 $p'(b'-g(b))=0$，故存在 $a'\in A'$ 使 $b'-g(b)=i'(a')$。在余核中取类即得 $[b']=\overline i'([a'])$。

最后 $\overline p'$ 满射，因为每个 $c'\in C'$ 都有某个 $b'\in B'$ 满足 $p'(b')=c'$，故诱导余核映射满射。从而序列正合。$\square$

特别地，若连接映射为零，核序列和余核序列分别成为短正合列。一般地，由 (157.3) 得 $\ker\delta=p(\ker g)$ 及 $\operatorname{im}\delta=\ker\overline i'$，故诱导同构 $(\ker h)/p(\ker g)\cong\ker\overline i'$。核序列右端满射性的缺失与余核序列左端单射性的缺失由同一连接像准确描述。

## 157.4 连接映射为同构的实例

设两条短正合列均为
$$
0\to\mathbb R\xrightarrow{i}\mathbb R^2\xrightarrow{p}\mathbb R\to0,
\quad i(a)=(a,0),\quad p(a,c)=c.
$$
令两端竖直映射 $f,h$ 都为零，令中间映射
$$
g(a,c)=(c,0).
$$
由于 $gi=0=i'f$，$p'g=0=hp$，交换关系成立。固定 $c\in\ker h=\mathbb R$，选择提升 $(0,c)$，则 $g(0,c)=(c,0)=i'(c)$，所以 $\delta(c)=[c]=c$（这里 $\operatorname{im}f=0$）。连接映射恰为恒等同构。

这个例子中，$\ker g$ 为第一坐标轴，在 $\ker h$ 中的像为零，故该限制映射不满射；而 $\operatorname{coker}f=\mathbb R$ 映到 $\operatorname{coker}g$ 时为零。该连接映射给出上述右端核与左端余核的同构。

## 习题

<div data-mb-exercise="ch157-ex01">

**157.1** 对第157.4节的例子，逐一求六项空间的维数，写出连接映射与诱导余核映射，验证整个序列正合。

</div>

<div data-mb-exercise="ch157-ex02">

**157.2** 设两条短正合列都是 $\mathbb R\to\mathbb R^2\to\mathbb R$ 的标准坐标嵌入与投影，竖直映射 $f(a)=2a$、$h(c)=3c$、$g(a,c)=(2a+c,3c)$。求各核和余核，判断连接映射。

</div>

<div data-mb-exercise="ch157-ex03">

**157.3** 对标准分裂短正合列 $0\to A\to A\oplus C\to C\to0$ 及对应带撇空间，设竖直映射 $g(a,c)=(f(a)+sc,h(c))$，其中 $s:C\to A'$ 线性。证明连接映射为 $c\mapsto[sc]$。

</div>

<div data-mb-exercise="ch157-ex04">

**157.4** 若蛇引理中 $h$ 为单射，证明 $\ker g$ 恰是 $\ker f$ 的像，且 $\operatorname{coker}f\to\operatorname{coker}g$ 为单射。

</div>

<div data-mb-exercise="ch157-ex05">

**157.5** 在蛇引理的条件下，只知 $\dim\ker h=4$、$\dim\operatorname{coker}f=3$ 且连接映射秩为二。求 $p(\ker g)$ 的维数，以及 $\overline i'(\operatorname{coker}f)$ 的维数。

</div>
