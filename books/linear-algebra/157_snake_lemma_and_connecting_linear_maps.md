# 第一百五十七章　蛇引理与连接线性映射

短正合列中的三个向量空间通过单射与满射联系起来，但如果同时考虑两条短正合列之间彼此相容的三个线性映射，就会出现新的信息：原来的核与余核并不总是分别组成短正合列。缺少的部分由一个连接映射补上，它把右侧映射的核送到左侧映射的余核。本章详细构造这个连接映射，逐点证明其定义与提升选择无关以及六项正合性。这个有限维的图追踪例子将为下一章复形的长正合列提供基本方法。

## 157.1 两条短正合列之间的相容映射

设所有向量空间都是有限维实或复向量空间，给定两条短正合列
$$
0\longrightarrow A\xrightarrow{i}B\xrightarrow{p}C\longrightarrow0,
\qquad
0\longrightarrow A'\xrightarrow{i'}B'\xrightarrow{p'}C'\longrightarrow0.
$$
这里 $i,i'$ 单射，$p,p'$ 满射，且 $\operatorname{im}i=\ker p$、$\operatorname{im}i'=\ker p'$。另有三条线性映射
$$
f:A\to A',\qquad g:B\to B',\qquad h:C\to C'
$$
使两个方块可交换，即
$$
gi=i'f,\qquad p'g=hp.
\tag{157.1}
$$
例如 $a\in\ker f$ 时 $gi(a)=i'f(a)=0$，故 $i$ 限制为 $\ker f\to\ker g$。同理 $p$ 限制为 $\ker g\to\ker h$。记 $\operatorname{coker}f=A'/\operatorname{im}f$，并类似定义其他余核。映射 $i',p'$ 也诱导余核之间的线性映射
$$
\overline i':[a']\mapsto[i'(a')],\qquad
\overline p':[b']\mapsto[p'(b')].
$$
这些定义良好，因为若改变 $a'$ 或 $b'$ 的代表元，相差的像仍通过 (157.1) 落在相应目标余核所商去的像空间中。

## 157.2 构造连接映射

要从 $\ker h$ 到 $\operatorname{coker}f$ 构造映射，固定 $c\in\ker h$。由于 $p$ 满射，存在 $b\in B$ 使 $p(b)=c$。由交换关系，
$$
p'g(b)=hp(b)=h(c)=0,
$$
所以 $g(b)\in\ker p'=\operatorname{im}i'$。又 $i'$ 为单射，存在唯一 $a'\in A'$ 满足 $i'(a')=g(b)$。令
$$
\delta(c)=a'+\operatorname{im}f\in\operatorname{coker}f.
\tag{157.2}
$$

**命题157.1。** 连接映射 $\delta:\ker h\to\operatorname{coker}f$ 定义良好且线性。

**证明。** 假设另选提升 $\widetilde b$，仍有 $p(\widetilde b)=c$，则 $\widetilde b-b\in\ker p=\operatorname{im}i$，从而存在 $a\in A$ 使 $\widetilde b=b+i(a)$。由 (157.1)，
$$
g(\widetilde b)=g(b)+gi(a)=i'(a')+i'f(a)=i'(a'+f(a)).
$$
由于 $i'$ 单射，新选的 $A'$ 中代表元是 $a'+f(a)$，在商空间 $\operatorname{coker}f$ 中与原代表元相同。故与提升选择无关。

对 $c_1,c_2\in\ker h$，可分别选提升 $b_1,b_2$，对标量 $s,t$，$sb_1+tb_2$ 是 $sc_1+tc_2$ 的提升。对应的 $A'$ 中代表元是原代表元的同样线性组合。因此 $\delta(sc_1+tc_2)=s\delta(c_1)+t\delta(c_2)$，从而线性成立。$\square$

这个构造中需要从右侧的 $C$ 中向左提升到 $B$，再竖直作用 $g$，然后回到左侧的 $A'$；它正是“蛇”字所指的图追踪路径。只有在最后进入余核后，提升选择的自由才被消除。

## 157.3 六项正合列

**定理157.2（蛇引理）。** 在上述条件下，序列
$$
0\longrightarrow\ker f\xrightarrow{i}\ker g
\xrightarrow{p}\ker h\xrightarrow{\delta}
\operatorname{coker}f\xrightarrow{\overline i'}
\operatorname{coker}g\xrightarrow{\overline p'}
\operatorname{coker}h\longrightarrow0
\tag{157.3}
$$
正合。

**证明。** 依次在每个空间证明前一个映射的像等于后一个映射的核。

在 $\ker f$ 和 $\ker g$ 处，$i$ 仍单射，且若 $b\in\ker g$ 满足 $p(b)=0$，则 $b=i(a)$。由 $0=g(b)=i'f(a)$ 与 $i'$ 单射得 $f(a)=0$。因此 $b$ 来自 $\ker f$，反向包含由 $pi=0$ 及交换关系直接得到。

在 $\ker h$ 处，若 $c=p(b)$ 且 $g(b)=0$，连接映射所得代表元为零，故 $\delta(c)=0$。反过来若 $\delta(c)=0$，选择提升 $b$ 及代表元 $a'$ 如 (157.2)。因 $a'\in\operatorname{im}f$，存在 $a$ 满足 $f(a)=a'$。于是 $g(b-i(a))=i'(a')-i'f(a)=0$，且 $p(b-i(a))=c$。所以 $c$ 属于 $\ker g$ 在 $p$ 下的像。

在 $\operatorname{coker}f$ 处，若 $[a']=\delta(c)$，则存在 $b$ 使 $i'(a')=g(b)$，因此 $\overline i'([a'])=0$。反过来若 $\overline i'([a'])=0$，则存在 $b\in B$ 使 $i'(a')=g(b)$。令 $c=p(b)$，有 $h(c)=p'g(b)=p'i'(a')=0$，所以 $c\in\ker h$。由连接映射定义 $\delta(c)=[a']$，得到所需反向包含。

在 $\operatorname{coker}g$ 处，若 $[b']=\overline i'([a'])$，则 $\overline p'([b'])=0$，因为 $p'i'=0$。反过来若 $\overline p'([b'])=0$，则 $p'(b')=h(c)$ 对某个 $c\in C$ 成立。选 $b\in B$ 使 $p(b)=c$，由交换关系有 $p'(b'-g(b))=0$，故存在 $a'\in A'$ 使 $b'-g(b)=i'(a')$。取余核类即得 $[b']=\overline i'([a'])$。

最后 $\overline p'$ 满射，因为每个 $c'\in C'$ 都有某个 $b'\in B'$ 满足 $p'(b')=c'$，所以其余核类也能提升。所有位置的正合性均已证明。$\square$

尤其若连接映射为零，两个三项的核与余核序列分别成为短正合列；若连接映射不为零，则它明确记录这两条截短序列不正合的剩余方向。

## 157.4 一个非零连接映射的例子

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

这个例子中，$\ker g$ 包含第一坐标，映到 $\ker h$ 的像为零，不能覆盖右侧核；与此同时 $\operatorname{coker}f=\mathbb R$ 映到 $\operatorname{coker}g$ 时也为零。正是非零的连接映射连接了这两个剩余空间。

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
