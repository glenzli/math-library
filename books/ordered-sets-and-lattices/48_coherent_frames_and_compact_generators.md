# 第四十八章　知道全部紧元，能不能恢复整个框架

一个大框架可能有不可数多个元素，但元素未必都要存下来。若每个元素都能由下方的紧元逼近，而且紧元的有限交仍紧，那么只保留这些紧元组成的小运算表，就足以恢复所有任意并。对映射也有相同的判断：只有保证紧元还送到紧元，小运算表才记得整个映射。一个要紧的例子是向上累积的有向族：若一个紧元落在其并以下，可以从某个有限阶段就读出来，不必等到极限。

## 48.1 先从有界分配格补出任意并

沿用[第十二章](12_frames_and_heyting_implication.md)的框架约定：完备格中有限交对任意并分配。紧元 $k$ 满足：对每份**非空有向**族 $S$，若 $k\le\bigvee S$，则 $k\le s$ 对某个 $s\in S$ 成立。有限并与空并保紧；例如两个紧元各自被某一项支配，再取有向族中同时支配两项的成员。称框架 $L$ **相干**，若每个元素是下方紧元的并，且紧元对有限交封闭（含空交 $1$）。因此紧元组成有界分配格 $K(L)$。

对有界分配格 $D$，设 $\operatorname{Idl}(D)$ 为所有含 $0$、向下闭、对有限并封闭的理想按包含排序的格。理想交仍为理想，任意理想族的并是含其集合并的最小理想；具体来说，
$$
 \bigvee_{\nu\in A} I_\nu
 =
 \{d\in D:\ d\le a_1\vee\cdots\vee a_\ell,\quad
                  a_i\in\bigcup_{\nu\in A}I_\nu,\ \ell\ge0\}.
 \tag{48.1}
$$
右边允许空并 $0$，所以理想族为空时也给出底理想。对**非空有向**理想族则无需增加新元素，其并直接等于集合并。

**命题 48.1。** $\operatorname{Idl}(D)$ 是相干框架，紧元恰为主理想 $\downarrow d$（$d\in D$）。

**证明。** 任给理想 $I$，若 $x\in I$ 且 $x\le\bigvee_{i=1}^{\ell}a_i$，则由分配律
$$
 x=x\wedge\bigvee_{i=1}^{\ell}a_i
   =\bigvee_{i=1}^{\ell}(x\wedge a_i).
$$
如果每个 $a_i$ 来自某个 $I_{\nu_i}$，则相应 $x\wedge a_i$ 同时落在 $I$ 和 $I_{\nu_i}$。按 (48.1)，这给 $I\cap(\bigvee_\nu I_\nu)\subseteq\bigvee_\nu(I\cap I_\nu)$；反向由每个 $I\cap I_\nu$ 的包含关系得到。所以它是框架。

主理想 $\downarrow d$ 若被非空有向理想族的并覆盖，则元素 $d$ 已属于其中某个理想，该理想包含整个 $\downarrow d$。反之，每个 $I$ 是 $\{\downarrow d:d\in I\}$ 的有向并；若 $I$ 自己紧，则它包含于某个 $\downarrow d$，故已经相等。主理想的有限交为 $\downarrow(d\wedge e)$，空交为 $\downarrow 1$；这说明相干性。$\square$

## 48.2 在原框架里再认出它的理想

**定理 48.2。** 当 $L$ 相干时，映射
$$
 x\longmapsto\{k\in K(L):k\le x\},
 \qquad
 I\longmapsto \bigvee_{k\in I}k
 \tag{48.2}
$$
互为逆，给出 $L\cong\operatorname{Idl}(K(L))$ 的框架同构。

**证明。** 下方的紧元含 $0$、在 $K(L)$ 中向下闭并对有限并闭合，确给理想。对固定 $x$，相干性使其下方所有紧元的并重新成为 $x$。对固定理想 $I$，当然 $I\subseteq\{k\in K(L):k\le\bigvee I\}$；若一个紧元 $k$ 在右侧，由 $I$ 非空且有向，紧性给 $k\le i$ 对某个 $i\in I$ 成立，下闭使 $k\in I$。故两个映射互逆，而且均保序；序同构自动保任意并和交。$\square$

## 48.3 哪些映射也只看紧元

框架映射保持任意并和有限交，均包含空运算。给有界分配格同态 $p:D\to E$，定义
$$
 \widehat p(I)=\downarrow p[I]
   :=\{e\in E:\exists a\in I,\ e\le p(a)\}.
 \tag{48.3}
$$
在 (48.3) 中固定源理想 $I$，对目标元素 $e$ 逐一检验，见证 $a$ 必须来自指定的 $I$，不能从全 $D$ 随便取。

**定理 48.3。** 式 (48.3) 给框架映射 $\operatorname{Idl}(D)\to\operatorname{Idl}(E)$，把 $\downarrow d$ 送到 $\downarrow p(d)$。反过来，两个相干框架之间保持紧元的框架映射，恰由紧元格间一个有界分配格同态唯一给出。

**证明。** (48.3) 含 $0_E$、向下闭；若 $e,e'$ 由 $a,a'\in I$ 见证，则 $e\vee e'\le p(a\vee a')$，仍有见证。若 $e$ 分别由 $a\in I$ 和 $b\in J$ 见证，则 $e\le p(a)\wedge p(b)=p(a\wedge b)$，且 $a\wedge b\in I\cap J$；这给交的保持。全域理想的像含 $p(1_D)=1_E$，故保空交。对任意族，若 $e\le p(d)$ 且 $d\in\bigvee_\nu I_\nu$，按 (48.1) 取有限见证 $d\le\bigvee_i a_i$，则 $e\le\bigvee_i p(a_i)$，故 $e$ 在 $\bigvee_\nu\widehat p(I_\nu)$ 中；反向由单调性。主理想的像由单调性和见证 $a=d$ 立即读出。反过来，保持紧元的框架映射可限制到紧元格；对任意元素再取其下方全部紧元的并便唯一延伸。由定理 48.2 及 (48.3) 这个限制所得格同态也确实能延伸。$\square$

并非每个框架映射都保持紧元：从三元素链到另一框架，若把中项送到某个非紧元、把端点保住，仍可能是框架映射。紧元法恢复对象不必附加条件，恢复映射却必须区分这两种接口。

## 习题

<div data-mb-exercise="ch48-ex01">

**48.1** 证明有限有界分配格的每个理想都是主理想，并给出从底格到理想框架的正反映射。有限性具体在哪里用到？

</div>

<div data-mb-exercise="ch48-ex02">

**48.2** 取 $D=\mathcal P(\{1,2\})$，求 $\downarrow\{1\}$ 与 $\downarrow\{2\}$ 在理想框架中的交及并。为什么并不能直接取这两个理想的集合并？

</div>

<div data-mb-exercise="ch48-ex03">

**48.3** 在框架 $\mathcal P(\mathbb N)$ 中证明紧元恰为有限集。该框架由紧元生成且二元交保紧，为什么仍不符合本章相干的定义？

</div>

<div data-mb-exercise="ch48-ex04">

**48.4** 固定集合 $B\subseteq A$，取 $p:\mathcal P(A)\to\mathcal P(B)$ 为 $p(a)=a\cap B$。对任意理想 $I$ 计算 $\widehat p(I)$，证明它恰为由 $I$ 中那些本来就在 $B$ 内的元素组成的理想（把 $B$ 的子集当作 $A$ 的子集）。

</div>

<div data-mb-exercise="ch48-ex05">

**48.5** 取链格 $D=\mathbb N_0\cup\{\infty\}$，令 $J=\mathbb N_0$ 是 $D$ 的一个理想。证明把三元素链的中项送到 $J$、两端各送到 $\operatorname{Idl}(D)$ 对应端点，确实给框架映射，但它不保持紧元。

</div>

[查看本章题解](SOLUTIONS.md#第四十八章)
