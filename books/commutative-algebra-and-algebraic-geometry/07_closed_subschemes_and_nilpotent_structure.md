# 第七章　闭子概形与幂零结构

在域 $k$ 中解一元方程，$t=0$ 和 $t^2=0$ 都只给出原点。若只是列出解，这两条方程可以互换。但把方程写进坐标环时，第一个要求坐标函数 $t$ 本身变成零，第二个只要求它的平方变成零。后一个要求会不会留下一种函数：它不是零，却在每个点的取值都为零？单凭一张标出原点的图，回答不了这个问题。我们得把两件事分开问：取商以后，原来有哪些点还在？在留下来的点附近，哪些函数才真正变成了零？前一个问题关乎闭集，后一个问题关乎这个闭集带着怎样的结构。

## 7.1 取商以后还剩哪些点

本章的环均为交换保幺环，允许零环；环同态保幺，素理想都是真理想。沿用“素谱与主开集”中的记号：对任意这样的环 $R$，其素谱的闭集是
$$
V_R(J)=\{\mathfrak q\in\operatorname{Spec}R:J\subseteq\mathfrak q\},
$$
其中 $J$ 是 $R$ 的理想；主开集 $D_R(g)=\{\mathfrak q:g\notin\mathfrak q\}$ 构成拓扑的一组基。

按“仿射概形的态射”中的构造，保幺环同态 $R\to T$ 诱导反方向的概形态射 $\operatorname{Spec}T\to\operatorname{Spec}R$，把素理想送到它的逆像。因此，虽然商映射是从 $A$ 到 $A/I$，点却是从商环的素谱回到原环的素谱。

**命题 7.1.1**　设 $A$ 是交换保幺环，$I$ 是其理想，$\pi:A\to B=A/I$ 是商映射。它诱导的态射 $i:\operatorname{Spec}B\to\operatorname{Spec}A$ 在拓扑上是到闭子集 $V_A(I)$ 的同胚，其中 $V_A(I)$ 带子空间拓扑。对每个 $f\in A$，记 $\bar f=\pi(f)$，则
$$
i^{-1}\bigl(D_A(f)\bigr)=D_B(\bar f).
$$

**证明。** 由仿射态射的点映射公式，$i(\mathfrak q)=\pi^{-1}(\mathfrak q)$。这个逆像含有 $I$，因为 $I$ 中的元素都映为零。反过来，若 $\mathfrak p$ 是包含 $I$ 的素理想，则 $\mathfrak p/I$ 是 $B$ 的素理想，因为 $B/(\mathfrak p/I)\cong A/\mathfrak p$ 是整环。$\mathfrak p/I$ 的逆像是 $\mathfrak p$；而对 $B$ 的素理想 $\mathfrak q$，有 $\pi^{-1}(\mathfrak q)/I=\mathfrak q$，因为 $\pi$ 满射。于是 $i$ 给出了到 $V_A(I)$ 的双射。

一个点 $\mathfrak q$ 落在 $i^{-1}(D_A(f))$ 中，当且仅当 $f\notin\pi^{-1}(\mathfrak q)$，也就是 $\bar f\notin\mathfrak q$。这证明了主开集的逆像公式，也证明了连续性。又因为 $B$ 的每个元素都有原像，$B$ 的每个主开集都能写成 $D_B(\bar f)$，其像是 $V_A(I)\cap D_A(f)$。这些像在子空间中是开集，所以逆映射也连续。

当 $I=0$ 时，商映射没有加上任何方程，诱导的是恒等态射。当 $I=A$ 时，方程中包含 $1=0$，商环是零环，素谱为空。

## 7.2 主开集上的函数怎样取商

找到留下来的点之后，还要计算这些点附近的函数。在主开集 $D_A(f)$ 上，我们已经允许用 $f$ 的幂作分母。此时再施加理想 $I$ 中的方程，与先施加方程、再允许用 $\bar f$ 的幂作分母，结果相同。

**引理 7.2.1**　设 $A$ 是交换保幺环，$I$ 是其理想，$S\subseteq A$ 含 $1$ 且对乘法封闭。记 $\bar S$ 为 $S$ 在 $A/I$ 中的像，$I\,S^{-1}A$ 为由所有 $a/1$（$a\in I$）生成的理想。则有自然同构
$$
(S^{-1}A)/(I\,S^{-1}A)\ \cong\ \bar S^{-1}(A/I),
\qquad
a/s+I\,S^{-1}A\ \longmapsto\ \bar a/\bar s.
$$
这里允许乘法集含零；此时相应的局部化是零环。

**证明。** “局部化”中的泛性质说，把 $S$ 中各元素送到单位的保幺同态，唯一地经 $S^{-1}A$ 分解。若 $0\in S$，这样的目标环只能是零环，因而这个版本也适用。将它用于 $A\to\bar S^{-1}(A/I)$，得到同态 $a/s\mapsto\bar a/\bar s$。右边每个分式的分子、分母都可以分别从 $A$、$S$ 中选取原像，所以该同态满射。

由局部化中分式等于零的判据，
$$
\bar a/\bar s=0
\quad\Longleftrightarrow\quad
\text{存在 }u\in S\text{ 使 }ua\in I.
$$
若 $0\in\bar S$，这个判据仍成立：右边可选一个像为零的 $u$。若 $ua\in I$，则 $a/s=(ua)/(us)$ 属于 $I\,S^{-1}A$。反过来，生成这个理想的每个 $a/1$ 都映为零。故该理想正是核，取商即得所述同构。

**命题 7.2.2**　设 $A$ 是交换保幺环，$I$ 是其理想，$B=A/I$，$i:Y=\operatorname{Spec}B\to X=\operatorname{Spec}A$ 由商映射诱导。对每个 $f\in A$，相应的截面同态是
$$
\mathcal O_X(D_A(f))\cong A_f
\twoheadrightarrow A_f/IA_f
\cong\mathcal O_Y\bigl(i^{-1}(D_A(f))\bigr).
$$
这些商同构与主开集之间的限制相容。对每个 $\mathfrak p\in V_A(I)$，在 $Y$ 的点 $\mathfrak p/I$ 处，诱导的茎同态是
$$
\mathcal O_{X,\mathfrak p}\cong A_{\mathfrak p}
\twoheadrightarrow A_{\mathfrak p}/IA_{\mathfrak p}
\cong\mathcal O_{Y,\mathfrak p/I}.
$$

**证明。** “结构层与仿射概形”中的截面公式适用于任意交换保幺环 $R$：$D_R(h)$ 上的截面环是 $R_h$，在素理想 $\mathfrak q$ 处的茎是 $R_{\mathfrak q}$。由命题 7.1.1，$D_A(f)$ 的逆像是 $D_B(\bar f)$。仿射态射在这些主开集上的截面同态由环同态局部化得到，这里就是 $a/f^n\mapsto\bar a/\bar f^n$。取 $S=\{1,f,f^2,\ldots\}$，引理 7.2.1 给出截面同态的商描述。

对包含 $D_A(fg)\subseteq D_A(f)$，结构层的限制是自然局部化映射 $A_f\to A_{fg}$。它把 $a/f^n$ 送到 $ag^n/(fg)^n$。在 $Y$ 上，用带横线的元素作同样计算，所以先取商再限制，与先限制再取商，都得到 $\overline{ag^n}/(\overline{fg})^n$。任意主开集包含 $D_A(g)\subseteq D_A(f)$ 也在这一计算之内，因为此时 $D_A(g)=D_A(fg)$。

对茎，分式 $a/s\in A_{\mathfrak p}$ 可由 $D_A(s)$ 上的截面代表，其中 $s\notin\mathfrak p$。拉回这个截面，就得到茎中的 $\bar a/\bar s$。由于 $A\setminus\mathfrak p$ 在 $B$ 中的像恰是 $B\setminus(\mathfrak p/I)$，以 $S=A\setminus\mathfrak p$ 应用引理 7.2.1，便得到所述茎同态。

**定义 7.2.3**　设 $j:Z\to X$ 是概形态射。若它在拓扑上把 $Z$ 同胚到 $X$ 的一个闭子集，且对每个 $z\in Z$，诱导的茎同态 $\mathcal O_{X,j(z)}\to\mathcal O_{Z,z}$ 都是满射，则称 $j$ 为**闭浸入**。带着这个态射的 $Z$ 称为 $X$ 的**闭子概形**。

由命题 7.1.1 和 7.2.2，每个商映射 $A\to A/I$ 都给出一个闭浸入。若 $\mathfrak p$ 不在其像中，可取 $u\in I\setminus\mathfrak p$。$D_A(u)$ 是 $\mathfrak p$ 的一个邻域，它的逆像为空；从环上看，$u/1$ 在 $A_{\mathfrak p}$ 中是单位，因此 $A_{\mathfrak p}/IA_{\mathfrak p}=0$。在像外，方程已把整个邻域上的结构消去了。

## 7.3 同一个点，两种结构

要找出一种在每个点都取零值的非零函数，可以从平方为零的元素入手。

**定义 7.3.1**　设 $R$ 是交换保幺环。若 $a\in R$ 满足 $a^n=0$，其中 $n$ 是某个正整数，则称 $a$ 为**幂零元**。若 $R$ 的唯一幂零元是零，则称 $R$ 为**约化环**。

**引理 7.3.2**　交换保幺环 $R$ 的每个素理想都包含 $R$ 的所有幂零元。

**证明。** 若 $a^n=0$ 且 $\mathfrak q$ 是素理想，则 $a$ 在整环 $R/\mathfrak q$ 中的像的 $n$ 次幂为零。整环里有限个非零元素的积仍非零，所以该像只能为零，即 $a\in\mathfrak q$。

**例题 7.3.3**　设 $k$ 是任意域。比较由 $(t)$ 和 $(t^2)$ 定义的两个闭子概形
$$
Y_1=\operatorname{Spec}\bigl(k[t]/(t)\bigr),\qquad
Y_2=\operatorname{Spec}\bigl(k[t]/(t^2)\bigr)
$$
在 $\operatorname{Spec}k[t]$ 中的像，以及各自的茎。

**解。** 第一个商环是 $k$，只有零理想这一个素理想。记第二个商环为 $R$，记 $t$ 的像为 $\epsilon$。每个元素在 $R$ 中都唯一写成 $a+b\epsilon$，其中 $a,b\in k$：模去 $t^2$ 可以去掉所有次数不低于二的项，而非零的至多一次多项式不是 $t^2$ 的倍数。特别地，$\epsilon\ne0$，但 $\epsilon^2=0$。由引理 7.3.2，每个素理想都包含 $(\epsilon)$；又因为 $R/(\epsilon)\cong k$，$(\epsilon)$ 本身是极大理想，也是素理想。因此 $Y_2$ 也只有一个点。两个点收缩到 $k[t]$ 中都是 $(t)$，所以它们在仿射直线中的像相同。

在单点空间里，点的唯一开邻域是整个空间，所以茎就是全局截面环。由结构层在 $D(1)$ 上的公式，两个茎分别为 $k$ 和 $R$。它们除以各自的极大理想后都得到剩余域 $k$；$\epsilon$ 在剩余域里为零，在 $Y_2$ 的茎里却非零。概形同构必须诱导茎环同构，而 $k$ 中没有非零幂零元。因此 $Y_1$ 与 $Y_2$ 即使不考虑它们在仿射直线中的位置，也不同构。

**反例 7.3.4**　闭集上的同胚不一定是闭浸入。用例题 7.3.3 中的记号，包含 $k\hookrightarrow R$ 诱导 $Y_2\to\operatorname{Spec}k$。这是两个单点空间之间的同胚，像是整个目标，因而是闭集。但茎同态 $k\hookrightarrow R$ 的像不含 $\epsilon$，由定义 7.2.3，这不是闭浸入。反方向由商映射 $R\to R/(\epsilon)\cong k$ 诱导，才是闭浸入。

## 7.4 闭集合能找回哪个理想

刚才两个不同的理想给出了同一个闭集。原因之一是：只要 $a$ 的某个正整数次幂属于 $I$，每个包含 $I$ 的素理想就已经不得不包含 $a$。反过来，如果所有这些素理想都包含 $a$，能否断定 $a$ 的某个幂属于 $I$？

**定义 7.4.1**　设 $I$ 是交换保幺环 $A$ 的理想。记
$$
\sqrt I=\{a\in A:\text{存在正整数 }n\text{ 使 }a^n\in I\},
$$
称为 $I$ 的根。若 $I=\sqrt I$，则称 $I$ 是**根理想**。

**引理 7.4.2**　交换保幺环 $R$ 的每个真理想都包含在某个极大理想中，且 $R$ 的每个极大理想都是素理想。

**证明。** 设 $J$ 是真理想。将包含 $J$ 的真理想按包含关系排序。任一非空链的并是理想：链中任意两个元素可放到链上的同一个理想中计算。这个并不含 $1$，所以仍是真理想，且是该链的上界；空链可取 $J$ 为上界。由集合论的佐恩引理，即每条链都有上界的非空偏序集存在极大元，得到一个包含 $J$ 的极大理想 $\mathfrak m$。若 $a\notin\mathfrak m$，极大性给出 $\mathfrak m+(a)=R$，故可写 $1=u+ra$，其中 $u\in\mathfrak m$、$r\in R$。于是 $a$ 在 $R/\mathfrak m$ 中的像可逆。这个商是域，所以 $\mathfrak m$ 是素理想。

**命题 7.4.3**　设 $A$ 是交换保幺环，$I$ 是其理想，则 $\sqrt I$ 是根理想，且
$$
\sqrt I=\bigcap_{\mathfrak p\in V_A(I)}\mathfrak p,
$$
其中空族的交约定为 $A$。特别地，$V_A(I)=V_A(\sqrt I)$；对 $A$ 的任意两个理想 $I,J$，
$$
V_A(I)=V_A(J)\quad\Longleftrightarrow\quad \sqrt I=\sqrt J.
$$

**证明。** 若 $a\in\sqrt I$，那么 $a$ 在 $A/I$ 中的像是幂零元。由引理 7.3.2 和命题 7.1.1 的素理想对应，$a$ 属于每个包含 $I$ 的素理想。

若 $a\notin\sqrt I$，令 $B=A/I$。在 $B$ 中，$\bar a$ 的任何正整数次幂都不为零。由局部化的等零判据，$B_{\bar a}$ 中的 $1/1$ 不为零，否则 $\bar a$ 的某个幂会在 $B$ 中等于零。由引理 7.4.2，非零环 $B_{\bar a}$ 有极大理想 $\mathfrak m$。沿 $A\to B_{\bar a}$ 取 $\mathfrak m$ 的逆像，得到一个含 $I$ 的素理想：它是保幺同态 $A\to B_{\bar a}/\mathfrak m$ 的核，而目标是域。它不含 $a$，因为 $a$ 在 $B_{\bar a}$ 中的像是单位。这样便找到了交式右边一个不含 $a$ 的素理想。

交式说明 $\sqrt I$ 是理想。若 $b^m\in\sqrt I$，则存在正整数 $n$ 使 $b^{mn}\in I$，故 $b\in\sqrt I$，所以 $\sqrt I$ 是根理想。包含 $I$ 的素理想都包含 $\sqrt I$，反过来则由 $I\subseteq\sqrt I$ 得到。这给出 $V_A(I)=V_A(\sqrt I)$。于是根相同的理想给出相同的闭集，而闭集相同时，取其中所有素理想的交又得到相同的根。

因此，一个闭集确定唯一的根理想，却未必确定最初施加的方程理想。在商环 $A/I$ 中，幂零元恰是 $\sqrt I/I$ 中的元素；从 $A/I$ 再取商到 $A/\sqrt I$，去掉了全部幂零元，却没有改变闭集。在原点的例子里，$(t^2)$ 不是根理想，它的根是 $(t)$。从前一个理想换到后一个理想，图上的点没有移动，变的是这个点的茎。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　取 $A=\mathbb Z$、$I=(12)$，令 $Y=\operatorname{Spec}(A/I)$。求 $V_A(I)$、$\sqrt I$ 和 $Y$ 在各点的茎。找出 $Y$ 的一个非零幂零全局截面，使它在恰好一个点的茎中为零。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　设 $k$ 是域，$A=k[x,y]$，$I=(xy)$，令 $i:Y=\operatorname{Spec}(A/I)\to\operatorname{Spec}A$ 为商映射诱导的态射。把 $V_A(I)$ 写成两个闭集之并，计算 $i^{-1}(D_A(x))$、$i^{-1}(D_A(y))$ 及它们的交上的截面环。写出 $Y$ 在 $(x,y)/I$ 处的茎，并证明 $x,y$ 在此茎中的像非零，但乘积为零。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　设 $A,R$ 是交换保幺环，$I\subseteq A$ 是理想，$\phi:A\to R$ 是保幺同态。记 $h:\operatorname{Spec}R\to\operatorname{Spec}A$ 为它诱导的态射，$i:\operatorname{Spec}(A/I)\to\operatorname{Spec}A$ 为商映射诱导的态射。分别给出下列两件事的充要条件：

1. 存在概形态射 $g:\operatorname{Spec}R\to\operatorname{Spec}(A/I)$，使 $h=i\circ g$。
2. $h$ 的点映射的像包含在 $V_A(I)$ 中。

证明第一种情况下 $g$ 唯一。举例说明第二个条件未必推出第一个，并说明 $R$ 约化时两者的关系。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　设 $A$ 是交换保幺环，$I$ 是其理想，$a\in A$。证明：$a\in I$ 当且仅当，对每个 $\mathfrak p\in V_A(I)$，$a/1$ 在 $A_{\mathfrak p}/IA_{\mathfrak p}$ 中的像为零。如果改成要求 $a/1$ 在每个剩余域 $A_{\mathfrak p}/\mathfrak p A_{\mathfrak p}$ 中的像为零，得到的是关于 $a$ 的什么条件？

</div>
