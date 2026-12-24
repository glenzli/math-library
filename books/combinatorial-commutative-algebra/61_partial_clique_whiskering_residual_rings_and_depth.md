# 第六十一章　只给部分顶点加叶：从剩余诱导子图精确计算深度

对全部顶点做团分割加叶时，所有参数都能取成正则序列，并且最后留下一个有限维代数。如果工程上希望只新增少量顶点，则可以仅覆盖原图的一部分，剩余顶点之间的关系继续存在。这时除去新增点的参数后，环通常不再是 Artinian，深度也可能低于维数；但上一章的显式基仍能分块保留，只是每个独立集对应一份不同的剩余子图面环。由于深度可以从这个有限直和中读取，就能得到一个精确判据：不必在更大的加叶图上重复搜索所有链接，而只需检查少量由独立集删邻域得到的原图诱导子图。

## 61.1 部分团分割与剩余环

设原图 $H$ 的顶点集分为 $U\sqcup V$。只将 $U$ 分割成互不相交的非空团 $C_1,\ldots,C_r$，对每个团新增一个点 $y_j$，只连接该团内的原点；$V$ 中的点不作加叶。若 $U$ 为空，允许 $r=0$。用 $x_u$ 和 $z_v$ 分别表示两类原顶点变量，用 $R$ 表示新图的边理想商环。仍令
$$
 l_j=y_j+\sum_{u\in C_j}x_u,\qquad T=K[l_1,\ldots,l_r].
$$
与上一章同样的可逆换元后，关系分为四类：
$$
\begin{gathered}
 x_u^2=l_{c(u)}x_u,\qquad
 x_ux_{u'}=0\quad(\{u,u'\}\in E(H)),\\
 z_vz_{v'}=0\quad(\{v,v'\}\in E(H)),\qquad
 x_u z_v=0\quad(\{u,v\}\in E(H)).
\end{gathered}
$$
其中第二类的端点在 $U$ 中，第三类在 $V$ 中，第四类跨越两部分。

对 $H[U]$ 的独立集 $I$，记
$$
 D(I)=\{v\in V:\text{存在 }u\in I,\ \{u,v\}\in E(H)\},\quad
 H_I=H[V\setminus D(I)].
$$
设 $A_I$ 为 $H_I$ 的自然边理想商环。它也可视为在所有 $V$ 变量的多项式环 $K[z_v:v\in V]$ 上定义的商：
$$
 A_I=K[z_v:v\in V]/(I(H[V]),\, z_v:v\in D(I)).
$$
两种描述一致，因为被杀掉变量所涉及的边关系自动变成零，剩余的正是诱导子图的边。空剩余图对应 $K$。

## 61.2 显式直和与剩余参数的正则性

把含有 $x$ 变量的任意单项式反复降幂，其 $x$ 部分只可能留下独立集单项式 $x_I$ 及若干 $l$ 参数。在系数的 $z$ 部分，只需注意与 $I$ 中某个点相邻的 $z_v$ 都被 $x_I$ 杀掉。且任何原图 $V$ 部分的边关系也为零。这样环由各份 $T\otimes_K A_I$ 乘 $x_I$ 张成。

为排除隐藏关系，可以显式构造直和模
$$
 M=\bigoplus_{I\in\operatorname{Ind}(H[U])}
       (T\otimes_K A_I)e_I .
$$
对于 $a\in T\otimes A_I$、$b\in T\otimes A_J$，若 $I\cup J$ 不独立，规定 $ae_I\cdot be_J=0$。否则由于 $D(I\cup J)=D(I)\cup D(J)$，存在从 $T\otimes A_I$、$T\otimes A_J$ 到 $T\otimes A_{I\cup J}$ 的自然商映射。记其像为 $\bar a,\bar b$，定义
$$
 (ae_I)(be_J)=\bar a\bar b
     \bigl(\prod_{u\in I\cap J} l_{c(u)}\bigr)e_{I\cup J}.
$$
同一最终独立并集下，各系数的商映射复合到最终剩余环中的像与括号无关；参数积也只与每个顶点重复次数有关。若最终并集不独立，两种积都为零。故乘法结合并交换，单位为空集部分中的一。赋值 $x_u\mapsto e_{\{u\}}$、$z_v\mapsto z_v e_\varnothing$ 满足所有呈示关系。其反向把每项的 $e_I$ 送成 $x_I$，并取系数的原多项式代表；由于 $x_I$ 杀掉与 $I$ 相邻的 $z$ 变量及全部 $V$ 中边关系，代表选择不影响结果。两映射互逆，因而
$$
 \boxed{\displaystyle
 R\cong\bigoplus_{I\in\operatorname{Ind}(H[U])}
     (T\otimes_K A_I)(-|I|)}
$$
作为分次 $T\otimes_K K[z_v:v\in V]$ 模成立。

每个 $A_I$ 在 $K$ 上是一个向量空间，所以各项均是自由 $T$ 模；依次除去参数后同样保持自由。故 $l_1,\ldots,l_r$ 在 $R$ 上构成正则序列。全部置零后，所得标准分次环 $B=R/(l_1,\ldots,l_r)$ 作为 $K[z_v:v\in V]$ 模有直和分解
$$
 B\cong\bigoplus_{I\in\operatorname{Ind}(H[U])} A_I(-|I|).
$$
此时全部 $x_u$ 满足 $x_u^2=0$，因此它们是幂零元。

## 61.3 从剩余环的深度读出原环深度

在 $B$ 中，以所有 $z$ 变量生成的理想为 $\mathfrak q$。由于全部 $x$ 变量幂零，$\mathfrak q$ 的根就是 $B$ 的齐次极大理想 $\mathfrak m$。局部上同调只依赖支撑理想的根，因此 $H^i_{\mathfrak m}(B)=H^i_{\mathfrak q}(B)$。[第十章](10_cech_local_cohomology_and_reisner.md)的 Čech 复形从 $z$ 变量的局部化构成，故对上述有限直和逐项计算，得到
$$
 H^i_{\mathfrak m}(B)\cong
 \bigoplus_{I\in\operatorname{Ind}(H[U])}
 H^i_{\mathfrak q}(A_I)(-|I|).
$$
这里 $\mathfrak q$ 在各 $A_I$ 中的像由剩余 $z$ 变量生成；被杀掉的 $z$ 变量不改变此理想。由深度等于第一个非零局部上同调次数可知，$B$ 的深度是各剩余环深度的最小值。结合正则序列每个参数令深度增加一，得到
$$
 \boxed{\displaystyle
 \operatorname{depth}R=r+
 \min_{I\in\operatorname{Ind}(H[U])}\operatorname{depth} A_I.}
$$
原环维数亦有精确值。新图中每个 $C_j\cup\{y_j\}$ 为团，独立集至多选一个点；在其他 $V$ 部分至多选 $\alpha(H[V])$ 个点。反之，选择全部 $y_j$ 并在 $V$ 部分取最大独立集即可达到上界，所以
$$
 \dim R=r+\alpha(H[V]).
$$
每个 $H_I$ 是 $H[V]$ 的诱导子图，故 $\operatorname{depth} A_I\le\dim A_I=\alpha(H_I)\le\alpha(H[V])$。因此 $R$ 是 Cohen–Macaulay 当且仅当**每个剩余环** $A_I$ 都是 Cohen–Macaulay 并且都有维数 $\alpha(H[V])$。这不仅要求剩余环本身 Cohen–Macaulay，还要求删邻域时维数未减少。

若 $V$ 为空，全部剩余环均为 $K$，此式退化成上一章的深度 $r$ 与维数 $r$；若 $U$ 为空，唯一独立集为空集，深度公式退化为原图本身的面环深度。作为 Hilbert 级数的另一直接后果，直和分解给
$$
 H_R(t)=\frac1{(1-t)^r}
       \sum_{I\in\operatorname{Ind}(H[U])}t^{|I|}H_{A_I}(t).
$$
它保留了每种删邻域后的完整 Hilbert 信息。

## 习题

<div data-mb-exercise="ch61-ex01">

原图为三点路径 $1-2-3$。仅给端点一加叶，取 $U=\{1\},V=\{2,3\}$。列出全部剩余图，并计算新环深度与维数。

</div>

<div data-mb-exercise="ch61-ex02">

仍是三点路径，但只给中心二加叶。用剩余环的判据计算深度与维数，并解释为何这里所有剩余环各自 Cohen–Macaulay，却不保证新环 Cohen–Macaulay。

</div>

<div data-mb-exercise="ch61-ex03">

证明当 $I,J$ 是 $H[U]$ 的独立集且其并集独立时，存在从 $A_I$、$A_J$ 到 $A_{I\cup J}$ 的自然商映射，且商映射复合方式与组合顺序无关。

</div>

<div data-mb-exercise="ch61-ex04">

取原图为一条边 $12$ 与孤立点三的并，仅给 $\{1,2\}$ 作一个团加叶，顶点三不处理。计算直和分解中的全部剩余环、Hilbert 级数、深度及维数。

</div>

<div data-mb-exercise="ch61-ex05">

设 $H[U]$ 与 $H[V]$ 之间没有任何边。证明部分团加叶后的环是 Cohen–Macaulay，当且仅当原 $V$ 部分的面环是 Cohen–Macaulay。再写出其深度与 Hilbert 级数的公式。

</div>
