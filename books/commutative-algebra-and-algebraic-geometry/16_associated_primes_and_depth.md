# 第十六章　关联素理想、零因子与深度

第十二章让我们看清一个有限模在哪里非零。现在要问一个更细的问题：选一个方程切下去时，会不会杀掉早已存在的非零元素？支撑只记录模的所在地，并不能完整回答这个问题。关联素理想给出零因子的确切范围；避开它们，才可以一项一项建立正则序列。

以下 $R$ 是交换 Noether 环，$M$ 是非零有限 $R$-模。对 $v\in M$ 记 $\operatorname{ann}(v)=\{a\in R:av=0\}$。称素理想 $\mathfrak p$ 是 $M$ 的**关联素理想**，若 $\mathfrak p=\operatorname{ann}(v)$ 对某个非零 $v$ 成立；全体记为 $\operatorname{Ass}_R M$。这等价于可把 $R/\mathfrak p$ 作为一个循环子模嵌进 $M$。

## 16.1　非零元素的极大零化子给出素理想

**定理 16.1（关联素理想控制零因子）。** $\operatorname{Ass}_R M$ 非空且有限。一个 $a\in R$ 在 $M$ 上乘法不单射，当且仅当
$$
a\in\bigcup_{\mathfrak p\in\operatorname{Ass}_R M}\mathfrak p .
\tag{16.1}
$$

**证明。** 在非零元素的零化子中取一个极大的 $\operatorname{ann}(v)$，可由 Noether 性保证。若 $abv=0$ 但 $bv\ne0$，则 $\operatorname{ann}(bv)$ 包含 $\operatorname{ann}(v)$，且包含 $a$；极大性迫使两者相同，所以 $av=0$。这正是素理想的判据，因此关联素理想非空。

若 $0\to N\to M\to Q\to0$ 正合，则
$$
\operatorname{Ass}N\subseteq\operatorname{Ass}M
\subseteq\operatorname{Ass}N\cup\operatorname{Ass}Q.
$$
右边包含关系这样看：对嵌在 $M$ 中的 $Rv\cong R/\mathfrak p$，若与 $N$ 相交非零，则交中的任一非零元也有零化子 $\mathfrak p$，因为 $R/\mathfrak p$ 是整域。若交为零，$Rv$ 则嵌进 $Q$。依次在非零商中取一个零化子为素理想的循环子模，并将它拉回原模。所得严格上升子模链因 $M$ 为 Noether 模而终止，形成各层为 $R/\mathfrak p_j$ 的有限过滤。由于 $\operatorname{Ass}(R/\mathfrak p_j)=\{\mathfrak p_j\}$，由刚刚的包含关系，$\operatorname{Ass} M$ 有限。

某个 $a$ 若杀掉非零元素，则在非零子模 $0:_M a$ 中再取一个极大零化子，得一个关联素理想包含 $a$。反过来，属于某关联素理想就会杀掉它的非零见证元素。于是得 (16.1)。$\square$

素过滤只给关联素理想的上界，不给等号。例如若 $R$ 是整域、$f\ne0$ 且 $(f)$ 为非零素理想，过滤 $0\subset (f)\subset R$ 中出现商 $R/(f)$，但 $R$ 作为自身的模只有关联素理想 $(0)$。

**引理 16.2（支撑的极小点必关联）。** 若 $\mathfrak p$ 在 $\operatorname{Supp}M$ 中关于包含关系为极小，则 $\mathfrak p\in\operatorname{Ass}_R M$。

**证明。** 对 $\mathfrak p$ 局部化，$M_{\mathfrak p}$ 非零，其支撑只有极大理想 $\mathfrak pR_{\mathfrak p}$（局部化后的素理想对应于包含在 $\mathfrak p$ 中的素理想）。任何关联素理想都在支撑内，因为循环子模 $R/\mathfrak q$ 在 $\mathfrak q$ 处仍非零。由定理 16.1，能在 $M_{\mathfrak p}$ 中取一个非零 $v/s$，其零化子正为 $\mathfrak pR_{\mathfrak p}$。取 $\mathfrak p$ 的有限组生成元 $a_i$；每个 $a_i v$ 在局部化后为零，故有 $u_i\notin\mathfrak p$ 使 $u_i a_i v=0$。令 $v'=(\prod_i u_i)v$，则 $v'$ 局部化后仍非零，且被整个 $\mathfrak p$ 杀死。任何 $a\notin\mathfrak p$ 在局部化后是单位，不能杀掉 $v'$，故 $\operatorname{ann}(v')=\mathfrak p$。$\square$

## 16.2　在局部环中，什么时候还能添一项

以下设 $(R,\mathfrak m,k)$ 为 Noether 局部环，$k=R/\mathfrak m$，并假设 $\dim\operatorname{Supp}M$ 有限。称 $x_1,\ldots,x_s\in\mathfrak m$ 为 $M$-**正则序列**，若对每个 $i$，乘 $x_i$ 在 $M/(x_1,\ldots,x_{i-1})M$ 上单射；各步的商必须非零。这里后一条件也由 Nakayama 引理自动保证，因为每次只除去极大理想中的一个倍数。

**命题 16.3（停止条件与维数界）。** 没有可以作为第一项的 $M$-正则元素，当且仅当极大理想是关联素理想，亦即存在被极大理想杀死的非零元素：
$$
\mathfrak m\in\operatorname{Ass}M
\quad\Longleftrightarrow\quad \operatorname{Hom}_R(k,M)\ne0.
\tag{16.2}
$$
任一 $M$-正则序列的长度不超过 $\dim\operatorname{Supp}M$。

**证明。** 能否取第一项，按 (16.1) 等价于能否在 $\mathfrak m$ 中避开有限个关联素理想。这里用有限素理想避让：若理想 $J$ 不包含于任何 $\mathfrak p_i$，先剔除被其他 $\mathfrak p_j$ 包含的项。剩下互不可比。选 $a_i\in J\setminus\mathfrak p_i$，对每个 $j\ne i$ 选 $b_{ij}\in\mathfrak p_j\setminus\mathfrak p_i$，令 $c_i=a_i\prod_{j\ne i}b_{ij}$。每个 $c_i$ 在 $J$ 和其他所有素理想中，却不在 $\mathfrak p_i$；$\sum_i c_i$ 就避开全部。应用于局部环，唯一可能包含 $\mathfrak m$ 的关联素理想是 $\mathfrak m$ 自身。$\operatorname{Hom}_R(k,M)\ne0$ 当且仅当存在被 $\mathfrak m$ 杀死的非零元素，亦即 $\mathfrak m$ 关联。

对一个 $M$-正则元素 $x$，有
$$
\operatorname{Supp}(M/xM)=\operatorname{Supp}M\cap V(x).
$$
逐个素理想局部化：若 $x$ 成为单位，商为零；若 $x$ 在局部极大理想内且原模非零，Nakayama 引理使商仍非零。另一方面，由引理 16.2 和 (16.1)，$x$ 不在任何极小支撑素理想中。因此，商的任一素理想链都可在原支撑里向下多添一项：在链的起点下选原支撑的一份极小素理想，它不含 $x$，从而严格小于该起点。这里可选极小素理想，因为 $\operatorname{Supp}M=V(\operatorname{ann}M)$，且每个含给定理想的素理想下都有一个极小者。每取一项正则元素至少降一维，故长度有界。$\square$

## 16.3　为何不同选择会在同一长度停止

以下用自由分解计算 $\operatorname{Ext}_R^j(k,-)$，以及它关于第二个变量的长正合列。这是唯一用到的同调工具。记
$$
d(M)=\inf\{j\ge0:\operatorname{Ext}^j_R(k,M)\ne0\},
$$
暂允许右边为无穷。

**定理 16.4（深度的两个读法）。** 任一无法再延长的 $M$-正则序列都有同样的有限长度，恰为 $d(M)$。这个数称为 $M$ 的**深度**，且不超过 $\dim\operatorname{Supp}M$。

**证明。** 先说明 $a\in\mathfrak m$ 在所有 $\operatorname{Ext}^j_R(k,M)$ 上作用为零。用自由分解 $F_\bullet\to k$，逐项乘 $a$ 所给链映射提升零映射 $k\to k$，因此链同伦于零。具体地，因 $aF_0$ 位于增广映射的核，可用自由性提升成 $s_0:F_0\to F_1$。若低阶已经选择同伦，$a I_{F_i}-s_{i-1}d_i$ 的像在 $\ker d_i$，再用正合性和自由性从 $d_{i+1}$ 提升成 $s_i$。于是 $a=d_{i+1}s_i+s_{i-1}d_i$。在 $\operatorname{Hom}_R(F_\bullet,M)$ 中，前复合乘 $a$ 与后复合乘 $a$ 相同，故上同调上的作用为零。

若 $x$ 为 $M$-正则元素，由 $0\to M\xrightarrow{x}M\to M/xM\to0$ 得到各阶短正合列
$$
0\to \operatorname{Ext}^j_R(k,M)
\longrightarrow \operatorname{Ext}^j_R(k,M/xM)
\longrightarrow \operatorname{Ext}^{j+1}_R(k,M)\to0,
$$
因为中间由 $x$ 给的两个自映射都是零。并且 $\operatorname{Hom}_R(k,M)=0$，因为任何被 $\mathfrak m$ 杀死的元素也被 $x$ 杀死。于是若 $d(M/xM)$ 为有限数，就有 $d(M)=d(M/xM)+1$：在较低阶短正合列中左右都为零，到第一个非零阶时，左端仍为零，右端第一次非零。

从任意正则序列继续延长，命题 16.3 的长度界保证有限步停止。在最后一个商模上已经不能继续，故由 (16.2)，它的 $d$ 为零。从这个商模逐步倒推，每一步给前一模的 $d$ 加一，得到最初 $d(M)$ 恰等于所选序列长度。对所有停止的序列做同一计算，结论无关于选择。$\square$

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 取 $R=k[x,y]_{(x,y)}$，$M=R/(x^2,xy)$。找出 $\operatorname{Ass}M$ 的全部素理想，给出每一个的见证元素，并求深度。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在 $R=k[x,y]_{(x,y)}$ 上求 $R$、$R/(x)$ 及 $R\oplus R/(x)$ 的深度。证明非零有限模的有限直和之深度是各深度的最小值（假设支持维数有限）。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 对任一 $\mathfrak p\in\operatorname{Spec}R$，证明 $\operatorname{Ass}_{R_{\mathfrak p}}M_{\mathfrak p}$ 恰由 $\mathfrak qR_{\mathfrak p}$ 组成，其中 $\mathfrak q\in\operatorname{Ass}_R M$ 且 $\mathfrak q\subseteq\mathfrak p$。$M_{\mathfrak p}=0$ 时右侧也应为空。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 在 $A=k[[x,y]]/(xy)$ 中，证明 $x,y$ 都是零因子，但 $x+y$ 不是；求 $A$ 作为自身模的深度，并在 $A/(x+y)$ 里找一个被极大理想杀死的非零元素。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 在 $R=k[x,y,z]_{(x,y,z)}$ 上取 $M=R/(z^2)$。证明 $x,y$ 给最大长度的正则序列，求深度以及支撑维数。解释为什么 $z$ 在 $M$ 上为非零幂零元，却不迫使深度为零。

</div>
