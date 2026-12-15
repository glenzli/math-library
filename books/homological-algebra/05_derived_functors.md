# 第五章　导出函子

对短正合列 $0\to\mathbb Z\xrightarrow{\times m}\mathbb Z\to\mathbb Z/m\to0$ 应用 $\operatorname{Hom}_{\mathbb Z}(\mathbb Z/m,-)$。对前两个整数模取值都为零，对末项取值却是 $\mathbb Z/m$。要追踪这个孔缺，可以把首项放进一个内射分解。在分解中原本被后一步消去的信息，经函子取值后可能留下非零上同调。第四章的比较定理允许把所得对象看成原输入的函子值。

## 5.1 正合性与两个计算方向

设 $F:\mathcal A\to\mathcal B$ 为阿贝尔范畴之间的共变加性函子。称 $F$ 右正合，若它将每个短正合列 $0\to A'\to A\to A''\to0$ 送到正合的 $F(A')\to F(A)\to F(A'')\to0$。左正合的条件是在左端保留零与单态射，即 $0\to F(A')\to F(A)\to F(A'')$ 正合。二者同时成立即为正合。反变函子以 $\mathcal A^{\mathrm{op}}$ 为定义域，应用同一约定后将箭头转回原方向。

加性使函子保持零态射、差和有限双积。双积的投影、包含经过函子后满足同一组矩阵恒等，所以逐次分裂的短正合列仍逐次分裂。将 $F$ 逐次作用在复形、链映射和链同伦上，也得到相应的复形、链映射和链同伦，因为定义只用到可由加性函子保持的等式。反变时将降次数记号转成升次数，链同伦的分量也随反转后的箭头改变方向。

**定义 5.1（左右导出函子）**　若 $\mathcal A$ 有足够多投射对象，且 $F$ 右正合，令

$$
L_nF(A)=H_n(F(P_\bullet)),\qquad n\ge0,
$$

其中 $P_\bullet\to A$ 是投射分解。若 $\mathcal A$ 有足够多内射对象，且 $G$ 左正合，令

$$
R^nG(A)=H^n(G(I^\bullet)),\qquad n\ge0,
$$

其中 $A\to I^\bullet$ 是内射分解。

**命题 5.2（函子性与零次）**　以上对象与分解选择无关，精确地说，任意两份分解之间的比较映射诱导典范自然同构。并有 $L_0F\cong F$、$R^0G\cong G$。

**证明**　对 $a:A\to B$ 选分解之间的提升，并在取值后的复形上取同调。第四章定理 4.4 保证不同提升链同伦，因而给出同一同调态射。复合的提升可以取提升的复合，恒等可取恒等。改变分解时，在两份分解之间双向提升恒等。这两次提升在同调上互逆。对 $a$ 比较两条由分解改变得到的复合，它们均提升 $a$，所以同调方块交换。

$P_1\to P_0\to A\to0$ 在 $P_0$ 与 $A$ 处正合。把 $P_1\to P_0$ 分为到其像的满态射和像包含，即可由右正合性知 $F(P_1)\to F(P_0)\to F(A)\to0$ 仍正合。这给出零次同构。对偶论证给出 $R^0G\cong G$。证毕。

若 $A$ 投射，可用只含 $A$ 的零次分解，故 $L_nF(A)=0$ 对 $n>0$。对内射对象也有 $R^nG(A)=0$ 对 $n>0$。若函子正合，它保持任意正合列，因此在分解上计算的所有正次导出均为零。

## 5.2 长正合列与维数平移

**定理 5.3**　在定义 5.1 的假设下，短正合列 $0\to A'\to A\to A''\to0$ 给出自然的长正合列

$$
\cdots\to L_nF(A')\to L_nF(A)\to L_nF(A'')
\to L_{n-1}F(A')\to\cdots\to F(A'')\to0
$$

以及

$$
0\to G(A')\to G(A)\to G(A'')\to R^1G(A')
\to R^1G(A)\to R^1G(A'')\to\cdots .
$$

**证明**　对右正合函子取第四章的 Horseshoe 分解图 $0\to P'\to P\to P''\to0$。每个次数的行可写成标准直和列。它的包含、投影满足双积的矩阵恒等，加性函子保持这组恒等，所以取 $F$ 值后每行仍短正合。第三章定理 3.2 给出由这个复形图计算的长正合列。

对原短正合列之间的态射 $(u',u,u'')$，第四章定理 4.5 给出三个相容的提升，再对它们取 $F$ 值。设两图的连接箭头分别为 $\partial$ 与 $\widetilde\partial$，第三章的自然性给出

$$
H_{n-1}(F(\widetilde u'))\,\partial
=\widetilde\partial\,H_n(F(\widetilde u'')).
$$

其中 $\widetilde u'$ 和 $\widetilde u''$ 是所选链级提升。它们在同调上分别是 $L_{n-1}F(u')$ 与 $L_nF(u'')$，由命题 5.2 不依赖具体提升。若原图态射取恒等而源、目标使用两份不同的 Horseshoe 选择，同一等式说明连接箭头在典范比较同构下相等。内射版本中每个次数也逐次分裂，改用内射 Horseshoe 后取 $G$ 值，再按 $C^n=C_{-n}$ 改写次数，连接箭头便从 $R^nG(A'')$ 到 $R^{n+1}G(A')$。证毕。

对 $K\to P\to A$ 的一次投射满射及其核，长正合列给出 $L_{n+1}F(A)\cong L_nF(K)$，条件是 $n\ge1$。具体地，连接态射两侧是 $L_{n+1}F(P)$ 和 $L_nF(P)$，两者为零。对 $0\to A\to I\to Q\to0$ 则有 $R^nG(Q)\cong R^{n+1}G(A)$，同样取 $n\ge1$。在次数零，相邻项含有原函子的值，需保留其在长正合列中的箭头。

右导出也可由正合列 $0\to X\to A^0\to A^1\to\cdots$ 计算，只要各 $A^j$ 都对 $G$ 无环，即 $R^iG(A^j)=0$ 对 $i>0$。令 $X_0=X$，把原列拆成 $0\to X_j\to A^j\to X_{j+1}\to0$。由左正合性，复形 $G(A^\bullet)$ 在次数 $j$ 的循环对象是 $G(X_j)$，边界由前一项到 $G(X_j)$ 的像给出。零次上同调为 $G(X)$。对 $j\ge1$，相应余核由长正合列识别为 $R^1G(X_{j-1})$，再逐次平移得 $R^jG(X)$。这些识别与增广列的态射相容，因为取像和长正合列的连接箭头都自然。层论中用软层或细层计算上同调时，会用到这一判据。

## 5.3 消去性决定比较映射

一族共变函子 $T^n:\mathcal A\to\mathcal B$，$n\ge0$，若对每条短正合列给出形如定理 5.3 第二条的自然正合列，称为上同调 $\delta$-函子。它之间的态射是一族保持连接箭头的自然变换。说它在正次可消去，指对每个对象 $X$ 和每个 $n>0$，存在单态射 $X\to Y$ 使 $T^n(X)\to T^n(Y)$ 为零。内射分解给出的 $R^nG$ 可沿 $X\to I$ 消去所有正次。

**定理 5.4（右导出的泛性质）**　设 $\mathcal A$ 有足够多内射对象且 $G$ 左正合。若 $T^\bullet$ 为上同调 $\delta$-函子，则任意自然变换 $\phi^0:G\to T^0$ 唯一推广为 $R^\bullet G\to T^\bullet$ 的态射。

**证明**　对每个 $X$ 取 $0\to X\to I\to Q\to0$，其中 $I$ 内射。若 $\phi^{n-1}$ 已构造，则复合

$$
R^{n-1}G(Q)\xrightarrow{\phi^{n-1}}T^{n-1}(Q)
\xrightarrow{\partial_T}T^n(X)
$$

消去 $R^{n-1}G(I)$ 的像。这里用到 $\phi^{n-1}$ 的自然性与 $T^\bullet$ 的正合性。由于 $R^nG(I)=0$，连接箭头 $R^{n-1}G(Q)\to R^nG(X)$ 是这组像的余核，故得到唯一的 $\phi^n_X$。

给定 $f:X\to Y$，将 $X\to Y\to I_Y$ 延拓到 $I_X$，目标内射保证延拓存在。它诱导余核之间的态射，由连接箭头的自然性以及上述满态射的消去可得 $\phi^n$ 的自然性。取 $f=1_X$ 而在两边用不同的内射嵌入，得到与选择无关。

最后，对任意短正合列 $0\to X\to Y\to Z\to0$，将 $X\to I_X$ 延拓到 $Y$，得到从此列到 $0\to X\to I_X\to Q_X\to0$ 的态射。由两条长正合列的自然性，保持后者连接态射的等式也给出保持前者的等式。唯一性逐次来自构造中的满态射。证毕。

对偶地，$L_\bullet F$ 用投射满射来实现消去。定理 5.4 还给出常用的比较判据。设 $T^0=G$，且 $T^n(I)=0$ 对内射 $I$ 与 $n>0$ 成立。取内射嵌入后，$T^n(X)$ 也由 $T^{n-1}(I)\to T^{n-1}(Q)$ 的余核给出，故以上构造逐次给出 $R^nG(X)\cong T^n(X)$。

## 5.4 计算一个未保留的上同调类

设 $m\ge2$，取 $G(-)=\operatorname{Hom}_{\mathbb Z}(\mathbb Z/m,-)$。同态由 $[1]$ 的像决定，所以 $G(B)$ 识别为 $B[m]=\{b\in B:mb=0\}$。它左正合，因为进入核的同态恰好是复合为零的同态。用第四章的内射分解 $0\to\mathbb Z\to\mathbb Q\to\mathbb Q/\mathbb Z\to0$，取值后的次数零是 $0$。次数一为 $(\mathbb Q/\mathbb Z)[m]$，由类 $[1/m]$ 生成，阶为 $m$。因此

$$
R^1G(\mathbb Z)\cong\mathbb Z/m,\qquad R^nG(\mathbb Z)=0\quad(n\ge2).
$$

在开头乘 $m$ 的短正合列中，连接箭头 $G(\mathbb Z/m)\to R^1G(\mathbb Z)$ 为单态射，因为 $G(\mathbb Z)=0$。两端都是阶 $m$ 的有限群，故为同构。这个计算将在下一章由第一变量的投射分解重新得到。

还可用一张具体的内射分解图算出它在生成元上的符号。令 $D=\mathbb Q/\mathbb Z$。左项用 $\mathbb Q\to D$ 的商映射分解，右项用 $D\xrightarrow{\times m}D$ 分解，右项的增广把 $[1]_m$ 送到 $[1/m]$。中项的两次内射对象取为 $\mathbb Q\oplus D$、$D\oplus D$，增广与微分分别是

$$
a\longmapsto(a/m,[a/m]),\qquad
(x,\alpha)\longmapsto([x]-\alpha,m\alpha).
$$

微分的核由 $\alpha=[x]$ 与 $m\alpha=0$ 刻画，正是中项增广的像。给定 $(\beta,\gamma)\in D\oplus D$，先取 $m\alpha=\gamma$，再取有理数 $x$ 代表 $\beta+\alpha$，故微分满射。在两次内射对象上，左列作第一因子的包含，右列作第二因子的投影。增广处的左箭头 $a\mapsto ma$ 送到 $(a,0)$，右箭头送到 $[a/m]$，故分解图与原短正合列交换。

取 $G$ 值后，右列的零次循环 $[1/m]$ 可提升为中列的 $(0,[1/m])$。其微分为 $(-[1/m],0)$，所以连接态射将 $\mathbb Z/m$ 上的恒等送到 $-[1/m]\in D[m]$。这里的符号使用 $D[m]$ 中的标准坐标。下一章将核对它与投射分解坐标的比较。

## 练习

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ha-derived-functor-1">

**练习 5.1**　设 $F$ 右正合，且 $L_1F$ 对所有对象为零。证明 $F$ 正合。

</div>

<div data-mb-exercise="ha-derived-functor-2">

**练习 5.2**　设 $0\to X\to I\to Q\to0$ 与 $0\to Q\to J\to W\to0$ 正合，$I,J$ 内射。对一个左正合 $G$，用 $G$ 的取值和 $R^1G(W)$ 分别表达 $R^2G(X)$ 和 $R^3G(X)$。

</div>

<div data-mb-exercise="ha-derived-functor-3">

**练习 5.3**　取 $G(-)=\operatorname{Hom}_{\mathbb Z}(\mathbb Z/m,-)$。用 $\mathbb Z/n$ 嵌入 $\mathbb Q/\mathbb Z$ 的方式构造两项内射分解，并计算 $R^1G(\mathbb Z/n)$。

</div>
