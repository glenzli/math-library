# 第三十章　两次右导出，怎样成为同一个双复形

一个左正合函子取过之后，再施加另一个左正合函子，可能在两处都丢失正合性。先分别记下这两次损失，并不能直接相加得到复合的导出函子；它们之间还可能有不同页上的微分。本章从注入马蹄引理出发，把每个上链对象、边界、循环和上同调一起分解，再沿两个方向读同一份总复形，明确何时可以计算复合。

## 30.1　把正合列提升为逐项分裂的分解

以下函子均可加。在有足够注入对象的阿贝尔范畴中，对短正合列 $0\to A\to B\to C\to0$，可以将端点各自选好的注入分解扩成一条逐项分裂短正合列
$$
0\longrightarrow I_A^\bullet\longrightarrow I_B^\bullet
\longrightarrow I_C^\bullet\longrightarrow0.
$$
这就是注入版的马蹄引理。“逐项分裂”不要求有与微分交换的分裂。

**证明。** 用 $I_A^0$ 的注入性，将 $A\hookrightarrow I_A^0$ 延拓到 $B$；把这个延拓和复合 $B\to C\hookrightarrow I_C^0$ 作直和，得到 $B\to I_A^0\oplus I_C^0$。此箭头为单态：它的核先落到 $A$，再由第一分量排除。把它放在两条短正合列的中间竖箭头，蛇引理说明三个竖箭头的余核再形成一条短正合列。对这些余核重复同一个步骤；端点的下一项嵌入是原注入分解给出的。用「商到余核，再嵌入下一项」定义各分解的微分，得到交换的正合复形，且每一层中间项就是两个端点项的直和。$\square$

给非负次上链复形 $K^\bullet$，用 $B^qK$、$Z^qK$ 分别记边界与循环，约定 $B^0K=0$。为每个 $B^qK$ 与 $H^q(K)$ 选注入分解，记第 $p$ 项为 $B^{p,q}$ 与 $W^{p,q}$。先对 $0\to B^qK\to Z^qK\to H^q(K)\to0$ 用马蹄引理，得到循环的分解 $Z^{p,q}$；再对 $0\to Z^qK\to K^q\to B^{q+1}K\to0$ 用它，得到 $K^q$ 的分解 $J^{p,q}$。这里 $q$ 始终是原上链次数，$p$ 始终是注入分解次数。

纵向 $d_v$ 是分解微分，提高 $p$；横向 $d_h$ 提高 $q$，由
$$
J^{p,q}\twoheadrightarrow B^{p,q+1}
\hookrightarrow Z^{p,q+1}\hookrightarrow J^{p,q+1}
$$
定义。所有箭头由马蹄构造，是分解之间的链映射，故 $d_hd_v=d_vd_h$。水平微分的平方为零，因为再做一次先投影时，前一步的像已经落在该投影的核。对固定 $p$，横向循环、边界、上同调分别为 $Z^{p,q}$、$B^{p,q}$、$W^{p,q}$，相关短列逐项分裂。这样得到的双复形是一份 **Cartan–Eilenberg 注入分解**。构造的收益是：应用一个不正合的可加函子之后，横向的这些逐项分裂短列仍然正合。

## 30.2　两个读法并合为一个复合导出函子

**定理 30.1（Grothendieck 谱序列）。** 设 $\mathcal A,\mathcal B,\mathcal C$ 为阿贝尔范畴，前两者有足够注入对象；$F:\mathcal A\to\mathcal B$、$G:\mathcal B\to\mathcal C$ 左正合。若每个 $\mathcal A$ 中的注入对象 $I$ 满足 $R^pG(F(I))=0$ 对所有 $p>0$，则对 $A\in\mathcal A$ 有第一象限上同调谱序列
$$
E_2^{p,q}=R^pG(R^qF(A))\quad\Longrightarrow\quad R^{p+q}(G\circ F)(A).
$$
其微分 $d_r$ 的双次数为 $(r,1-r)$，稳定页是总上同调有限降滤过的关联分次。

**证明。** 取 $A$ 的注入分解 $I^\bullet$，令 $K^\bullet=F(I^\bullet)$，再对它作上节的 $J^{p,q}$。用 $D^{p,q}=G(J^{p,q})$ 构造双复形，总微分取 $d_h+(-1)^q d_v$：两种混合复合原来相等，横向提高 $q$ 后的符号使它们对消。

以 $p$ 作降滤过，第一步先取横向上同调。由逐项分裂，有 $E_1^{p,q}=G(W^{p,q})$，该页的微分是带 $(-1)^q$ 的纵向分解微分，所以 $E_2^{p,q}=R^pG(H^q K)=R^pG(R^qF(A))$。若以 $q$ 作另一降滤过，先取纵向上同调，得到 $R^pG(K^q)$。由假设 $p>0$ 全部消失；$p=0$ 正是 $G(K^q)$，余下的微分为原上链微分。总上同调于是识别为 $H^*(G(K^\bullet))=R^*(G\circ F)(A)$。两个滤过在每个总次数都只包含有限层，可用[第八章](08_double_complexes_and_spectral_sequences.md)的翻页与收敛计算；将上链次数和降滤过下标同时取负，即化为那里的链复形表记。有限性保证第二种读法没有隐藏的扩张问题，因为每个总次只剩一个非零滤过商。$\square$

这里仅要求 $F(I)$ 对 $G$ 无高阶导出，不要求它自己一定注入。更一般的导出范畴表述和比较映射见 [The Stacks Project, Grothendieck spectral sequence](https://stacks.math.columbia.edu/tag/015N)。

## 30.3　无高阶导出的条件不能省略

在阿贝尔群范畴取 $F=G=\operatorname{Hom}_{\mathbb Z}(\mathbb Z/m,-)$，等同于取被 $m$ 杀掉的子群，$m\ge2$。复合 $G\circ F$ 就是 $F$。对长度一的自由分解 $0\to\mathbb Z\xrightarrow{m}\mathbb Z\to\mathbb Z/m\to0$，取 $\operatorname{Hom}$ 得 $R^1F(M)=M/mM$、$R^iF(M)=0$ 对 $i\ge2$。若把假设删掉，取 $A=\mathbb Z/m$，预期的 $E_2$ 会在 $p,q\in\{0,1\}$ 的四格各有 $\mathbb Z/m$；其中 $(1,1)$ 没有可达的入射或出射微分，必活到稳定页。但 $R^2(G\circ F)(A)=0$，不可能含这个滤过商。实际是 $I=\mathbb Q/\mathbb Z$ 虽注入，$F(I)$ 却是 $\mathbb Z/m$，而 $R^1G(F(I))\ne0$。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 对 $0\to\mathbb Z/2\to\mathbb Z/4\to\mathbb Z/2\to0$ 用马蹄引理，得到逐项分裂的分解短列。证明无论怎么选分解，这条短列都不能作为复形短列分裂。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 在定理 30.1 下，分别假设 $F$ 正合或 $G$ 正合，指出 $E_2$ 只在哪一条轴上非零，并写出相应的复合导出公式。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 若 $F$ 是某个正合函子的右伴随，证明它将注入对象送到注入对象。解释这个性质为何足以提供定理 30.1 的无高阶导出条件。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 考虑只有四个非零格的交换双复形：$a,b,c,z$ 位于 $(p,q)=(0,1),(1,1),(1,0),(2,0)$，各张成一份 $\mathbb Z$。非零箭头为 $d_v a=b$、$d_h c=b$、$d_v c=m z$，其中 $m\ge2$。按 $p$ 滤过，算 $d_2([a])$ 和总上同调，并用总微分矩阵复核。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 在定理 30.1 的构造中，对模范畴说明为什么 $p=0$ 的边缘映射 $H^n(GK^\bullet)\to G(H^n(K^\bullet))$ 由对商映射 $Z^nK\to H^n(K)$ 应用 $G$ 而得。也就是把 $G(Z^nK)$ 中的闭元送到 $G(H^n(K))$。使用增广 $K^q\hookrightarrow J^{0,q}$ 和降滤过。

</div>
