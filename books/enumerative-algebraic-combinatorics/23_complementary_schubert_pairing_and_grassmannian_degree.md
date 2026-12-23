# 第二十三章　矩形互补配对与 Grassmann 流形的度

在满矩形中，一张图挖走之后，把剩余格子旋转半圈，又得到一张杨图。这个互补动作不只是把格子数凑成总数：它在 Schur 乘法中恰好挑出唯一能与给定图形配成顶次的基项。可以用两个交错式的常数项直接检验配对；如果相乘的是反复加入一格的类，则顶次系数又有另一种读法：从空图走到满图的合法添加次序。

## 23.1　常数项如何挑出互补形状

沿用[第二十二章](22_schur_rectangle_quotient_and_gaussian_hilbert_series.md)的 $R_{a,b}$，令 $\tau$ 为取 $\overline{s_{(b^a)}}$ 系数的整数线性泛函。对于矩形内的 $\lambda=(\lambda_1,\ldots,\lambda_a)$，定义
$$
 \lambda^{\rm c}=(b-\lambda_a,\ldots,b-\lambda_1).
$$
它仍是分拆，且 $|\lambda^{\rm c}|=ab-|\lambda|$；这里「补」后还需反转行序，才能按从长到短排列。

记 $D_\lambda(x)=\det(x_i^{\lambda_j+a-j})_{i,j=1}^a$，$\Delta(x)=D_0(x)$。在 Laurent 多项式的分式域中，第五章的双交错式给 $s_\lambda=D_\lambda/\Delta$。对 $s_\lambda(x^{-1})$，将两个行列式各自倒转列顺序。分子的第 $j$ 列指数变成 $-\lambda_{a+1-j}-j+1$，即 $\lambda^{\rm c}_j+a-j-(b+a-1)$；分母变成 $(a-j)-(a-1)$。把共同的行因子提走，列倒序的两个符号抵消，得到整数 Laurent 恒等式
$$
 s_{\lambda^{\rm c}}(x)
 = (x_1\cdots x_a)^b s_\lambda(x^{-1}) .
\tag{23.1}
$$
特别地，满矩形的 Schur 多项式为 $(x_1\cdots x_a)^b$。

**定理 23.1（互补配对）。** 对矩形内任意两个分拆 $\lambda,\mu$，
$$
 \tau(\overline{s_\lambda}\,\overline{s_\mu})
      =\begin{cases}
        1,&\mu=\lambda^{\rm c},\\
        0,&\mu\ne\lambda^{\rm c}.
       \end{cases}
\tag{23.2}
$$
因此每个次数的整基与其互补次数的整基成对偶，配对在整数上已是完美的。

**证明。** 先在 $\mathbb Q$ 系数上使用下列常数项配对，再把算出来的整数系数读回 $\mathbb Z$：
$$
 \langle f,g\rangle_a=
  \frac1{a!}\operatorname{CT}\bigl(f(x)g(x^{-1})\Delta(x)\Delta(x^{-1})\bigr).
$$
代入两个 Schur 式，需取的常数项就来自 $D_\lambda(x)D_\mu(x^{-1})$。分子的两套指数都严格递减。要使每个变量指数抵消，两套指数的集合必须相同；排序后便只在 $\lambda=\mu$ 时能成立，此时两个排列必须相同。共有 $a!$ 对，符号平方都是 $1$。所以这对积使有限变量的 Schur 基正交归一。特别地，$s_\lambda s_\mu$ 中满矩形项的系数是 $\langle s_\lambda s_\mu,(x_1\cdots x_a)^b\rangle_a$。将第一个因子 $s_\lambda$ 连同满矩形的逆变量项合并，由式（23.1）即是 $\langle s_\mu,s_{\lambda^{\rm c}}\rangle_a$。最后，取商只扔掉矩形外的基项，不动满矩形项，得到式（23.2）。矩形互补是双射，故矩阵为置换矩阵，在整数上可逆。

例如 $2\times2$ 矩形里的 $(2,0)$ 和 $(1,1)$ 都是各自的互补，彼此却不互补。因而这两个二次项的平方各给顶次类，而其交叉乘积为零。这不是仅从「两次之和是四」就能推断的；次数相合只是必要条件。

## 23.2　反复乘一格，等于数合法添加次序

记 $h=\overline{h_1}$。对 $\lambda\subseteq\nu\subseteq(b^a)$，斜标准杨表指把 $1,\ldots,|\nu|-|\lambda|$ 无重复地填进 $\nu\setminus\lambda$，行、列都严格递增。写 $f^{\nu/\lambda}$ 为其个数。

**命题 23.2（一格乘法的幂）。** 对 $r\ge0$，
$$
 h^r\,\overline{s_\lambda}
 =\sum_{\substack{\lambda\subseteq\nu\subseteq(b^a)\\
                   |\nu|-|\lambda|=r}}
       f^{\nu/\lambda}\,\overline{s_\nu}.
\tag{23.3}
$$

**证明。** 每乘一次 $h$，Pieri 规则以系数一增加一格。重复 $r$ 次，通向 $\nu$ 的每条路径都给一个单位贡献。把新增的第 $j$ 个格子标为 $j$；由于每一步都必须已是一个杨图，新格子的左邻或上邻如果也要添加，就一定更早出现，所以得递增表。反过来，按斜表的编号依次加格，左上所有前置格子或已在 $\lambda$ 中、或有更小编号；所以每一步均为合法杨图。这两个操作互逆。因为格子只增不减，只要终点在矩形中，途中便不会越过矩形边界。因此商环的逐步舍弃不改变这些计数。

从空图出发，取 $r=ab$，有
$$
 \tau(h^{ab})=f^{(b^a)}
   =\frac{(ab)!}{\displaystyle\prod_{i=1}^a\prod_{j=1}^b(a-i+b-j+1)}
   =(ab)!\prod_{i=0}^{a-1}\frac{i!}{(b+i)!}.
\tag{23.4}
$$
这里第一个等号是式（23.3），第二个用[第十章的钩长公式](10_standard_tableaux_and_hook_lengths.md)，最后一个按每一行收集 $b$ 个连续整数。在上章引用的 Schubert 表示中，$h$ 对应 Plücker 嵌入的超平面类：Plücker 线丛是万有子丛之对偶的行列式。点类积分为 $1$，故式（23.4）也是 $\operatorname{Gr}(a,a+b)$ 的 Plücker 度。代数乘法已经证明；这一几何解释使用同一条外引的 Schubert 表示。

**例 23.3（两行两列的完整短算例）。** 从 $h^2=\overline{s_{(2)}}+\overline{s_{(1,1)}}$ 出发，各项再添一格都只剩 $(2,1)$，所以 $h^3=2\overline{s_{(2,1)}}$；再添一格即 $h^4=2\overline{s_{(2,2)}}$。同样，按式（23.2）平方时只保留两个自互补项的平方，两个交叉项都为零，也得到 $2$。两种算法分别回答「有几条增长路径」与「哪两个类能交到顶次」。

## 习题

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 在 $R_{2,2}$ 中计算 $\overline{s_{(2)}}^2$、$\overline{s_{(1,1)}}^2$ 与交叉乘积。再从 $h$ 逐次乘到 $h^4$，复核这个顶次系数。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 在 $3\times4$ 矩形中取 $\lambda=(3,1,0)$，求互补分拆，并分别计算它与 $\overline{s_{\lambda^{\rm c}}}$、$\overline{s_{(4,2,2)}}$ 相乘所得的顶次系数。为什么只比较总格数分不出这两种情况？

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 计算 $R_{2,3}$ 中的 $h^3,h^4$，然后用一次独立的标准表计数核对 $h^4$ 两个系数（可用钩长公式）。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 用式（23.4）求 $\operatorname{Gr}(3,5)$ 的 Plücker 度；再用互补端附近的 Pieri 乘法复算顶次系数。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 对 $2\times b$ 矩形，将添格记录成「添第一行」或「添第二行」的词。不用钩长公式，用反射第一次违规的前缀证明顶次系数为 $\binom{2b}{b}-\binom{2b}{b+1}$。

</div>

[核对本章题解](SOLUTIONS.md#第二十三章)
