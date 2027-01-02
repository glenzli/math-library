# 第二十二章　有限群的转移映射与 Burnside 正规补

有限群的转移同态由群在子群右陪集集合上的作用构造，取值于该子群的阿贝尔化。其定义与陪集代表元无关。借助转移的循环公式及阿贝尔 Sylow 子群的共轭控制，本章证明 Burnside 正规补定理。

## 22.1 转移同态的构造

设 $G$ 为有限群、$H\le G$，取 $H$ 的全部互异右陪集 $Ht_1,\ldots,Ht_k$ 的代表元 $t_i$，其中 $k=[G:H]$。右乘任意 $g\in G$ 给出右陪集集合的置换，逆由右乘 $g^{-1}$ 给出；记该置换为 $\sigma_g$（即 $Ht_ig=Ht_{\sigma_g(i)}$）。于是存在唯一修正因子 $h_i(g)=t_i g t_{\sigma_g(i)}^{-1}\in H$，满足
$$
 t_i g=h_i(g)t_{\sigma_g(i)}.
$$
令 $H^{\rm ab}=H/[H,H]$，横线表示在该商中的像。

**命题（转移映射）。** 定义
$$
 \operatorname{Ver}_{G,H}(g)=\prod_{i=1}^k\overline{h_i(g)}\quad\in H^{\rm ab}.
$$
这是群同态，且与代表元的选取和顺序无关。

**证明。** 更换同一陪集中的代表元为 $t_i'=a_it_i$（$a_i\in H$）。由于右陪集未变，置换 $\sigma_g$ 不变，新修正因子为 $a_i h_i(g)a_{\sigma_g(i)}^{-1}$。在 $H^{\rm ab}$ 中乘法交换，乘积中全部 $\overline{a_i}$ 与经置换的全部 $\overline{a_{\sigma_g(i)}}^{-1}$ 因 $\sigma_g$ 为置换而完全抵消，故转移的值保持不变。任意重编号同时重排各因子，在阿贝尔化中乘积亦不变；两个操作已经包括任意代表元及编号的选取。再考虑右乘 $g$ 后右乘 $h$，由修正因子的定义得到
$$
 t_i gh=h_i(g)h_{\sigma_g(i)}(h)t_{\sigma_h(\sigma_g(i))}.
$$
因此 $\sigma_{gh}=\sigma_h\circ\sigma_g$，且 $h_i(gh)=h_i(g)h_{\sigma_g(i)}(h)$；取阿贝尔化中的像并对全部 $i$ 相乘，后半因子由 $\sigma_g$ 重编号后恰给出 $\operatorname{Ver}_{G,H}(h)$，故 $\operatorname{Ver}_{G,H}(gh)=\operatorname{Ver}_{G,H}(g)\operatorname{Ver}_{G,H}(h)$。由定义 $\operatorname{Ver}_{G,H}(1)=1$，故为群同态。证毕。

若直接在 $H$ 中计算乘积而不取阿贝尔化，在一般情形不能交换顺序，代表元更换所引入的因子也未必能消去；因此取阿贝尔化是上述乘积不变量成立的重要条件。

## 22.2 转移的陪集循环公式

**命题（循环公式）。** 固定 $g$，在其诱导的右陪集置换中，每个循环任选起点 $Ht_i$，记其长度为 $\ell_i$。则
$$
 \operatorname{Ver}_{G,H}(g)
 =\prod_{\text{循环 }i}\overline{\,t_i g^{\ell_i}t_i^{-1}\,}.
$$
每个参与乘积的原元素均属于 $H$ 中。

**证明。** 对一个长度为 $\ell_i$ 的循环，记其指标按次序为 $i=i_0,i_1,\ldots,i_{\ell_i-1}$，其中 $\sigma_g(i_j)=i_{j+1}$、下标模 $\ell_i$。依修正因子的等式逐次右乘 $g$，有 $t_i g^{\ell_i}=h_{i_0}(g)h_{i_1}(g)\cdots h_{i_{\ell_i-1}}(g)t_i$，故按此循环次序的因子乘积等于 $t_i g^{\ell_i}t_i^{-1}\in H$。在 $H^{\rm ab}$ 中可以重新排列因子，将原乘积按所有不交循环分组，得到所述公式。该循环内若选择另一位置为起点，相应循环因子乘积仅作循环重排，在阿贝尔化中的像保持不变。

![右陪集作用的三循环及修正因子](assets/ch22-transfer-coset-cycle.svg)

图22.1　一个长度为3的陪集循环。按循环次序相乘，修正因子之间的代表元及其逆逐项抵消，得到 $t_1g^3t_1^{-1}$；转移使用其在 $H^{\rm ab}$ 中的像。

该公式将转移计算归结为群元素各次幂在 $H$ 中的共轭元素的乘积。例如若 $h\in H$ 在 $G$ 的中心中，右乘 $h$ 固定每个右陪集，每个修正因子恰为 $h$，故转移为 $\overline h^{[G:H]}$。

## 22.3 阿贝尔 Sylow 子群中的共轭

**引理（正规化子控制共轭）。** 设 $P$ 是 $G$ 的阿贝尔 Sylow $p$-子群，$A\le P$ 且 $gAg^{-1}\le P$。则存在 $n\in N_G(P)$ 使得
$$
 nan^{-1}=gag^{-1}\qquad(a\in A).
$$

**证明。** 令 $B=gAg^{-1}\le P$。因为 $A\le P$，也有 $B\le gPg^{-1}$。由于 $P$ 为阿贝尔群，两个群 $P,gPg^{-1}$ 均交换且含 $B$，因此二者都逐点中心化 $B$，即包含于 $C_G(B)=\{c\in G:cb=bc\ \text{对所有 }b\in B\}$。它们在 $G$ 中已为 Sylow $p$-子群，故在这个中心化子中亦为 Sylow $p$-子群。由 Sylow 共轭定理，存在 $c\in C_G(B)$ 使 $c(gPg^{-1})c^{-1}=P$。令 $n=cg$，则 $n\in N_G(P)$，且对每个 $a\in A$，因 $gag^{-1}\in B$ 且 $c$ 逐点中心化 $B$，有 $nan^{-1}=c(gag^{-1})c^{-1}=gag^{-1}$。因此所得正规化子元素同时实现 $A$ 上的整个共轭，而不只分别实现某个元素的共轭。

若 $P\subseteq Z(N_G(P))$，因 $P\le N_G(P)$，故 $P$ 为阿贝尔群，且正规化子 $N_G(P)$ 逐点中心化 $P$。若 $u,v\in P$ 在 $G$ 中共轭，则取 $A=\langle u\rangle$ 及使 $u$ 共轭至 $v$ 的元素，应用上一引理可选择 $n\in N_G(P)$ 使 $nun^{-1}=v$。然而正规化子逐点固定 $P$，故 $u=v$。这只断言 $G$ 中的共轭关系限制于 $P$ 时为平凡关系，不断言 $P\subseteq Z(G)$。

## 22.4 Burnside 正规 p 补定理

**定理（Burnside 正规 $p$-补定理）。** 若 $P$ 是有限群 $G$ 的 Sylow $p$-子群，且 $P\subseteq Z(N_G(P))$，则存在唯一正规子群 $K\triangleleft G$ 满足
$$
 |K|=[G:P],\qquad G=KP,\qquad K\cap P=1 .
$$
因此$K$ 是一个阶不被 $p$ 整除的正规补。

**证明。** 对任何 $u\in P$，循环公式的每个贡献项 $t_i u^{\ell_i}t_i^{-1}$ 在 $P$ 中，并与 $u^{\ell_i}\in P$ 共轭。由上一节知二者相等。因为 $P$ 已交换，得到
$$
 \operatorname{Ver}_{G,P}(u)=u^{\sum_i\ell_i}=u^{[G:P]} .
$$
令 $m=[G:P]$，则 $\gcd(m,|P|)=1$。在阿贝尔群 $P$ 上，$u\mapsto u^m$ 为群同态；由 Bézout 等式存在整数 $b$ 使 $bm\equiv1\pmod{|P|}$，而 Lagrange 定理给 $u^{|P|}=1$，故 $u\mapsto u^b$ 为其逆。由于 $P$ 阿贝尔，转移的目标 $P^{\rm ab}$ 自然识别为 $P$，上一式表明 $\operatorname{Ver}_{G,P}|_P$ 是自同构。因此转移满射，且其正规核 $K$ 的阶为 $|G|/|P|=[G:P]$，并有 $K\cap P=1$。因 $K$ 正规，$KP$ 为子群，阶为 $|K||P|/|K\cap P|=|G|$，故 $KP=G$。若另有正规 $p$-补 $L$，则 $|L|=[G:P]$，正规子群之积 $KL$ 也是子群，且其阶 $|K||L|/|K\cap L|$ 与 $p$ 互素。由 Lagrange 定理，该阶整除 $|G|$，故不超过 $[G:P]$；又同时包含阶为 $[G:P]$ 的 $K,L$，因此 $K=L$。这证明正规补的存在与唯一性。

比如 $S_3$ 的二阶 Sylow 子群为某个对换生成的群，其正规化子恰是它本身，故存在正规二补 $A_3$。当 $p=3$ 时，正规化子是整个 $S_3$ 且存在使三循环取逆的共轭，故中心条件不成立。下一章进一步研究利用转移计算阿贝尔化中对应 $p$ 的 Sylow 部分。历史原文见 [Burnside《有限阶群论》第二版](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/burnside1911.pdf)。

## 习题

<div data-mb-exercise="ch22-ex01">

若 $H\triangleleft G$，对 $h\in H$ 用陪集循环公式写出 $\operatorname{Ver}_{G,H}(h)$；说明 $H$ 若在 $G$ 的中心中，公式怎样进一步简化。

</div>

<div data-mb-exercise="ch22-ex02">

令 $H=\langle(12)\rangle\le S_3$。先计算 $(123)$ 在三个右陪集上的作用，再求两个生成元 $(123),(12)$ 的转移，验证该转移的核。

</div>

<div data-mb-exercise="ch22-ex03">

令 $G=\langle a\rangle$ 是十二阶循环群，$H=\langle a^3\rangle$。直接用一个陪集循环计算 $\operatorname{Ver}_{G,H}(a)$ 并求其核；同时核对它在 $H$ 上的取幂公式。

</div>

<div data-mb-exercise="ch22-ex04">

设 $P$ 为有限群 $G$ 的 Sylow $p$-子群，不要求 $P$ 交换。若 $A\le Z(P)$ 且 $gAg^{-1}\le Z(P)$（$g\in G$），证明存在 $n\in N_G(P)$，使得对每个 $a\in A$，均有 $nan^{-1}=gag^{-1}$。指出原证明使用的中心化条件。

</div>

<div data-mb-exercise="ch22-ex05">

设 $P$ 是有限群 $G$ 的 Sylow $p$-子群，且 $|P|=p$、$\gcd(|G|,p-1)=1$。证明 $G$ 有正规 $p$-补。将结论应用于 $|G|=75,p=3$ 的情形。

</div>

[查看本章题解](SOLUTIONS.md#第二十二章)
