# 第四十七章　模表示的顶点与源：最小的诱导子群为何共轭

相对投射性允许一个模成为多个不同诱导模的直和项。对于不可分解模，借助端同态环的性质、Mackey 分解及诱导传递性，可以缩减相对投射子群，证明极小相对投射 p 子群在共轭意义下唯一，并建立顶点与源的存在性。

设 $G$ 为有限群，$k$ 为特征 $p>0$ 的域（$p$ 为素数），$M$ 为非零有限维不可分解左 $kG$ 模。用如下记号表示共轭子群：

$$
 {}^gH=gHg^{-1}.
$$

## 47.1 不可分解模从有限直和的一块分出来

**引理。** 若不可分解模 $M$ 为有限直和 $\bigoplus_{i=1}^r B_i$ 的直和项（$r\ge1$），则 $M$ 为至少一个 $B_i$ 的直和项。

**证明。** 先证 $\operatorname{End}_{kG}(M)$ 中非单位对加法封闭。任一端同态 $f$ 的核序列 $\ker f^a$ 递增、像序列 $\operatorname{im}f^a$ 递减，由有限维性最终稳定。取正整数 $a$ 使两序列均稳定，若 $f^a x\in\ker f^a$，则 $x\in\ker f^{2a}=\ker f^a$，所以 $f^a x=0$。因此 $\ker f^a\cap\operatorname{im}f^a=0$，并由秩–零度公式得 $M=\ker f^a\oplus\operatorname{im}f^a$。两项均为子模，由不可分解性知其中一个为零。若核为零，$f$ 单射，因有限维而为等变同构；若像为零，$f^a=0$，故 $f$ 幂零。

若非单位 $a,b$ 的和可逆，令 $c=(a+b)^{-1}$，则 $ca$ 仍非单位（与单位相乘不改变可逆性），故幂零；所以 $1-ca$ 可逆（其逆为有限几何级数）。然而 $1-ca=c(a+b)-ca=cb$，后者仍为非单位，矛盾。由此非单位对有限求和封闭。将 $M$ 与有限直和 $\bigoplus_i B_i$ 的分裂写成各分量映射 $j_i:M\to B_i$、$p_i:B_i\to M$，有 $\operatorname{id}_M=\sum_i p_i j_i$。若所有 $p_i j_i$ 均为非单位，则右端为非单位，矛盾。故某个 $p_i j_i$ 可逆，取 $p_i'=(p_i j_i)^{-1}p_i$，则 $p_i'j_i=\operatorname{id}_M$。由此 $M$ 是 $B_i$ 的直和项。

## 47.2 两个相对投射子群可以取一个共轭交

**定理（交子群缩减）。** 若不可分解模 $M$ 同时相对于 $H$ 和 $K$ 投射，则存在 $g\in G$ 使 $M$ 相对于 $H\cap{}^g K$ 投射。

**证明。** 由[相对投射的分裂判据](46_relative_projectivity_and_higman_trace.md)，$M$ 是 $\operatorname{Ind}_H^G\operatorname{Res}_H^G M$ 的直和项。另一方面，由于相对于 $K$ 投射，$M$ 是某个 $\operatorname{Ind}_K^G N$ 的直和项。诱导和限制均保持直和分裂，故 $M$ 是

$$
 \operatorname{Ind}_H^G\operatorname{Res}_H^G\operatorname{Ind}_K^G N
$$

的直和项。按[第三十一章的 Mackey 分解](31_mackey_decomposition_and_permutation_module_rank.md)（其张量坐标证明适用于任意域，不依赖半单性），取双陪集代表集 $D$ 对应 $H\backslash G/K$。记 $J_g=H\cap gKg^{-1}$，以 $N_g$ 表示底层空间为 $N$ 的 $kJ_g$ 模，作用定义为 $a\cdot n=(g^{-1}ag)n$，则 $\operatorname{Res}_H^G\operatorname{Ind}_K^G N\cong\bigoplus_{g\in D}\operatorname{Ind}_{J_g}^H N_g$。将两侧诱导到 $G$ 并利用诱导的传递性，得到 $\bigoplus_{g\in D}\operatorname{Ind}_{J_g}^G N_g$。由有限直和的引理，$M$ 为某一项的直和项。因此相对于该 $J_g=H\cap gKg^{-1}$ 投射。

这里一般不能取 $g$ 为单位元。两个不同的子群可能具有较小的交，但某个共轭子群可以与另一个子群相同。

## 47.3 顶点、源和两个基本判例

**定理。** 存在一个关于包含关系极小的 $p$ 子群 $Q$，使 $M$ 相对于 $Q$ 投射。所有这样的 $Q$ 彼此共轭，称为 $M$ 的顶点。若 $M$ 相对于任意子群 $H$ 投射，则顶点 $Q$ 包含于 $H$ 的某个共轭子群。此外存在不可分解 $kQ$ 模 $U$，使 $M$ 是 $\operatorname{Ind}_Q^G U$ 的直和项；这样的 $U$ 称为一个源。

**证明。** 取 Sylow $p$ 子群 $P$，其指数在 $k$ 中可逆，所以相对投射 $p$ 子群的集合非空。由有限性，取其中关于包含关系极小的子群 $Q$。若 $M$ 相对于 $H$ 投射，则交子群定理给出 $g\in G$ 使 $M$ 相对于 $Q\cap gHg^{-1}$ 投射；交为 $Q$ 的 $p$ 子群，极小性迫使交等于 $Q$，故 $Q\le gHg^{-1}$。若 $H$ 也是极小相对投射 $p$ 子群，同理 $H$ 包含于 $Q$ 的某个共轭子群，两者阶相等，故前一包含为等号，得到共轭性。为证明源的存在，将 $\operatorname{Res}_Q^G M$ 作有限个非零不可分解模的直和分解（可对维数归纳构造）。由截面判据，$M$ 是此直和的诱导模的直和项；诱导保持直和，因此由第一节引理，$M$ 是某个 $\operatorname{Ind}_Q^G U$ 的直和项，其中 $U$ 为所选分解的一项，给出源。

若源 $U$ 作为 $kQ$ 模还相对于真子群 $R<Q$ 投射，则存在 $kR$ 模 $L$ 使 $U$ 为 $\operatorname{Ind}_R^Q L$ 的直和项。施加诱导到 $G$ 的函子并保持分裂，再由诱导传递性知 $\operatorname{Ind}_Q^G U$ 为 $\operatorname{Ind}_R^G L$ 的直和项，故 $M$ 也是后者的直和项。于是 $M$ 相对于 $R$ 投射，而 $R$ 为 $p$ 子群，与 $Q$ 极小矛盾。因此任一个源作为 $kQ$ 模均不相对于 $Q$ 的真子群投射。上述论证仅给出源的存在性和这一性质，不给出源的唯一性分类。

不可分解投射模的顶点是平凡子群。平凡表示 $k$ 的顶点则是 Sylow $p$ 子群：它对这样的子群相对投射，但对于任一阶较小的 $p$ 子群，相对迹为乘以在 $k$ 中为零的指数，不能得到恒等映射。

## 习题

<div data-mb-exercise="ch47-ex01">

设 $M$ 不可分解，并有 $kG$ 端同态 $f_1,\ldots,f_r$ 满足 $\sum_i f_i=1$。证明至少一个 $f_i$ 可逆，并应用该结论说明由 $f_i=p_i j_i$ 如何得到 $M$ 是 $B_i$ 的直和项。

</div>

<div data-mb-exercise="ch47-ex02">

取 $G=S_3$、$k=\mathbb F_2$，求出平凡表示的顶点和一个源。两个不同的二阶子群的交是平凡群，说明此事实为何不与交子群定理矛盾。

</div>

<div data-mb-exercise="ch47-ex03">

取 $G=S_3,k=\mathbb F_2$，令 $W=\{(x_1,x_2,x_3):x_1+x_2+x_3=0\}$ 带坐标置换作用。证明 $W$ 不可分解，且限制到 $\langle(12)\rangle$ 是自由模。求 $W$ 的顶点。

</div>

<div data-mb-exercise="ch47-ex04">

若不可分解模 $M$ 相对于正规子群 $H\lhd G$ 投射，判定是否总能将它的任一个顶点 $Q$ 都包含在 $H$ 中。若 $H$ 的阶与 $p$ 互素，进一步判定该模的通常投射性。

</div>

<div data-mb-exercise="ch47-ex05">

设 $p$ 不整除不可分解模 $M$ 的维数。利用相对迹判据证明它的任一个顶点都是 Sylow $p$ 子群。说明该论证为何不要求 $M$ 为平凡表示。

</div>

[查看本章题解](SOLUTIONS.md#第四十七章)
