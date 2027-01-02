# 第四十六章　相对投射性：把一个子群同态的迹搬回全群

当域的特征整除有限群的阶时，通常的群平均投影不再适用。本章引入相对投射模，证明相对投射性等价于诱导–限制余单位的分裂，继而以子群端同态的相对迹给出 Higman 判据及 Sylow 子群检测定理。

全章设 $G$ 有限、$k$ 为域，表示都有限维，写 $\operatorname{Ind}_H^G N=kG\otimes_{kH}N$，$\operatorname{Res}_H^G M$ 为限制到 $H$ 的表示。

## 46.1 只需检查一个固定的诱导表示

称 $G$-模 $M$ **相对于 $H$ 投射**，若它是某一 $\operatorname{Ind}_H^G N$ 的直和项。令

$$
 \epsilon_M:kG\otimes_{kH}\operatorname{Res}_H^G M\longrightarrow M,
 \qquad g\otimes m\longmapsto gm.
$$

**命题。** $M$ 相对于 $H$ 投射，当且仅当 $\epsilon_M$ 具有 $G$-线性截面。

**证明。** 若存在截面，则 $M$ 为诱导模的直和项。反之，先考虑诱导模 $B=kG\otimes_{kH} N$ 本身。它具有截面

$$
 s_B:g\otimes n\longmapsto g\otimes(1\otimes n).
$$

因为若 $h\in H$，外层张量中的 $gh$ 可移至内层张量，得到 $g\otimes(h\otimes n)=g\otimes(1\otimes hn)$，故公式保持平衡关系，且与 $G$ 作用相容；再复合 $\epsilon_B$ 即为恒等。若 $M$ 是 $B$ 的直和项，将 $M$ 嵌入 $B$，再复合该截面，最后对内层模施加投影 $B\to M$，得到所需截面。

## 46.2 每份陪集坐标是第一份搬过去的

对 $f\in\operatorname{End}_{kH}(M)$ 定义

$$
 \operatorname{Tr}_H^G(f)=\sum_{gH\in G/H}gfg^{-1}
    \in\operatorname{End}_{kG}(M).
$$

这里 $gfg^{-1}$ 指 $m\mapsto gf(g^{-1}m)$。由于 $f$ 与 $H$ 的作用交换，更换左陪集代表元不改变求和项；全群的共轭作用仅置换求和项。

**定理（Higman 相对迹判据）。** $M$ 相对于 $H$ 投射，当且仅当 $\operatorname{id}_M$ 属于 $\operatorname{Tr}_H^G$ 的像。

**证明。** 按 $G/H$ 将目标诱导模表示为各个 $g\otimes M$ 所对应的向量空间的直和。对 $H$-线性 $f$，令

$$
 S_f(m)=\sum_{gH\in G/H}g\otimes f(g^{-1}m).
$$

更换代表元 $g$ 为 $gh$ 时，$gh\otimes f(h^{-1}g^{-1}m)=g\otimes f(g^{-1}m)$，故良定义。$G$ 左乘置换陪集代表集，从而 $S_f$ 为 $G$-线性的。若 $S$ 是任一 $G$-线性映射到该诱导模，取 $1\otimes M$ 分量得到 $f$，它与 $H$ 的作用交换，因为 $H$ 保持这一陪集且不将其他陪集映入该陪集。将 $m$ 替换为 $g^{-1}m$，利用 $S$ 的等变性，从单位陪集坐标确定 $S(m)$ 的 $gH$ 坐标得 $f(g^{-1}m)$。故任意 $S$ 都是 $S_f$。最后 $\epsilon_M S_f=\operatorname{Tr}_H^G(f)$，故截面存在当且仅当恒等映射属于相对迹的像。

## 46.3 两种无需找矩阵的判法

若 $[G:H]$ 在 $k$ 中可逆，取 $f=[G:H]^{-1}\operatorname{id}_M$ 可知每个 $M$ 都相对于 $H$ 投射。另一方面，若 $[G:H]=0$ 于 $k$ 且 $\dim_kM$ 在 $k$ 中不为零，则 $M$ 不能相对于 $H$ 投射：对相对迹取普通矩阵迹，得到 $[G:H]\operatorname{tr}_k(f)=0$，但 $\operatorname{tr}_k(\operatorname{id}_M)=\dim_kM$。该条件是相对投射性的必要条件所导出的障碍，不能一般地用作充分判据。

**推论（Sylow 检测）。** 若 $\operatorname{char}k=p>0$ 且 $P$ 为 Sylow $p$ 子群，则一个 $M$ 为投射 $kG$ 模，当且仅当 $\operatorname{Res}_P^G M$ 是投射 $kP$ 模。

**证明。** 自由 $kG$ 模限制后仍自由，因为由陪集分解 $kG$ 是自由左 $kP$ 模；限制亦保持直和项。反之，若限制模投射，它是自由 $kP$ 模的直和项，其诱导模仍为自由 $kG$ 模的直和项。由于 $[G:P]$ 可逆，$M$ 相对于 $P$ 投射，且由第一节可识别为该诱导模的直和项，故 $M$ 投射。

对 $H=\{1\}$，相对投射性恰是通常的投射性，因为从平凡子群诱导得到的恰为自由群代数模。下一章将利用其他 $p$ 子群刻画非投射的不可分解表示。

## 习题

<div data-mb-exercise="ch46-ex01">

若 $K\le H\le G$，用左陪集代表证明 $\operatorname{Tr}_K^G=\operatorname{Tr}_H^G\operatorname{Tr}_K^H$。说明相对于 $K$ 投射蕴含相对于 $H$ 投射。

</div>

<div data-mb-exercise="ch46-ex02">

若 $M\ne0$ 且 $G$ 在 $M$ 上作用平凡，判定它何时相对于 $H$ 投射，并说明在特征 $p$ 时维数是 $p$ 的倍数也未必能保证相对投射性。

</div>

<div data-mb-exercise="ch46-ex03">

取左正则模 $kG$，令 $f$ 为投影到群单位元对应的基向量张成的直线的向量空间映射。直接计算 $\operatorname{Tr}_{\{1\}}^G(f)$，不使用群阶的逆元。

</div>

<div data-mb-exercise="ch46-ex04">

证明传递置换模 $k[G/H]$ 相对于 $H$ 投射。若 $[G:H]=0$ 于 $k$，证明其中由所有陪集基向量之和张成的常值子模不是 $G$-模直和项。

</div>

<div data-mb-exercise="ch46-ex05">

设 $G=S_3,k=\mathbb F_2,H=\langle(12)\rangle$。对任意 $M$，构造 $\epsilon_M$ 的一个显式的等变截面。同时说明任一奇数维的 $M$ 都不可能是投射 $kG$ 模。

</div>

[查看本章题解](SOLUTIONS.md#第四十六章)
