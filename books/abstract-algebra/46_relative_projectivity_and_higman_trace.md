# 第四十六章　相对投射性：把一个子群同态的迹搬回全群

在模特征里，给全群平均往往会遇到群阶为零，不能像通常那样除掉平均的分母。但如果只跨过一个指数可逆的子群，仍有一部分平均可用。这里问一个更精确的问题：给定表示是不是某个诱导表示的一块直和项？把诱导模上的分裂映射分解成各个陪集坐标，就能看到判定这一问题的不是单个整数，而是子群端同态的相对迹。

全章设 $G$ 有限、$k$ 为域，表示都有限维，写 $\operatorname{Ind}_H^G N=kG\otimes_{kH}N$，$\operatorname{Res}_H^G M$ 为限制到 $H$ 的表示。

## 46.1 只需检查一个固定的诱导表示

称 $G$ 模 $M$ **相对于 $H$ 投射**，若它是某个 $\operatorname{Ind}_H^G N$ 的直和项。令

$$
 \epsilon_M:kG\otimes_{kH}\operatorname{Res}_H^G M\longrightarrow M,
 \qquad g\otimes m\longmapsto gm.
$$

**命题。** $M$ 相对于 $H$ 投射，当且仅当 $\epsilon_M$ 有 $G$ 线性截面。

**证明。** 有截面自然使 $M$ 成为诱导模的直和项。反过来先看诱导模 $B=kG\otimes_{kH} N$ 本身。它有截面

$$
 s_B:g\otimes n\longmapsto g\otimes(1\otimes n).
$$

因为若 $h\in H$，外层的 $gh$ 可搬到内层，得到 $g\otimes(h\otimes n)=g\otimes(1\otimes hn)$，故公式满足张量关系，且与 $G$ 作用相容；再接 $\epsilon_B$ 是恒等。若 $M$ 是 $B$ 的直和项，先把 $M$ 嵌入 $B$，再接这个截面，最后在内层作用投影 $B\to M$，得到所需截面。

## 46.2 每份陪集坐标是第一份搬过去的

对 $f\in\operatorname{End}_{kH}(M)$ 定义

$$
 \operatorname{Tr}_H^G(f)=\sum_{gH\in G/H}gfg^{-1}
    \in\operatorname{End}_{kG}(M).
$$

这里 $gfg^{-1}$ 指 $m\mapsto gf(g^{-1}m)$。因 $f$ 可与 $H$ 的作用交换，换左陪集代表不改变项；全群共轭只置换这些项。

**定理（Higman 相对迹判据）。** $M$ 相对于 $H$ 投射，当且仅当 $\operatorname{id}_M$ 属于 $\operatorname{Tr}_H^G$ 的像。

**证明。** 沿 $G/H$ 将目标诱导模写成各个 $g\otimes M$ 的向量空间直和。对 $H$ 线性 $f$，令

$$
 S_f(m)=\sum_{gH\in G/H}g\otimes f(g^{-1}m).
$$

换代表 $g$ 为 $gh$ 时，$gh\otimes f(h^{-1}g^{-1}m)=g\otimes f(g^{-1}m)$，故良定义。$G$ 左乘只换陪集代表，从而 $S_f$ 是 $G$ 线性的。若 $S$ 是任一 $G$ 线性映射到该诱导模，取 $1\otimes M$ 坐标得 $f$，它与 $H$ 的作用交换，因为 $H$ 保持这一陪集且不能把别的陪集移入。再将 $m$ 换成 $g^{-1}m$，利用 $S$ 的等变性，从单位陪集坐标取回 $S(m)$ 的 $gH$ 坐标得 $f(g^{-1}m)$。所以任一 $S$ 都是 $S_f$。最后 $\epsilon_M S_f=\operatorname{Tr}_H^G(f)$，故截面存在恰等于恒等映射是相对迹。

## 46.3 两种无需找矩阵的判法

若 $[G:H]$ 在 $k$ 中可逆，取 $f=[G:H]^{-1}\operatorname{id}_M$ 即知每个 $M$ 都相对于 $H$ 投射。相反，若 $[G:H]=0$ 于 $k$ 且 $\dim_kM$ 在 $k$ 中不为零，则 $M$ 不能相对于 $H$ 投射：对相对迹取普通矩阵迹，得到 $[G:H]\operatorname{tr}_k(f)=0$，但 $\operatorname{tr}_k(\operatorname{id}_M)=\dim_kM$。后者是阻碍，不是对所有维数的充分判据。

**推论（Sylow 检测）。** 若 $\operatorname{char}k=p>0$ 且 $P$ 是 Sylow $p$ 子群，则一个 $M$ 是投射 $kG$ 模，当且仅当 $\operatorname{Res}_P^G M$ 是投射 $kP$ 模。

**证明。** 限制自由 $kG$ 模仍自由，因为按陪集分解 $kG$ 是自由左 $kP$ 模；限制也保留直和因子。反向若限制模投射，它是自由 $kP$ 模的直和项，诱导后仍是自由 $kG$ 模的直和项。由于 $[G:P]$ 可逆，$M$ 相对于 $P$ 投射，且由第一节可从这个诱导模里分出来，故 $M$ 投射。

对 $H=\{1\}$，相对投射性恰是通常的投射性，因为从平凡子群诱导只给自由群代数模。下一章将利用较大的 $p$ 子群刻画非投射的不可分解表示。

## 习题

<div data-mb-exercise="ch46-ex01">

若 $K\le H\le G$，用左陪集代表写出 $\operatorname{Tr}_K^G=\operatorname{Tr}_H^G\operatorname{Tr}_K^H$。说明相对于 $K$ 投射一定推出相对于 $H$ 投射。

</div>

<div data-mb-exercise="ch46-ex02">

若 $M\ne0$ 且 $G$ 在 $M$ 上作用平凡，判定它何时相对于 $H$ 投射。说明在特征 $p$ 时维数是 $p$ 的倍数也可能完全帮不上忙。

</div>

<div data-mb-exercise="ch46-ex03">

取左正规表示 $kG$，令 $f$ 为投影到群单位对应的基线的向量空间映射。直接算 $\operatorname{Tr}_{\{1\}}^G(f)$，不对群阶做除法。

</div>

<div data-mb-exercise="ch46-ex04">

为什么传递置换模 $k[G/H]$ 相对于 $H$ 投射？若 $[G:H]=0$ 于 $k$，证明其中由所有陪集基向量之和张成的常值子模并不是 $G$ 直和项。

</div>

<div data-mb-exercise="ch46-ex05">

设 $G=S_3,k=\mathbb F_2,H=\langle(12)\rangle$。对任意 $M$，给出 $\epsilon_M$ 的一个显式截面。同时说明任何奇数维的 $M$ 都不可能是投射 $kG$ 模。

</div>

[查看本章题解](SOLUTIONS.md#第四十六章)
