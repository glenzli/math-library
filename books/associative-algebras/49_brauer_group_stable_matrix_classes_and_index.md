# 第四十九章　Brauer 群：去掉矩阵外壳以后，中心单代数还剩什么

矩阵代数 $M_2(k)$ 和 $M_3(k)$ 维数不同，却都只是用矩阵单位放大同一个底域。更一般的中心单代数也有这样的外壳，只是矩阵条目可能来自真正的除代数。若忽略外壳，张量积会给出一个交换群，而不是只有半群：对任一代数，把它与自己的反代数相张，整个扭曲会消成一个全矩阵代数。本章把这些说法分别落实到稳定同构、唯一除代表与分裂下的标量扩张。

## 49.1 用矩阵放大作比较

固定域 $k$，所有代数均有限维、含幺且中心单。称 $A,B$ **Brauer 等价**，若存在正整数 $r,s$ 使

$$
 M_r(A)\simeq M_s(B)
$$

作为 $k$-代数同构。这是等价关系。例如若 $M_r(A)\simeq M_s(B)$ 且 $M_u(B)\simeq M_v(C)$，两式分别再取 $u$、$s$ 阶矩阵，即得 $M_{ur}(A)\simeq M_{sv}(C)$。

由矩阵块结论，$A\simeq M_m(D)$，其中 $D$ 是一个中心为 $k$ 的有限维除代数。中心仍为 $k$ 是因为矩阵代数的中心正是中心除元作标量矩阵。$D$ 在同构意义下唯一。具体来说，$M_m(D)$ 的简单左模是列向量 $D^m$，其所有与左矩阵作用交换的算子对应右乘某个除元，于是端同态环为 $D^{\mathrm{op}}$；取反代数即可恢复 $D$。矩阵放大不改变这个除代数。

**命题（唯一除代表）。** $A,B$ Brauer 等价，当且仅当它们的除代数部分同构。每个等价类包含唯一一个除代数代表（按同构计）。

**证明。** 若矩阵放大后同构，比较唯一简单左模的端同态环即可得到相同除部分。反过来，若 $A=M_m(D),B=M_n(D)$ 同用一个除部分，则 $M_n(A)\simeq M_{nm}(D)\simeq M_m(B)$，故等价。取 $m=1$ 即给类中除代表。

## 49.2 为什么张量积真的给出群

**定理（Brauer 群）。** 等价类集合在

$$
 [A]\,[B]=[A\otimes_k B]
$$

下构成交换群 $\operatorname{Br}(k)$，单位为 $[k]$，而 $[A]^{-1}=[A^{\mathrm{op}}]$。

**证明。** [第四十七章](47_central_simple_envelopes_and_scalar_extension.md)给中心单代数的张量积仍中心单。矩阵放大与张量积相容：

$$
 M_r(A)\otimes M_s(B)\simeq M_{rs}(A\otimes B),
$$

因为矩阵单位的张量放到乘积指标下正好是矩阵单位，系数放在 $A\otimes B$ 中。故换等价代表不影响积。张量的重括号和交换给结合与交换法则，$A\otimes k$ 给单位。最后，包络算子判据给

$$
 A\otimes A^{\mathrm{op}}\simeq\operatorname{End}_k(A)
 \simeq M_{\dim_k A}(k),
$$

其 Brauer 类为单位，所以反代数给逆类。

“$A$ 与反代数张量后分裂”不是说 $A$ 本身与反代数同构；后者只在某些类上成立。这里证明的总是逆元关系。

## 49.3 次数、指数与分裂并不是一回事

若 $A$ 的除代表是 $D$，定义 $\operatorname{ind}(A)=\deg(D)=\sqrt{\dim_k D}$，称为指数。次数 $\deg(A)=\sqrt{\dim_k A}$ 依赖矩阵外壳；当 $A=M_m(D)$ 时，

$$
 \deg(A)=m\,\operatorname{ind}(A).
$$

指数却只依赖 Brauer 类，整除次数。称 $A$ 在 $k$ 上**分裂**，若 $A$ 是 $k$ 上的一个全矩阵代数；等价地，$[A]=[k]$，或 $\operatorname{ind}(A)=1$。对一个域扩张 $K/k$，若 $A_K$ 在 $K$ 上分裂，则称 $K$ 分裂 $A$。

**命题（标量扩张的群映射）。** 标量扩张给出群同态 $\operatorname{Br}(k)\to\operatorname{Br}(K)$，$[A]\mapsto[A_K]$。

**证明。** 扩张后仍中心单，且 $M_r(A)_K\simeq M_r(A_K)$，所以矩阵等价保持。又 $(A\otimes_k B)_K\simeq A_K\otimes_K B_K$，给乘法相容。单位也被送为单位，因此是同态。$K$ 分裂 $A$ 恰当且仅当原类在这张映射下变成单位。

例如 $\mathbb H$ 在实数域上的次数与指数都是二；$M_3(\mathbb H)$ 次数六、指数二，同一个 Brauer 类。转到复数域，两者都分裂，虽仍有不同次数。下一章会证明有限分裂域的次数对指数有一个直接整除约束。

## 习题

<div data-mb-exercise="ch49-ex01">

给出 $M_2(k)$ 与 $M_3(k)$ Brauer 等价的具体矩阵放大。说明为什么不能因此把二者当成同构的 $k$-代数。

</div>

<div data-mb-exercise="ch49-ex02">

若 $A=M_2(D),B=M_4(D)$，且 $D$ 为次数三的中心除代数，分别求 $A,B$ 的次数、指数与维数。比较两者的 Brauer 类。

</div>

<div data-mb-exercise="ch49-ex03">

证明同一个扩张 $K$ 同时分裂 $A$、$B$ 时，也分裂 $A\otimes B$ 和 $A^{\mathrm{op}}$。再解释若它分裂 $A\otimes B$，为何不一定分裂 $A$。

</div>

<div data-mb-exercise="ch49-ex04">

利用四元数共轭给 $\mathbb H\simeq\mathbb H^{\mathrm{op}}$ 的实代数同构，求 $\mathbb H\otimes_{\mathbb R}\mathbb H$ 的矩阵形式及指数。

</div>

<div data-mb-exercise="ch49-ex05">

证明对任何域 $k$ 及其代数闭包 $\bar k$，$\operatorname{Br}(\bar k)$ 是平凡群。说明这为什么不代表原群 $\operatorname{Br}(k)$ 也平凡。

</div>

[查看本章题解](SOLUTIONS.md#第四十九章)
