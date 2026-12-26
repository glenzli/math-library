# 第一章　从右陪集的循环提取群同态

群元素右乘以后会置换一批右陪集。若同时记下每个陪集里的代表元，右乘还会留下一个子群元素作为修正。单个修正会随代表元的选择改变，但把修正投进子群的阿贝尔化再相乘，选择造成的因子恰好互相抵消。这个乘积还可以按陪集排列的循环计算，为下一章从 Sylow 子群读出群的正规补作准备。

## 1.1　右乘记录了什么

设 $G$ 为有限群，$H\leq G$，记右陪集集为 $H\backslash G=\{Ht:t\in G\}$。选代表元 $t_1,\ldots,t_d$，其中 $d=[G:H]$。对 $g\in G$，定义排列 $\sigma_g$ 及 $h_i(g)\in H$ 满足

$$
Ht_i g=Ht_{\sigma_g(i)},\qquad
t_i g=h_i(g)t_{\sigma_g(i)}.
$$

前式是右作用，后式定义修正 $h_i(g)=t_i g t_{\sigma_g(i)}^{-1}$。例如先右乘 $g$ 再右乘 $k$，所得陪集的指标是 $\sigma_k(\sigma_g(i))$。用 $[a]_H$ 记 $a\in H$ 在阿贝尔化 $H_{\mathrm{ab}}=H/[H,H]$ 中的像，其中 $[H,H]$ 是由交换子生成的子群。

**定理 1.1（群转移同态）。** 公式

$$
V_{G,H}(g)=\prod_{i=1}^d [h_i(g)]_H
$$

定义群同态 $G\to H_{\mathrm{ab}}$，与代表元选择和编号无关。称它为从 $G$ 到 $H$ 的**转移**（Verlagerung）。它唯一经 $G_{\mathrm{ab}}$ 因子化。

**证明。** 在 $t_i(gk)$ 中先计算 $t_i g$，再计算 $t_{\sigma_g(i)}k$，得到

$$
h_i(gk)=h_i(g)h_{\sigma_g(i)}(k).
$$

投到 $H_{\mathrm{ab}}$ 后可把两组因子分别集中，又因 $\sigma_g$ 是排列，第二组乘积恰为 $V_{G,H}(k)$。故 $V_{G,H}(gk)=V_{G,H}(g)V_{G,H}(k)$。

换代表元而保持编号时，有 $t'_i=a_i t_i$，其中 $a_i\in H$。同一排列下的修正变为 $h'_i(g)=a_i h_i(g)a_{\sigma_g(i)}^{-1}$。投到阿贝尔化后，全部 $[a_i]_H$ 与 $[a_{\sigma_g(i)}^{-1}]_H$ 抵消，故结果不变。重编号也只重排交换的因子。最后，因为像群阿贝尔，$G$ 的每个交换子都落在核中，遂唯一经满射 $G\to G_{\mathrm{ab}}$ 因子化。$\square$

## 1.2　一个循环只留下一个因子

**命题 1.2（循环乘积公式）。** 固定 $g\in G$。对 $\sigma_g$ 的每个循环 $C$ 选其中一个起点 $i_C$，记其长度为 $\ell_C$。则 $t_{i_C}g^{\ell_C}t_{i_C}^{-1}\in H$，且

$$
V_{G,H}(g)=\prod_C [t_{i_C}g^{\ell_C}t_{i_C}^{-1}]_H .
$$

**证明。** 若某循环依次经过 $i_0,i_1,\ldots,i_{\ell-1}$ 再回到 $i_0$，按这个顺序乘它的修正项，得

$$
\begin{aligned}
h_{i_0}(g)h_{i_1}(g)\cdots h_{i_{\ell-1}}(g)
&=(t_{i_0}gt_{i_1}^{-1})(t_{i_1}gt_{i_2}^{-1})\cdots
(t_{i_{\ell-1}}gt_{i_0}^{-1})\\
&=t_{i_0}g^\ell t_{i_0}^{-1}.
\end{aligned}
$$

因为左边在 $H$，右边也在 $H$。总乘积在阿贝尔化中可按循环重排，代入各循环的这条公式即得结论。$\square$

当 $H$ 正规且 $g\in H$ 时，$g$ 固定每个右陪集。所以限制到 $H$ 的公式是 $V_{G,H}(g)=\prod_i[t_i g t_i^{-1}]_H$。这时每个贡献来自一个长度为一的循环，所记录的是各个共轭。

**例 1.3（一个整循环）。** 设 $G=\langle z\rangle$ 有阶 $12$，$H=\langle z^3\rangle$。右乘 $z$ 使三个陪集 $H,Hz,Hz^2$ 轮换为一个长度为 $3$ 的循环。以 $1$ 为起点的代表，得 $V_{G,H}(z)=z^3$。因为 $H$ 阿贝尔，这里可把转移的值直接记为 $H$ 中的元素。因此对任意整数 $j$，$V_{G,H}(z^j)=z^{3j}$。

## 1.3　经过中间子群可以怎样计算

**命题 1.4（转移的传递性）。** 若 $K\leq H\leq G$，令 $\overline{V}_{H,K}:H_{\mathrm{ab}}\to K_{\mathrm{ab}}$ 为 $V_{H,K}$ 经阿贝尔化所得的同态，则

$$
V_{G,K}=\overline{V}_{H,K}\circ V_{G,H}.
$$

**证明。** 设 $t_i$ 代表 $H\backslash G$，$s_j$ 代表 $K\backslash H$。则 $s_jt_i$ 代表 $K\backslash G$。任取 $x\in G$，先写为 $ht_i$（$h\in H$），再写 $h=ks_j$（$k\in K$），得存在性。若 $Ks_jt_i=Ks_{j'}t_{i'}$，包含到 $H$ 的右陪集后得到 $i=i'$，再在右边消去 $t_i$ 得 $j=j'$。

固定 $g\in G$。先写 $t_i g=h_i(g)t_{\sigma_g(i)}$，再把 $s_jh_i(g)$ 写成 $k_{ji}s_{j'}$，其中 $k_{ji}\in K$，$j'$ 是右乘 $h_i(g)$ 在 $K\backslash H$ 中送到的指标。于是

$$
s_jt_i g=k_{ji}s_{j'}t_{\sigma_g(i)}.
$$

所以 $k_{ji}$ 正是用该乘积代表系计算 $V_{G,K}(g)$ 的修正项。固定 $i$ 对 $j$ 相乘后得到 $V_{H,K}(h_i(g))$，再对 $i$ 相乘，就是 $\overline V_{H,K}(\prod_i[h_i(g)]_H)$。这给出所述等式。$\square$

转移因此可以在含非正规子群的链上分层算。下一章选择 Sylow 子群，并用正规化子控制循环公式里出现的共轭。

## 习题

<div data-mb-exercise="transfer-01-reflection-subgroup">

**1.1　旋转与反射的陪集循环。** 在正方形二面体群 $D_8=\langle r,s\rangle$ 中，$r$ 是四阶旋转，$s$ 是反射，且 $srs=r^{-1}$。取 $H=\langle s\rangle$，以 $1,r,r^2,r^3$ 为右陪集代表，求 $V_{D_8,H}(r)$ 和 $V_{D_8,H}(s)$。

</div>

<div data-mb-exercise="transfer-01-abelian-power">

**1.2　阿贝尔群内的转移。** 若 $G$ 阿贝尔，证明 $V_{G,H}(g)=g^{[G:H]}$，其中结果属于 $H$。对 $G=\mathbb Z/4\mathbb Z\times\mathbb Z/2\mathbb Z$、$H=(\mathbb Z/4\mathbb Z)\times\{0\}$，写出该映射与它的核。

</div>

<div data-mb-exercise="transfer-01-rotation-normal">

**1.3　转到整个旋转子群。** 在习题 1.1 的 $D_8$ 中改取 $H=\langle r\rangle$。用正规子群上的共轭乘积算 $V_{D_8,H}(r)$，再用陪集循环算 $V_{D_8,H}(s)$。

</div>

<div data-mb-exercise="transfer-01-cyclic-tower">

**1.4　两步还是一步。** 取二十四阶循环群 $G=\langle z\rangle$，令 $H=\langle z^2\rangle$、$K=\langle z^6\rangle$。算三条转移，并对 $z^5$ 验证命题 1.4。

</div>

<div data-mb-exercise="transfer-01-abelianized-inclusion">

**1.5　再送回原群的阿贝尔化。** 设 $\iota_{\mathrm{ab}}:H_{\mathrm{ab}}\to G_{\mathrm{ab}}$ 由包含同态诱导。证明对每个 $g\in G$ 都有 $\iota_{\mathrm{ab}}(V_{G,H}(g))=[g]_G^{[G:H]}$，并说明这个式子可以直接从代表元公式读出。

</div>
