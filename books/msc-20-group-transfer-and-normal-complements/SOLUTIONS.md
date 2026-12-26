# 习题解答

## 第一章

<div data-mb-solution="answer-transfer-01-reflection-subgroup" data-mb-for="transfer-01-reflection-subgroup">

**1.1。** 右乘 $r$ 使指标 $i$ 变为 $i+1$（模 $4$），是一个长度为四的循环，所以 $V_{D_8,H}(r)=r^4=e$。由 $r^i s=s r^{-i}$，右乘 $s$ 使指标 $i$ 变为 $-i$，故固定 $0,2$，交换 $1,3$。两个固定陪集分别贡献 $s$ 和 $r^2sr^{-2}=s$，二循环贡献 $rs^2r^{-1}=e$。$H$ 阿贝尔，转移值为 $s^2=e$。

</div>

<div data-mb-solution="answer-transfer-01-abelian-power" data-mb-for="transfer-01-abelian-power">

**1.2。** $H$ 也阿贝尔，故可在群 $G$ 中直接相乘

$$
V_{G,H}(g)=\prod_i t_i g t_{\sigma_g(i)}^{-1}
=g^{[G:H]}\left(\prod_i t_i\right)
\left(\prod_i t_{\sigma_g(i)}\right)^{-1}
=g^{[G:H]}.
$$

左边是 $H$ 的元素，所以显示式的末项也在 $H$ 中。给定例子里指数为 $2$，转移在加法记号下送 $(a,b)$ 到 $(2a,0)$。核是所有 $a\in\{0,2\}$、$b\in\mathbb Z/2\mathbb Z$ 的有序对。

</div>

<div data-mb-solution="answer-transfer-01-rotation-normal" data-mb-for="transfer-01-rotation-normal">

**1.3。** $H=\langle r\rangle$ 正规，两个右陪集代表可取 $1,s$。右乘 $r$ 固定两个陪集，给出 $V_{D_8,H}(r)=r(srs^{-1})=rr^{-1}=e$。右乘 $s$ 则交换两个陪集，取代表 $1$ 为循环起点，循环贡献 $s^2=e$。所以转移在两个生成元上都为单位值。

</div>

<div data-mb-solution="answer-transfer-01-cyclic-tower" data-mb-for="transfer-01-cyclic-tower">

**1.4。** 三个指数分别为 $[G:H]=2$、$[H:K]=3$ 和 $[G:K]=6$。用题 1.2，三条转移为

$$
V_{G,H}(z^a)=z^{2a},\qquad
V_{H,K}((z^2)^b)=z^{6b},\qquad
V_{G,K}(z^a)=z^{6a}.
$$

对 $z^5$，第一步给 $z^{10}=(z^2)^5$，第二步给 $z^{30}=z^6$。直接转移也给 $z^{30}=z^6$，因此相同。

</div>

<div data-mb-solution="answer-transfer-01-abelianized-inclusion" data-mb-for="transfer-01-abelianized-inclusion">

**1.5。** 包含同态把 $H$ 中的交换子送到 $G$ 中的交换子，所以在阿贝尔化上诱导 $\iota_{\mathrm{ab}}$。由定义，

$$
\iota_{\mathrm{ab}}(V_{G,H}(g))
=\prod_i [t_i]_G[g]_G[t_{\sigma_g(i)}]_G^{-1}.
$$

目标群阿贝尔，而排列 $\sigma_g$ 使分母的代表元恰遍历所有分子的代表元。它们两两可抵消，故只留下 $d=[G:H]$ 个 $[g]_G$。

</div>

## 第二章

<div data-mb-solution="answer-transfer-02-a4-complement" data-mb-for="transfer-02-a4-complement">

**2.1。** $P$ 的公共固定点恰为 $4$，所以正规化 $P$ 的置换必须固定 $4$。$A_4$ 中固定 $4$ 的元素是在另三个点上的偶置换，正好组成 $P$，故 $N_{A_4}(P)=P$。由定理 2.3，转移的核是唯一的正规 $3$ 补。恒等元及三个双换位组成四元 Klein 子群。两个不同双换位的积为剩下的双换位，每个又是自己的逆，且共轭保持双换位形状，所以该子群正规。它的阶为 $4$，故就是转移的核。

</div>

<div data-mb-solution="answer-transfer-02-odd-dihedral" data-mb-for="transfer-02-odd-dihedral">

**2.2。** $m$ 奇，所以 $P=\langle s\rangle$ 是 Sylow $2$ 子群。正规化它等价于固定 $s$ 的共轭。对任意 $j$，$r^j s r^{-j}=r^{2j}s$，而 $r^j s$ 对 $s$ 的共轭也等于这个值。它等于 $s$ 当且仅当 $m\mid 2j$，因 $m$ 奇而当且仅当 $m\mid j$。故 $N_{D_{2m}}(P)=P$，定理 2.3 适用。旋转子群 $\langle r\rangle$ 的阶为 $m$，且因指数为 $2$ 正规，是所求唯一正规 $2$ 补。

</div>

<div data-mb-solution="answer-transfer-02-minimal-prime" data-mb-for="transfer-02-minimal-prime">

**2.3。** 设 $|P|=p^a$，令 $N=N_G(P)$、$C=C_G(P)$。共轭给出 $N\to\operatorname{Aut}(P)$ 的同态，核为 $C$，故 $[N:C]$ 整除 $|\operatorname{Aut}(P)|$。循环群 $C_{p^a}$ 的自同构把生成元送到任一生成元，数量是 $p^a-p^{a-1}=p^{a-1}(p-1)$。同时 $P\leq C$，所以 $[N:C]\mid[N:P]$，与 $p$ 互素，因而整除 $p-1$。若 $[N:C]>1$，它的一个素因子小于 $p$，却也是 $|G|$ 的素因子，因为 $[N:C]$ 整除 $|N|$，矛盾。因此 $N=C$，这正给出 $P\leq Z(N)$，应用定理 2.3 即得结论。

</div>

<div data-mb-solution="answer-transfer-02-converse-abelian" data-mb-for="transfer-02-converse-abelian">

**2.4。** 因 $p\nmid |K|$，$P\cap K=\{e\}$，且 $|G/K|=|P|$，故商映射限制到 $P$ 给出 $P\cong G/K$。目标因此阿贝尔。若 $n\in N_G(P)$、$u\in P$，则 $n u n^{-1}u^{-1}$ 落在 $P$ 内，而它在阿贝尔商 $G/K$ 中的像是单位元，所以也落在 $K$ 内。由 $P\cap K=\{e\}$ 得 $n$ 与 $u$ 交换。故 $P\leq Z(N_G(P))$。结合定理 2.3，在 $P$ 阿贝尔的假设下，这正是存在正规 $p$ 补的充要条件。

</div>

<div data-mb-solution="answer-transfer-02-a4-focal" data-mb-for="transfer-02-a4-focal">

**2.5。** 令 $u=(12)(34)$、$v=(14)(23)$、$w=(13)(24)$，则 $P=\{e,u,v,w\}$，且任两个不同的非单位元素的积是第三个。$P$ 正规，所以 $N_{A_4}(P)=A_4$。$c=(123)$ 的共轭把 $u$ 送到 $v$、把 $v$ 送到 $w$。因此 $cuc^{-1}u^{-1}=vu=w$，$cvc^{-1}v^{-1}=wv=u$。这两项生成 $P$，故 $[P,N_{A_4}(P)]=P$。

由定理 2.2，$P\subseteq A_4'$。又 $A_4/P$ 是三阶循环群，故 $A_4'\subseteq P$，于是 $A_4'=P$，$A_4{}_{\mathrm{ab}}\cong C_3$。因为正规化子对阿贝尔群 $P$ 的作用非平凡，题 2.4 的必要条件不成立，故没有正规 $2$ 补。

</div>
