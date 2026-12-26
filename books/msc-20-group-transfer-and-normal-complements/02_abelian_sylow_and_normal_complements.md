# 第二章　什么时候转移的核是正规补

要把转移用在 Sylow 子群 $P$ 上，可以先把输入也限制在 $P$，再逐个计算右陪集循环。一个长度为 $\ell$ 的循环给出 $u^\ell$ 的某个共轭，但这个共轭未必由 $P$ 内的元素实现。若 $P$ 阿贝尔，我们可以在合适的中心化子中重排两个 Sylow 子群，把这次共轭移交给正规化子。这样就能确定转移保留了多少 $p$ 部分。

## 2.1　在中心化子中比较两个 Sylow 子群

本章设 $G$ 为有限群，素数 $p$ 整除 $|G|$，$P$ 是 Sylow $p$ 子群。写 $G'=[G,G]$，$N_G(P)=\{g:gPg^{-1}=P\}$。对任意 $U\leq G$，$C_G(U)$ 是逐个元素与 $U$ 交换的子群。

**引理 2.1（阿贝尔 Sylow 子群中的共轭）。** 假定 $P$ 阿贝尔。设 $U,V\leq P$，且 $gVg^{-1}=U$。存在 $n\in N_G(P)$，使

$$
n v n^{-1}=g v g^{-1}\qquad(v\in V).
$$

特别地，$P$ 中两个在 $G$ 里共轭的元素也能由正规化 $P$ 的元素共轭。

**证明。** 因 $U\leq P$ 且 $P$ 阿贝尔，$P\leq C_G(U)$。同样，$U\leq gPg^{-1}$ 且 $gPg^{-1}$ 阿贝尔，故 $gPg^{-1}\leq C_G(U)$。二者都是 $C_G(U)$ 的 Sylow $p$ 子群，因为它们的阶已经是 $G$ 中 $p$ 子群的最大可能值。由 Sylow 共轭定理，存在 $c\in C_G(U)$ 使 $c(gPg^{-1})c^{-1}=P$。令 $n=cg$，则 $n\in N_G(P)$。对 $v\in V$，$gvg^{-1}\in U$，与 $c$ 交换，所以 $n v n^{-1}=gvg^{-1}$。对单个元素，取其生成的循环子群即可。$\square$

## 2.2　转移在什么商上成为幂映射

继续设 $P$ 阿贝尔，定义

$$
D=[P,N_G(P)]=
\big\langle n u n^{-1}u^{-1}:u\in P,\ n\in N_G(P)\big\rangle .
$$

每个生成元都在 $P$ 内，所以 $D$ 是阿贝尔群 $P$ 的正规子群。在商 $P/D$ 中，$u$ 与其正规化子共轭有同一个像。令 $\tau:G\to P/D$ 为[第一章](01_transfer_from_right_cosets.md)的转移 $V_{G,P}:G\to P$ 再接商映射的复合。

**定理 2.2（阿贝尔 Sylow 子群与交换子群的交）。** 当 $P$ 阿贝尔时，令 $d=[G:P]$，则

$$
\tau(u)=(uD)^d\quad(u\in P),\qquad P\cap G'=D.
$$

$P/D$ 还与 $G_{\mathrm{ab}}$ 的 Sylow $p$ 子群同构。

**证明。** 固定 $u\in P$，分别看它右乘作用在 $P\backslash G$ 上的各循环。对一个长度为 $\ell$ 的循环，设起点陪集的代表为 $t$。命题 1.2 给出的贡献是 $t u^\ell t^{-1}\in P$。它与 $u^\ell\in P$ 在 $G$ 中共轭。由引理 2.1，也能由 $N_G(P)$ 中的元素作这一共轭，因而在 $P/D$ 中同像。把各循环贡献相乘，所有长度之和恰为 $d$，得到 $\tau(u)=(uD)^d$。

$d$ 与 $p$ 互素，而 $|P|$ 是 $p$ 的幂。选整数 $a$ 使 $ad\equiv 1\bmod |P|$。$P/D$ 每个元素的阶都整除 $|P|$，所以取 $a$ 次幂是取 $d$ 次幂的逆。由于 $P/D$ 阿贝尔，取幂是群同态，故这里是自同构。这证明 $\tau$ 限制到 $P$ 时满到 $P/D$，而其核正是 $D$。

$D$ 的每个生成元是 $G$ 中的交换子，故 $D\subseteq P\cap G'$。$\tau$ 的目标阿贝尔，故 $G'\subseteq\ker\tau$，于是 $P\cap G'\subseteq \ker(\tau|_P)=D$。最后，$P$ 在 $G_{\mathrm{ab}}$ 中的像为 $PG'/G'$，其核为 $P\cap G'=D$。这个像是 $p$ 子群，且它在 $G_{\mathrm{ab}}$ 中的指数 $[G:PG']$ 整除 $[G:P]$，所以是 Sylow $p$ 子群。$\square$

## 2.3　让正规化子作用平凡

称 $G$ 的正规子群 $K$ 为**正规 $p$ 补**，如果 $p\nmid |K|$ 且 $[G:K]$ 是 $p$ 的幂。这样的 $K$ 阶必等于 $[G:P]$。

**定理 2.3（Burnside 正规 $p$ 补定理）。** 若 $P\leq Z(N_G(P))$，其中 $Z$ 表示中心，则 $K=\ker V_{G,P}$ 是 $G$ 的正规 $p$ 补。它是唯一的正规 $p$ 补，且 $G=K P$、$K\cap P=\{e\}$。

**证明。** 条件 $P\leq Z(N_G(P))$ 使 $P$ 阿贝尔，同时使 $D=\{e\}$。于是定理 2.2 的 $\tau$ 正是 $V_{G,P}:G\to P$，它在 $P$ 上为自同构，故满到 $P$。因此其核 $K$ 正规，且 $[G:K]=|P|$、$|K|=[G:P]$ 与 $p$ 互素。该限制的单射性给出 $K\cap P=\{e\}$。任取 $g\in G$，选 $u\in P$ 使 $V_{G,P}(u)=V_{G,P}(g)$，则 $gu^{-1}\in K$，所以 $G=KP$。

若 $K'$ 是另一个正规 $p$ 补，$K'$ 在 $G/K$ 中的像既是 $p$ 群的子群，阶又整除 $|K'|$，因而平凡。于是 $K'\subseteq K$。两者阶相同，所以 $K'$ 等于 $K$。$\square$

**例 2.4（$S_3$ 的两个素数）。** 当 $p=2$，取 $P=\langle(12)\rangle$。正规化子在二阶群上的自同构只能是恒等，所以 $P\leq Z(N_G(P))$。转移的核阶为 $3$，因此是 $A_3$。当 $p=3$，取 $P=\langle(123)\rangle$。此时 $P$ 正规，一个换位把 $(123)$ 共轭到其逆。因此 $D=P$，正规化子条件不成立。$S_3$ 没有正规 $3$ 补，因为一个阶为 $2$ 的正规子群若含一条换位，就必须含所有与它共轭的三条换位。

## 习题

<div data-mb-exercise="transfer-02-a4-complement">

**2.1　$A_4$ 的正规 $3$ 补。** 取 $P=\langle(123)\rangle\leq A_4$，用生成元在 $\{1,2,3,4\}$ 上的固定点说明 $N_{A_4}(P)=P$。再求转移的核。

</div>

<div data-mb-exercise="transfer-02-odd-dihedral">

**2.2　奇数边正多边形的反射。** 对奇数 $m\geq3$，在阶为 $2m$ 的二面体群 $D_{2m}$ 中，令 $r$ 为阶 $m$ 的旋转，$s$ 为反射，满足 $srs=r^{-1}$。求 $\langle s\rangle$ 的正规化子和唯一的正规 $2$ 补。

</div>

<div data-mb-exercise="transfer-02-minimal-prime">

**2.3　最小素数处的循环 Sylow。** 设 $p$ 是 $|G|$ 的最小素因子，且 $P$ 循环。证明 $N_G(P)$ 在 $P$ 上的共轭作用平凡，推出 $G$ 有正规 $p$ 补。

</div>

<div data-mb-exercise="transfer-02-converse-abelian">

**2.4　阿贝尔 Sylow 下的反向。** 设 $P$ 阿贝尔且 $G$ 有正规 $p$ 补 $K$。用商 $G/K$ 证明 $P\leq Z(N_G(P))$。由此写出阿贝尔 Sylow 情形下正规 $p$ 补存在的充要条件。

</div>

<div data-mb-exercise="transfer-02-a4-focal">

**2.5　$A_4$ 的 Sylow $2$ 子群在阿贝尔化里剩下什么。** 令 $P$ 是 $A_4$ 的四元 Klein 子群。用一个三循环对 $P$ 的共轭来求 $[P,N_{A_4}(P)]$，继而求 $A_4'$ 与 $A_4{}_{\mathrm{ab}}$，并判断正规 $2$ 补是否存在。

</div>
