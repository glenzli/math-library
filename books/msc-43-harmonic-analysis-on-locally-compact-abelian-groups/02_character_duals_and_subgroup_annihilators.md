# 第二章　平移可以被哪些频率辨认

函数 $t\mapsto e^{2\pi i at}$ 的自变量平移 $s$ 后，整条函数只多乘一个相位 $e^{2\pi i as}$。在有些群上，每个实数 $a$ 都给出一种频率。在圆周上折回一圈以后，频率必须是整数。若在圆周上进一步把若干点并到一起，又只有一部分整数频率能留下。本章用特征标和零化子把这些限制写成同一个判据。

## 2.1 特征标和对偶群

记 $\mathbb S^1=\{z\in\mathbb C:|z|=1\}$，以乘法为群运算，写 $e(u)=\exp(2\pi i u)$。$G$ 的**特征标**是连续群同态 $\chi:G\to\mathbb S^1$。所有特征标在逐点乘法下构成群 $\widehat G$，称为**对偶群**。它的单位元是恒等于 $1$ 的函数，逆元为 $\overline\chi$。在 $\widehat G$ 上用紧开拓扑，在本情形即紧集上一致收敛的拓扑。具体地，$\chi$ 的基本邻域可用有限个条件

$$
\sup_{x\in K}|\psi(x)-\chi(x)|<\varepsilon
$$

给出，其中 $K\subseteq G$ 紧，$\varepsilon>0$。取紧集的并和误差的最小值，便得到一个同时满足原来多个条件的较小邻域。因为模为一，两个乘积的差至多是两个因子差的和，这一拓扑下乘法连续。共轭保持同一距离，故取逆也连续。

<a id="elementary-character-duals"></a>

## 2.2 直线、整数与圆周各有怎样的频率

**定理 2.1（基本对偶群）。** 以下同构既是群同构也是同胚。

1. $\widehat{\mathbb R}\simeq\mathbb R$，用 $a\mapsto(t\mapsto e(at))$。
2. $\widehat{\mathbb Z}\simeq\mathbb T$，用 $[a]\mapsto(k\mapsto e(ak))$。
3. $\widehat{\mathbb T}\simeq\mathbb Z$，用 $n\mapsto([t]\mapsto e(nt))$。

**证明。** 先设 $\chi$ 是 $\mathbb R$ 的特征标。由 $\chi$ 在零点连续与 $\chi(0)=1$，可取 $\delta>0$，使 $\chi(t)$ 对 $|t|\leq\delta$ 落在 $e((-1/8,1/8))$，从而唯一地写作 $e(h(t))$，其中 $h$ 连续且 $|h(t)|<1/8$。若 $t,u,t+u$ 都在 $[-\delta,\delta]$ 内，则 $h(t+u)-h(t)-h(u)$ 是绝对值小于 $3/8$ 的整数，故为零。

固定 $0<t_0<\delta$。先把 $t_0$ 等分，再对小步长连续使用局部可加性，可得 $h((p/q)t_0)=(p/q)h(t_0)$ 对所有 $q\geq1$、$p\in\mathbb Z$ 且 $|(p/q)t_0|\leq\delta$ 成立。负步长用 $h(-v)=-h(v)$。由连续性，$h(t)=at$ 在这个区间上成立，其中 $a=h(t_0)/t_0$。对任意 $t\in\mathbb R$，选足够大的整数 $N$ 使 $|t/N|\leq\delta$，同态性质给出 $\chi(t)=\chi(t/N)^N=e(at)$。若两个频率不同，取其频率差的倒数的一半作为自变量便能区分，故 $a$ 唯一。

映射 $a\mapsto\chi_a$ 连续，因为紧集上 $|e(at)-e(bt)|\leq 2\pi|t||a-b|$。反过来，只要 $\sup_{|t|\leq1}|\chi_a(t)-1|<2$，便有 $|a|<1/2$，否则可取 $t=1/(2|a|)$ 使距离恰为 $2$。此时在 $t=1$ 的距离是 $2|\sin(\pi a)|$，它在 $|a|\in[0,1/2)$ 上随 $|a|$ 严格增加，所以一个足够小的紧开邻域可把 $a$ 限在任意给定的零邻域。取平移得到逆映射在各处连续。

整数群的特征标只由 $\chi(1)\in\mathbb S^1$ 决定，任意这一取值都能延拓为 $k\mapsto\chi(1)^k$。紧子集有限，有限个幂关于 $\chi(1)$ 连续，反向只需在紧集 $\{1\}$ 上评价，所以是同胚。用圆周到 $\mathbb S^1$ 的同胚 $[a]\mapsto e(a)$ 即得第二条。

圆周上的特征标拉回到直线后等于某个 $t\mapsto e(at)$。周期一要求 $e(a)=1$，即 $a$ 为整数，反过来整数频率显然良定义。两个不同整数频率的差在整个圆周上的上确界为 $2$，因为它们的比值是非平凡的整数频率，可取到 $-1$。所以 $\widehat{\mathbb T}$ 是离散群。$\square$

**命题 2.2（有限直积）。** 对两个群，$\widehat{G_1\times G_2}\simeq\widehat{G_1}\times\widehat{G_2}$。具体对应把 $(\chi_1,\chi_2)$ 送到 $(x,y)\mapsto\chi_1(x)\chi_2(y)$。

**证明。** 将任意特征标限制到 $G_1\times\{0\}$ 与 $\{0\}\times G_2$，同态性质给出所示乘积分解和唯一性。两种限制连续，因为紧集与另一因子的单位元组成的乘积仍紧。正向连续是因为乘积的紧子集投影到两因子仍紧，在该集合上用两因子的误差和控制乘积误差即可。$\square$

因此圆柱群 $G=\mathbb R\times\mathbb T$ 上的频率可写为 $(a,n)\in\mathbb R\times\mathbb Z$，相位为 $e(ax+nt)$。实方向频率可连续改变，圆方向一旦改变整数频率，至少在同一条完整圆周上会出现大小为二的相位差。

<a id="quotient-annihilator-duality"></a>

## 2.3 哪些频率能穿过商映射

对 $G$ 的子群 $H$，其**零化子**为

$$
H^\perp=\{\chi\in\widehat G:\chi(h)=1\text{ 对所有 }h\in H\}.
$$

这是对偶群的闭子群，因为逐点评价连续。特征标连续，所以 $H^\perp=(\overline H)^\perp$。例如有理数在实数中稠密，故若实频率在所有有理数上取相位一，就只能是零频率。

**定理 2.3（商群对偶）。** 若 $H$ 为闭子群，商映射 $\pi:G\to G/H$ 的拉回 $\chi\mapsto\chi\circ\pi$ 把 $\widehat{G/H}$ 同胚地同构到 $H^\perp$，后者取子空间拓扑。

**证明。** 商拓扑下 $\pi$ 开，因为 $\pi^{-1}(\pi(U))=U+H$ 对每个开集 $U$ 都开。开满射 $\pi\times\pi$ 是商映射，商上的加法复合它等于 $\pi$ 复合原群加法，故商上的加法连续。取负同样用 $\pi$ 为商映射可知连续。若 $x-y\notin H$，由闭性和减法连续性，可取同一个零邻域 $W$ 使 $x-y+W-W$ 与 $H$ 不交，则 $\pi(x+W)$ 与 $\pi(y+W)$ 不交，故商群 Hausdorff。开映射性质也使 $G$ 的可数基的像成为商的可数基。取每个点的紧邻域，推前仍是紧邻域，故商局部紧。

拉回显然在 $H$ 上为一，且由 $\pi$ 满射知它单射。若 $\psi\in H^\perp$，则 $\psi(x+h)=\psi(x)$，可逐陪集定义 $\chi(\pi(x))=\psi(x)$。它是群同态，且由商拓扑连续。拉回对紧开拓扑连续，因为 $\pi$ 把紧集映为紧集。

为证逆映射连续，取商中的紧集 $D$。对其中每一点选一个原像和该原像的相对紧开邻域，邻域的像构成 $D$ 的开覆盖。取有限子覆盖，并把这些原邻域的闭包并成紧集 $K$，便有 $D\subseteq\pi(K)$。沿 $D$ 的商上特征标差因此至多是拉回后沿 $K$ 的差；给定商上的紧开误差条件，便可在拉回端用相同误差控制。$\square$

例如，$H=\tfrac1m\mathbb Z/\mathbb Z\subseteq\mathbb T$ 时，整数频率 $n$ 在 $H$ 上恒等于一，当且仅当 $n$ 是 $m$ 的倍数。绕圈的函数 $[t]\mapsto e(t)$ 当 $m>1$ 时无法下降到这个商上，因为 $[0]$ 和 $[1/m]$ 在商中是同一点，却取两个不同相位。第三章会用同一判据描述有限商上可见的全部频率。

## 习题

<div data-mb-exercise="lca-02-cylinder-line">

**2.1　沿着圆柱上的螺线。** 对 $G=\mathbb R\times\mathbb T$ 和 $\beta\in\mathbb R$，设 $H=\{(x,[\beta x]):x\in\mathbb R\}$。证明 $H$ 是闭子群，并用第二节的坐标求 $H^\perp$。

</div>

<div data-mb-exercise="lca-02-finite-cyclic">

**2.2　有限循环群的所有相位。** 求离散群 $\mathbb Z/m\mathbb Z$（$m\geq1$）的全部特征标，证明其对偶群同构于它自身，并说明这个同构的拓扑性质。

</div>

<div data-mb-exercise="lca-02-lattice-annihilator">

**2.3　一条格子和一条稠密子群。** 对 $b>0$，在 $\widehat{\mathbb R}\simeq\mathbb R$ 的坐标里求 $(b\mathbb Z)^\perp$，再取一次零化子，用 $(x,a)\mapsto e(ax)$ 把所得集合写回原来的实数轴。对 $\mathbb Q\subseteq\mathbb R$ 作同样计算。

</div>

<div data-mb-exercise="lca-02-quotient-circle">

**2.4　把圆周上的 $m$ 个点折成一个。** 令 $H=\tfrac1m\mathbb Z/\mathbb Z$。证明 $\mathbb T/H$ 与 $\mathbb T$ 同胚地同构，并在这个同构下写出特征标拉回怎样改变频率。

</div>

<div data-mb-exercise="lca-02-extend-integer-character">

**2.5　把整数上的相位延伸到直线。** 对给定的 $\chi(k)=e(\alpha k)$，求所有把 $\chi$ 延拓到 $\mathbb R$ 的连续特征标，并说明为什么从 $\widehat{\mathbb R}$ 到 $\widehat{\mathbb Z}$ 的限制映射是开映射。

</div>
