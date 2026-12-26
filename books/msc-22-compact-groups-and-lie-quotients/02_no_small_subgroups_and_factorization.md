# 第二章　什么时候只剩一层李商

每一层有限维李商都忽略了一个核。若原群中存在一个单位邻域，其中装不下任何非平凡子群，那么只要把某层的核压进这个邻域，这层就不再丢掉任何元素。类似地，映到一个李群时，我们可以对目标群选这样的邻域，使一个足够细的李商已经包含决定该同态所需的全部坐标。

## 2.1　指数坐标中的倍增

设 $H$ 为 Hausdorff 拓扑群。若存在单位元开邻域 $W$，使任意子群 $S\leq H$ 满足 $S\subseteq W$ 时必有 $S=\{e_H\}$，则称 $H$ **无小子群**，简称 NSS。这里的 $S$ 可以是任意代数子群，定义未要求它闭。

为了检验李群的这项性质，使用以下局部事实。

**外部输入定理 2.A（指数坐标）。** 对任意有限维实李群 $H$，设 $\mathfrak h=T_{e_H}H$ 为其李代数。指数映射 $\exp:\mathfrak h\to H$ 在 $0$ 的某个开邻域上微分同胚到 $e_H$ 的开邻域。对每个 $X\in\mathfrak h$，$t\mapsto\exp(tX)$ 是从 $(\mathbb R,+)$ 到 $H$ 的单参数子群。下文用这一事实追踪单位附近元素的整数幂。[Etingof，李群指数映射，定义 7.2 和定理 7.5](https://ocw.mit.edu/courses/18-745-lie-groups-and-lie-algebras-i-fall-2020/mit18_745_f20_lec07.pdf#page=1)

**定理 2.1（李群无小子群）。** 每个有限维实李群 $H$ 都无小子群。

**证明。** 零维李群是离散的，取 $W=\{e_H\}$ 即可。否则给 $\mathfrak h$ 取一个范数，并选 $r>0$ 使指数映射在开球 $B_r$ 上单射且将它微分同胚到开集。令 $W=\exp(B_{r/2})$。

若某个子群全部落在 $W$，却含 $h\ne e_H$，则 $h=\exp X$ 可取 $0<\lVert X\rVert<r/2$。取最小的正整数 $j$ 使 $2^j\lVert X\rVert\geq r/2$。由于上一项小于 $r/2$，有 $r/2\leq 2^j\lVert X\rVert<r$。单参数子群的乘法给出

$$
h^{2^j}=\exp(2^j X).
$$

这是原子群中的元素，故在 $W$ 内。但 $2^j X\in B_r$，且不在 $B_{r/2}$。指数映射在 $B_r$ 上单射，所以其像不在 $\exp(B_{r/2})=W$。矛盾表明 $W$ 只容得下平凡子群。$\square$

## 2.2　有无一个忠实的有限维表示

**定理 2.2（紧群的 NSS 判据）。** 对紧 Hausdorff 拓扑群 $G$，下列条件等价。

1. $G$ 无小子群。
2. 存在单射的有限维连续酉表示 $G\to U(n)$。
3. $G$ 作为拓扑群同构于一个紧李群。

**证明。** 设 $G$ 无小子群，取定义中所用的单位元邻域 $W$。由[第一章](01_finite_unitary_quotients_and_inverse_limits.md)命题 1.2，某有限组 $F$ 的公共核 $N_F$ 包含于 $W$。$N_F$ 是子群，所以只能为 $\{e\}$。把 $p_F$ 的各个有限矩阵作对角分块，就得到一个单射的有限维连续酉表示。

若存在这样的表示，其像是紧的矩阵闭子群，且连续单射从紧空间到 Hausdorff 空间是到像的同胚。由第一章的闭子群定理，这个像带有与子空间拓扑相容的实李群结构，所以条件 3 成立。最后，若 $G$ 拓扑同构于紧李群，由定理 2.1 的邻域沿同构拉回，就得到 $G$ 无小子群。$\square$

**例 2.3（连通的无限圆周积）。** 对 $G=\prod_{j\geq1}S^1$，任一单位元开邻域包含一个只限制有限坐标的基本邻域。取一个没有被限制的坐标 $k$，只允许第 $k$ 个坐标变化、其余坐标均为 $1$ 的子群整个包含在这个邻域内，而且它是非平凡的。因此 $G$ 有小子群，由定理 2.2 不能是李群。这和连通性相容。事实上任取 $z=(z_j)$，逐坐标选实数 $\theta_j$ 使 $z_j=e^{i\theta_j}$，则 $t\mapsto (e^{it\theta_j})$ 从单位元连到 $z$，按积拓扑连续。

## 2.3　到李群的一个同态只需有限组坐标

判断源紧群自身是否是李群，看的是小核能否为零。若只观察一个指定同态，即使源群的小核非零，也可以让它落进该同态的核里。

**定理 2.4（经一层李商因子化）。** 设 $G$ 是紧 Hausdorff 群，$H$ 是有限维实李群。每个连续群同态 $f:G\to H$ 都存在一个有限组 $F$，可唯一写成

$$
f=\bar f\circ p_F,\qquad \bar f:K_F\to H
$$

其中 $K_F,p_F$ 如第一章，$\bar f$ 是连续群同态。唯一性指固定所选 $F$ 后的 $\bar f$。若用定理 1.3 选好了一个可数塔，也可在该塔中选一层。

**证明。** 由定理 2.1，取 $H$ 的单位元开邻域 $W$，其中没有非平凡子群。$f^{-1}(W)$ 是 $G$ 的单位元开邻域。由命题 1.2，存在有限组 $F$ 使 $N_F\subseteq f^{-1}(W)$。于是 $f(N_F)$ 是包含在 $W$ 中的子群，只能为 $\{e_H\}$。若 $p_F(g)=p_F(h)$，有 $h^{-1}g\in N_F$，因此 $f(g)=f(h)$。故公式 $\bar f(p_F(g))=f(g)$ 定义了同态。$p_F$ 满射，给出唯一性。又因 $p_F$ 是商映射，$f$ 连续即给出 $\bar f$ 连续。

若给定定理 1.3 中由邻域基构造的序列 $(F_j)$，存在某个 $U_j\subseteq f^{-1}(W)$，且 $N_{F_j}\subseteq U_j$。此时在 $F_j$ 这一层用同一论证即可。$\square$

**例 2.5（从积群到李群）。** 设 $(G_i)_{i\in I}$ 是一族紧 Hausdorff 群，$G=\prod_{i\in I}G_i$，$f:G\to H$ 是到有限维实李群的连续同态。取 $f^{-1}(W)$ 中只限制有限个坐标 $J\subseteq I$ 的一个基本邻域。所有在 $J$ 上等于单位元的元素所成的子群完全包含于这个基本邻域，故其 $f$ 像平凡。对有限积的投影 $\operatorname{pr}_J$，这正说明 $f$ 在每个投影纤维上常值。定义 $\bar f:\prod_{i\in J}G_i\to H$ 为 $f$ 与将其余坐标补成单位元的连续嵌入的复合，便有 $f=\bar f\circ\operatorname{pr}_J$。这给出只保留有限个原始坐标的因子化。

## 习题

<div data-mb-exercise="compact-lie-02-unitary-ball">

**2.1　直接用特征值找 NSS 邻域。** 证明 $U(n)$ 中的开邻域 $\{A:\lVert A-I\rVert_{\mathrm{op}}<1\}$ 不含非平凡子群。对 $A\ne I$，可取一个不同于 $1$ 的特征值并选择合适的整数幂。

</div>

<div data-mb-exercise="compact-lie-02-product-nss">

**2.2　积群的无小子群条件。** 对任意一族 Hausdorff 拓扑群 $G_i$，证明 $\prod_i G_i$ 有 NSS 性质，当且仅当只有有限个因子非平凡，且每个因子都有 NSS 性质。

</div>

<div data-mb-exercise="compact-lie-02-infinite-torus-character">

**2.3　无穷圆周积的特征标。** 证明每个连续群同态 $\chi:\prod_{j\geq 1}S^1\to S^1$ 都形如 $\chi((z_j))=\prod_{j\in J}z_j^{m_j}$，其中 $J$ 有限、$m_j\in\mathbb Z$。可先用例 2.5，再通过单位元附近的辐角证明圆周到自身的连续同态是整数幂。

</div>

<div data-mb-exercise="compact-lie-02-p-adic-characters">

**2.4　有限余数足以决定圆周像。** 设 $p$ 是素数，$\mathbb Z_p=\varprojlim_{n\geq1}\mathbb Z/p^n\mathbb Z$，取加法与积子空间拓扑。证明每个连续同态 $\mathbb Z_p\to S^1$ 都经一个余数投影因子化，并写出它在该层的通式。

</div>

<div data-mb-exercise="compact-lie-02-common-stage">

**2.5　两种因子化在何处能比较。** 若 $f=\alpha\circ p_F=\beta\circ p_E$，其中 $\alpha:K_F\to H$、$\beta:K_E\to H$ 均为连续同态，证明

$$
\alpha\circ\pi_{F\cup E,F}=\beta\circ\pi_{F\cup E,E}.
$$

并证明反过来这一等式推出两种因子化给出同一个 $f$。

</div>
