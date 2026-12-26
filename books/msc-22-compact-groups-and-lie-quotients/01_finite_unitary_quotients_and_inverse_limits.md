# 第一章　怎样从有限维矩阵商重建紧群

在无穷多个圆周的直积中，观察前几个坐标永远不能确定一个元素，却足以检查指定的有限组坐标条件。一般紧群未必自带可数的坐标，但每个有限维酉表示都给出一组可以观察的矩阵。我们要证明，有限组这样的矩阵既能把核压进任意给定的单位邻域，也能把所有相容的商坐标拼回原群中的一个元素。

## 1.1　有限组表示留下一个紧李商

全章设 $G$ 是紧 Hausdorff 拓扑群，单位元记为 $e$。有限维连续酉表示是连续群同态 $\rho:G\to U(n_\rho)$，其中 $n_\rho\geq 1$，$U(n)=\{A\in M_n(\mathbb C):A^*A=I\}$，配备矩阵拓扑。从任意一个表示，至少能读出它区分了 $G$ 中哪些元素。以下使用两个外部输入。

**外部输入定理 1.A（Peter–Weyl 的点分离结论）。** 对任意紧 Hausdorff 群 $G$ 和 $g\ne e$，都存在有限维连续酉表示 $\rho:G\to U(n)$ 使 $\rho(g)\ne I$。这里使用一般紧 Hausdorff 群的结论。它将在下文用于选取小核。[Hofmann 与 Morris，第五版推论 2.28](https://api.pageplace.de/preview/DT0400.9783111172606_A47859905/preview-9783111172606_A47859905.pdf#page=84)

**外部输入定理 1.B（矩阵闭子群定理）。** $GL_d(\mathbb C)$ 的每个闭子群是一个实嵌入李子群，其拓扑是矩阵子空间拓扑。这将把紧的矩阵像变成紧李群。矩阵情形见《李群与李代数》第三章定理 3.13，一般实李群情形可对照以下讲义。[Etingof，定理 3.13](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=28)

令 $\mathcal R$ 为所有这样的表示所成的集合，表示维数取正整数，值域具体取 $U(n)$。它包含一维平凡表示。用非空有限子集 $F\subseteq\mathcal R$ 作指标，以包含关系为序。两个有限组 $F,E$ 可以合并到 $F\cup E$，所以任何有限组指标都能由一个更大的指标统摄。

**命题 1.1（有限组表示的商）。** 定义

$$
p_F:G\to\prod_{\rho\in F}U(n_\rho),\qquad
p_F(g)=(\rho(g))_{\rho\in F},\qquad
K_F=p_F(G),\qquad N_F=\bigcap_{\rho\in F}\ker\rho .
$$

则 $N_F$ 为闭正规子群，$K_F$ 为紧矩阵李群，而 $p_F$ 取值限制到像以后诱导拓扑群同构 $G/N_F\to K_F$。若 $F\subseteq E$，忘掉其余坐标给出连续满同态 $\pi_{EF}:K_E\to K_F$，满足 $\pi_{EF}p_E=p_F$。

**证明。** $p_F$ 是连续同态，$N_F$ 是其核，且单位元在目标群中为闭点，所以 $N_F$ 闭且正规。将各 $U(n_\rho)$ 作对角分块嵌入 $GL_d(\mathbb C)$，其中 $d=\sum_{\rho\in F}n_\rho$，得到带矩阵子空间拓扑的群。由于 $G$ 紧，像 $K_F$ 在 $GL_d(\mathbb C)$ 中紧且闭。因此外部输入 1.B 给出其实嵌入李群结构，拓扑仍是子空间拓扑。

两个元素 $g,h$ 有同一个像，恰当且仅当 $h^{-1}g\in N_F$。因而从陪集 $gN_F$ 到 $p_F(g)$ 给出群同构，它按商拓扑连续。$G/N_F$ 紧、$K_F$ Hausdorff，所以此连续双射为同胚。坐标投影把 $p_E(g)$ 送到 $p_F(g)$，这证明所述满射及相容性，连续性来自积拓扑。$\square$

## 1.2　用紧性同时排除一片元素

只知道表示能分开某两个点，还不能指定要用多少个表示。给定一个单位邻域时，真正要排除的是邻域外的全部元素。这个集合的紧性使有限选择成为可能。

**命题 1.2（任意小的公共核）。** 对每个单位元开邻域 $U\subseteq G$，存在有限组 $F$ 使 $N_F\subseteq U$。并且可取 $K_F$ 的单位元开邻域 $V$ 满足 $p_F^{-1}(V)\subseteq U$。

**证明。** 若 $U=G$，任取一个非空有限组并令 $V=K_F$ 即可。否则 $G\setminus U$ 是紧集。对其中每点 $g$，外部输入 1.A 给出一个在 $g$ 上不取单位值的 $\rho_g$，所以 $G\setminus\ker\rho_g$ 是包含 $g$ 的开集。这些开集覆盖 $G\setminus U$，取有限子覆盖，并把相应表示收集成 $F$。在所有这些表示下都取单位值的元素避开了子覆盖，因此落在 $U$ 内，这说明 $N_F\subseteq U$。

$p_F(G\setminus U)$ 是 Hausdorff 群 $K_F$ 中的紧集，故闭。它不含单位元，因为 $p_F^{-1}(\{1\})=N_F\subseteq U$。取 $V=K_F\setminus p_F(G\setminus U)$ 即得所需的开邻域。$\square$

有限组的核可以很小，但它本身可能不含任何单位元的开邻域。例如单位圆的恒等表示只有平凡核。用 $\{1\}$ 作陪集核是一个代数条件，命题中的 $p_F^{-1}(V)$ 则是由有限个矩阵坐标得出的开邻域。

## 1.3　用相容坐标恢复原群

令

$$
\varprojlim_F K_F
=\left\{(k_F)_F\in\prod_F K_F:
\pi_{EF}(k_E)=k_F\text{ 对所有 }F\subseteq E\right\}.
$$

这个集合用逐坐标群运算及积空间的子空间拓扑。相容条件在群运算下保留，故它是一个 Hausdorff 拓扑群。

**定理 1.3（紧群是紧李商的逆极限）。** 映射

$$
p:G\longrightarrow\varprojlim_F K_F,\qquad
p(g)=(p_F(g))_F
$$

是拓扑群同构。若 $G$ 在单位元处第一可数，即有可数的邻域基，则可以在上述构造中只使用一个递增的有限组序列 $F_1\subseteq F_2\subseteq\cdots$。

**证明。** 相容性来自命题 1.1，$p$ 按各坐标连续且保乘法。若 $g,h$ 在每一个坐标下同像，$h^{-1}g$ 在所有 $N_F$ 中。若 $h^{-1}g\ne e$，外部输入 1.A 给出一个在该点不取单位值的表示，取仅含该表示的 $F$ 即矛盾。故 $p$ 单射。

设 $(k_F)_F$ 是任意相容坐标。令 $C_F=p_F^{-1}(\{k_F\})$，它是 $G$ 中的非空闭集。给出任意有限组指标 $F_1,\ldots,F_r$，取 $E=F_1\cup\cdots\cup F_r$。相容性使 $C_E\subseteq C_{F_i}$ 对所有 $i$ 成立。由于 $C_E$ 非空，全部 $C_F$ 有有限交性质，紧性给出一个公共元素 $g$。这就是原像。故 $p$ 为连续双射，源紧且目标 Hausdorff，所以是同胚。

若有可数单位元开邻域基 $(U_j)_{j\geq 1}$，命题 1.2 给出有限组 $E_j$ 使 $N_{E_j}\subseteq U_j$。令 $F_j=E_1\cup\cdots\cup E_j$，则

$$
\bigcap_j N_{F_j}\subseteq\bigcap_j U_j=\{e\}.
$$

最后的等式由 Hausdorff 性与邻域基给出。这个核条件已经保证映入序列逆极限的映射单射。对任意相容坐标，有限组纤维的交包含其最大指标的纤维，按同一个紧性论证得到满射，故也是拓扑群同构。$\square$

**例 1.4（有限个前缀矩阵）。** 令 $G=\prod_{j\geq 1}U(j)$，各因子取通常矩阵拓扑，整体取积拓扑。$U(j)$ 由闭的矩阵方程 $A^*A=I$ 给出，各列范数为 $1$，所以它闭且有界，在有限维矩阵空间中紧。由 Tychonoff 紧性定理，积群紧且 Hausdorff。前 $r$ 个坐标表示给出 $K_r=\prod_{j=1}^r U(j)$，其核恰由所有前 $r$ 个矩阵均为单位矩阵的序列组成。单位元处基本邻域只限制有限个坐标，所以每个这样的邻域都包含某个前缀核。各层的矩阵商有限维，而它们的相容序列恢复整条矩阵序列。

## 习题

<div data-mb-exercise="compact-lie-01-two-characters">

**1.1　两个特征标共同留下什么。** 在 $G=S^1\times S^1$ 上取特征标 $\rho_1(z,w)=z^2$ 和 $\rho_2(z,w)=zw$。求单个表示的核、两者的公共核及 $p_{\{\rho_1,\rho_2\}}(G)$。再给出一个加入后使公共核平凡的特征标。

</div>

<div data-mb-exercise="compact-lie-01-separate-compact-sets">

**1.2　一次分开两个紧集。** 设 $A,B\subseteq G$ 是不交的非空紧集。证明存在有限组 $F$ 使 $p_F(A)$ 与 $p_F(B)$ 不交，并在 $K_F$ 中找到这两个像的不交开邻域。

</div>

<div data-mb-exercise="compact-lie-01-closed-subgroup-limit">

**1.3　闭子群如何跟着各层走。** 设 $H$ 是 $G$ 的闭子群。把 $\pi_{EF}$ 限制到 $p_E(H)$，证明自然映射 $H\to\varprojlim_F p_F(H)$ 是拓扑群同构，并说明这里为何仍可应用紧性。

</div>

<div data-mb-exercise="compact-lie-01-uncountable-product">

**1.4　可数塔的限制。** 设 $I$ 不可数。证明 $\prod_{i\in I}S^1$ 在单位元处没有可数邻域基。进而说明它不能是可数序列的紧矩阵李群的逆极限，逆极限取通常的积子空间拓扑。

</div>

<div data-mb-exercise="compact-lie-01-abelian-characters">

**1.5　阿贝尔群只需圆周坐标。** 证明阿贝尔 $G$ 的每个有限维酉表示可在一个酉基下同时对角化。推出紧 Hausdorff 阿贝尔群的连续特征标 $G\to S^1$ 能分离点。

</div>
