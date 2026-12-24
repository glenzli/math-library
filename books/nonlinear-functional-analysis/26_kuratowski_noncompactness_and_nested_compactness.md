# 第二十六章　集合不一定缩成一点，非紧性却可以缩到零

在无限维空间里，同样是直径为二的两个集合，一个可能只是一条线段，另一个可能装下无穷多个彼此分开的方向。前者能用有限个任意小的盒子覆盖，后者不能。若一个求解过程不断删掉候选点，我们真正需要知道的未必是「候选点彼此越来越靠近」，而是「剩下的候选点在每个给定精度下只需要记住有限种情况」。这一章把两件事分开：用直径量单个盒子的大小，用有限覆盖量整个集合的不紧程度。

## 26.1 给有限覆盖规定一个分辨率

设 $X$ 是 Banach 空间。对非空有界集 $A\subset X$，定义 **Kuratowski 非紧性测度**
$$
 \alpha(A)
 =\inf\bigl\{d>0:\ A\subset \bigcup_{i=1}^m E_i,\quad
                  \operatorname{diam}E_i\le d,\quad m<\infty\bigr\},
 \qquad
 \operatorname{diam}E=\sup_{x,y\in E}\|x-y\|.
 \tag{26.1}
$$
约定 $\alpha(\varnothing)=0$。这里不用可测性，不要求 $E_i$ 为开集或球，也不要求下确界能取到。一个包含 $A$ 的集合就足以给出上界 $\alpha(A)\le\operatorname{diam}A$，但把一个集合分成许多小块通常能把这个上界降下来。

**命题 26.1（零刻度与基本运算）。** 对有界集合，$\alpha(A)=0$ 当且仅当 $A$ 全有界；因为 $X$ 完备，这又等价于 $\overline A$ 紧。若 $A\subset B$，则 $\alpha(A)\le\alpha(B)$；此外 $\alpha(\overline A)=\alpha(A)$。对非空有界集 $A,B$、向量 $v$ 和标量 $s$，
$$
 \alpha(A+v)=\alpha(A),\qquad
 \alpha(sA)=|s|\alpha(A),\qquad
 \alpha(A+B)\le\alpha(A)+\alpha(B).
 \tag{26.2}
$$
若 $F$ 在 $A$ 上是 $L$-Lipschitz，则 $\alpha(F(A))\le L\alpha(A)$。

**证明。** 若对任意 $\varepsilon>0$ 能找到直径小于 $\varepsilon$ 的有限覆盖，在每个与 $A$ 相交的覆盖块中选一个 $A$ 中的点，便得到有限的 $\varepsilon$-网。反过来，半径 $\varepsilon/2$ 的球直径至多 $\varepsilon$，有限球覆盖也给出所需的有限直径覆盖。完备空间中的闭全有界集紧。单调性来自覆盖可沿用；有限个闭包的并仍闭，且取闭包不增大直径，故闭包等式成立。

平移或非零缩放后，把同一个覆盖搬过去，并用逆变换给反向不等式；零缩放只得到一点。若 $A$ 和 $B$ 分别被直径至多 $d_A,d_B$ 的有限族覆盖，所有两两和集覆盖 $A+B$，且每一块直径至多 $d_A+d_B$。取下确界得到 (26.2)。Lipschitz 估计则先把覆盖块与 $A$ 取交，再将它们送入 $F$，每块直径至多乘 $L$。$\square$

## 26.2 取闭凸包并没有引入新的非紧性

下一章要反复对映射像取闭凸包，以保留凸性。关键是这一步虽然可能把许多新点加进来，却不会让 $\alpha$ 变大。

**定理 26.2（凸包不变性）。** 对有界集 $A\subset X$，
$$
 \alpha(\overline{\operatorname{conv}}A)=\alpha(A).
 \tag{26.3}
$$

**证明。** 只需证明凸包不增大 $\alpha$，闭包不变性与单调性已给出另外两步。设非空的 $A$ 被有限个非空子集 $A_1,\ldots,A_m\subset A$ 覆盖，每个直径至多 $d$，且 $\|a\|\le M$ 对 $a\in A$ 成立。每个 $\operatorname{conv}A_i$ 也有直径至多 $d$：若 $u=\sum_j p_jx_j$、$v=\sum_k q_ky_k$ 是其中的两个凸组合，则
$$
 u-v=\sum_{j,k}p_j q_k(x_j-y_k),\qquad
 \|u-v\|\le\sum_{j,k}p_jq_k d=d.
$$

把一个凸组合的各项按覆盖块归类，可以写成 $\sum_{i=1}^m t_i y_i$，其中 $y_i\in\operatorname{conv}A_i$，系数 $t_i\ge0$、$\sum_i t_i=1$。当某块系数为零时，那一块随便选一点。对固定系数向量 $t$，这组混合点的直径不超过 $\sum_i t_i d=d$。现在变化的是 $t$，而不只是 $y_i$。在有限维系数单纯形里取一个有限的 $\eta$-网，距离用 $\ell^1$ 度量。若 $\|t-t'\|_1<\eta$，用同一批 $y_i$ 得到
$$
 \left\|\sum_i t_i y_i-\sum_i t'_i y_i\right\|
 \le M\sum_i|t_i-t'_i|<M\eta .
$$
因此每个网点给出一个直径至多 $d+2M\eta$ 的扩张混合块，有限多个这样的块覆盖整个凸包。先令 $\eta\downarrow0$，再让 $d$ 降到 $\alpha(A)$，便得所需上界。$\square$

这里真正被离散化的是有限个覆盖块之间的混合比例，不是 Banach 空间本身。即使每块里各点沿无限多个方向变化，固定比例时仍有一个统一的直径上界。

## 26.3 递减闭集：每个精度只剩有限种可能

**定理 26.3（非紧性趋零的递减闭集）。** 设 $C_1\supset C_2\supset\cdots$ 是非空、有界、闭集，且 $\alpha(C_n)\to0$。则
$$
 C_\infty=\bigcap_{n\ge1}C_n
$$
非空且紧。进一步，记 $d(x,K)=\inf_{y\in K}\|x-y\|$，则
$$
 \sup_{x\in C_n}d(x,C_\infty)\longrightarrow 0.
 \tag{26.4}
$$
因为 $C_\infty\subset C_n$，这个上确界正是两者的 Hausdorff 距离。

**证明。** 任取 $x_n\in C_n$。给定 $\varepsilon>0$，选 $N$ 使 $C_N$ 有直径小于 $\varepsilon$ 的有限覆盖；从 $N$ 开始的每个 $x_n$ 都在这个集合内，前面的有限个点各自单独覆盖。因此 $\{x_n:n\ge1\}$ 全有界，某子列在 $X$ 中收敛。对每个固定 $N$，子列最后都在闭集 $C_N$，极限属于 $C_\infty$。交集闭且非紧性至多是每个 $\alpha(C_n)$，故交集紧。

若 (26.4) 不成立，则可取 $\varepsilon>0$、严格递增的 $n_j$ 与 $y_j\in C_{n_j}$，使 $d(y_j,C_\infty)\ge\varepsilon$。同一个有限覆盖论证让 $y_j$ 有一个收敛子列，任何子列极限都必须属于 $C_\infty$，与距离下界矛盾。$\square$

定理没有要求各个 $C_n$ 紧，也没有要求它们的直径趋于零。相反，在 $\ell^2$ 里只要求闭、有界、递减还不够：尾空间的单位球面递减却没有公共点。下面的习题给出其中的分辨率障碍。

## 26.4 同一集合为什么有两种不同刻度

若改用有限个半径为 $r$ 的球去覆盖 $A$，并取最小可行半径的下确界，得到球半径刻度 $\chi(A)$。在每块选一点和用球的直径不超过二倍半径，分别给出
$$
 \chi(A)\le\alpha(A)\le2\chi(A).
$$
所以两种刻度同意什么叫「紧」，却不一定同意「离紧有多远」。例如标准正交向量组成的集合 $\{e_j:j\ge1\}\subset\ell^2$，两点相距 $\sqrt2$，因此它的 $\alpha$ 为 $\sqrt2$；一个以零为球心的单位球就能覆盖，而对任何固定球心 $y$，距离平方 $\|e_j-y\|^2$ 趋于 $1+\|y\|^2$，故有限个半径小于一的球不能覆盖。该集合的 $\chi$ 恰是一。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　有限拼接。** 证明两个非空有界集合满足 $\alpha(A\cup B)=\max(\alpha(A),\alpha(B))$。写出一个有界的可数个紧集之并，其 $\alpha$ 不等于这些紧集的 $\alpha$ 的上确界。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　加上紧误差。** 若 $K$ 是非空紧集，证明对任意非空有界 $A$ 有 $\alpha(A+K)=\alpha(A)$。进一步，若 $a_j$ 是有界序列、$\|r_j\|\to0$，证明 $\alpha(\{a_j+r_j:j\ge1\})=\alpha(\{a_j:j\ge1\})$，不用假设误差独立。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　闭凸包里的长方向。** 在实 $\ell^2$ 中设 $A=\{e_j:j\ge1\}$，$D=\overline{\operatorname{conv}}A$。证明 $0\in D$，但 $D$ 不紧；求 $\alpha(D)$ 和 $\chi(D)$。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　厚壳收向一个紧集。** 设 $K\subset X$ 非空紧，$D_n=K+\overline B(0,1/n)$。证明 $D_n$ 闭、$\alpha(D_n)\le2/n$、$\bigcap_nD_n=K$，且 $\sup_{x\in D_n}d(x,K)\le1/n$。取一个可以让 $D_n$ 全都不紧且极限不止一点的具体例子。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　为什么不能只说递减。** 取实 $\ell^2$ 中的 $C_n=\{x:\|x\|=1,\ x_1=\cdots=x_{n-1}=0\}$。证明它们闭、有界、递减且非空，交集为空；给出对 $\alpha(C_n)$ 统一有效的正下界。

</div>
