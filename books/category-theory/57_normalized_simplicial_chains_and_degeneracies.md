# 第五十七章：单纯阿贝尔群的归一化与退化分解

单纯对象的第 $n$ 层往往混着许多低层对象的重复记录。对阿贝尔群值对象，可以把「重复的」说成一个子群，并从每一层选出一个自然的补群；选出的补群不是随手挑的代表，而是由一组面映射的核决定。本章要进一步证明，每个被删去的分量仍能按它来自哪张低维面准确编号。这正是下一章能够反向重建的原因。

## 57.1 单纯群和两种链复形

沿用[附录 A](A_universes_and_size.md)的 $\omega\in\mathcal U\in\mathcal V\in\mathcal W$。$\mathbf{Ab}_{\mathcal U}$ 是底集为 $\mathcal U$-小的阿贝尔群及其同态的范畴。单纯形范畴 $\Delta$ 为 $\mathcal U$-小；下述函子范畴按 $\mathcal V$-小、局部 $\mathcal U$-小使用，不把所有单纯群当成一个 $\mathcal U$-小族。

**定义 57.1.** 单纯阿贝尔群（simplicial abelian group）是函子 $X:\Delta^{\operatorname{op}}\to\mathbf{Ab}_{\mathcal U}$，其态射为自然变换。记 $X_n=X([n])$。对[附录 B](B_simplex_category_and_nerve_details.md)的共面 $\delta^i$ 和共退化 $\sigma^i$，写 $d_i=X(\delta^i)$、$s_i=X(\sigma^i)$；本文只在相应复合有定义的次数使用这些符号。

取 $C_n^{\mathrm{all}}(X)=X_n$，微分为 $\partial_n^{\mathrm{alt}}=\sum_{i=0}^n(-1)^i d_i$（$n=0$ 的微分为零）。由 $d_i d_j=d_{j-1}d_i$（$i<j$），相同复合在两次微分中分别带符号 $(-1)^{i+j}$ 和 $(-1)^{j-1+i}$，恰好成对抵消。改取
$$
C_n^{\mathrm{nor}}(X)=\bigcap_{i=1}^n\ker(d_i:X_n\to X_{n-1}),
\qquad \partial_n^{\mathrm{nor}}=d_0\quad(n\ge1).
\tag{57.1}
$$
零次交是整个 $X_0$。当 $i\ge1$ 时，$d_i d_0=d_0d_{i+1}$，故 $d_0$ 保持归一化；而 $d_0d_0=d_0d_1$ 在此子群上为零。在它上面，交错面和也只剩 $d_0$，所以 (57.1) 给出原链复形的自然子复形。本文用的是「保留第零面」约定，不能直接把用最后一个面且带符号的公式混进来。

## 57.2 每个满射恰好标记一个独立分量

在第 $n$ 次令 $D_n(X)=\sum_{j=0}^{n-1}\operatorname{im}(s_j:X_{n-1}\to X_n)$，称为退化子群；$D_0(X)=0$。

**定理 57.2.** 下列映射是自然同构：
$$
\bigoplus_{\pi:[n]\twoheadrightarrow[k]} C_k^{\mathrm{nor}}(X)
\xrightarrow{\ \cong\ } X_n,\qquad
(x_\pi)_\pi\longmapsto\sum_\pi X(\pi)(x_\pi).
\tag{57.2}
$$
这里对 $\Delta$ 中所有保序满射求和，$k$ 随 $\pi$ 变化。恒等满射的项是归一化部分，其余项的直和恰为 $D_n(X)$。

**证明.** 令 $E_{n,j}=\bigcap_{i=j+1}^n\ker d_i$（$0\le j\le n$），于是 $E_{n,0}=C_n^{\mathrm{nor}}(X)$、$E_{n,n}=X_n$。对 $1\le j\le n$，$d_j$ 将 $E_{n,j}$ 送进 $E_{n-1,j-1}$：对 $i\ge j$，有 $d_i d_j=d_j d_{i+1}$，右端在 $E_{n,j}$ 上为零。它有截面 $s_{j-1}$，因为 $d_j s_{j-1}=\operatorname{id}$。截面的像真的在 $E_{n,j}$：当 $i>j$，$d_i s_{j-1}=s_{j-1}d_{i-1}$，而 $i-1\ge j$，所以在 $E_{n-1,j-1}$ 上为零。$d_j$ 的核恰是 $E_{n,j-1}$，从而逐次得到
$$
E_{n,j}=E_{n,j-1}\oplus s_{j-1}E_{n-1,j-1}.
$$
将这条分解展开到所有可以展开的次数，所得项是 $s_{i_q}\cdots s_{i_1} C_{n-q}^{\mathrm{nor}}(X)$，其中 $0\le i_1<\cdots<i_q<n$，包括空串。严格递增来自每次内层的上限已变为前一次的退化指标；每组这样的指标又能唯一反向选出分解路径。附录 B 的保序满射规范形表明，该串对应唯一一个 $\pi$，恰把 $i_a,i_a+1$ 识别（$1\le a\le q$）。所以这些已经在群的分裂中得到独立性的项，正好是 (57.2)。映射由 $X(\pi)$ 给出，与单纯对象的态射自然交换。

任何非恒等满射的项的输出都落在某个 $s_j$ 的像内，因而属于 $D_n(X)$。反过来，用 (57.2) 在次数 $n-1$ 展开 $s_j$ 的输入；每个复合都对应 $\pi\circ\sigma^j$，必为非恒等满射。因此 $D_n(X)$ 正是所有非恒等项的直和。特别地，若每个归一化群都自由有限秩，则第 $n$ 层从 $C_k^{\mathrm{nor}}$ 得到的份数等于 $\binom nk$：在 $n$ 个相邻位置中恰选 $n-k$ 个合并。

## 57.3 退化的分量不额外产生同调

**命题 57.3.** $D_\bullet(X)$ 是 $C^{\mathrm{all}}(X)$ 的无同调子复形，并且自然地有链复形分裂
$$
C^{\mathrm{all}}(X)=C^{\mathrm{nor}}(X)\oplus D_\bullet(X).
$$

**证明.** 在 $\partial^{\mathrm{alt}}s_j$ 中，第 $j,j+1$ 两项都是恒等且符号相反，其余面映射经单纯恒等式移动后仍带 $s_{j-1}$ 或 $s_j$。故退化子群在微分下封闭，并且 $F_pD_n=\sum_{0\le j\le p,\ j<n}\operatorname{im}s_j$ 是由子复形组成的滤过，令 $F_{-1}D=0$。对商 $F_pD/F_{p-1}D$，用 $(-1)^p s_p$ 作为次数加一的映射；次数 $\le p$ 的商为零。因 $s_p s_j=s_j s_{p-1}$（$j<p$），它将之前各级送回之前各级，因而在商上良定义。

在次数 $n\ge p+1$，模 $F_{p-1}$ 计算，有
$$
(\partial^{\mathrm{alt}}s_p+s_p\partial^{\mathrm{alt}})(v)
\equiv \sum_{j=0}^{p}(-1)^j s_p d_jv.
$$
确实，$\partial^{\mathrm{alt}}s_p$ 的早于第 $p$ 的项带 $s_{p-1}$，中间两项相消，后面的项恰抵消 $s_p\partial^{\mathrm{alt}}$ 中 $j>p$ 的部分。商中任一元素可取代表 $v=s_px$。此时对 $j<p$，$d_j s_p=s_{p-1}d_j$，代回后仍为较早的退化；对 $j=p$，$d_ps_p=\operatorname{id}$，恰留下 $(-1)^p v$。所以乘上 $(-1)^p$ 的次数加一映射给出收缩同伦，商无同调。由短正合列的同调长正合列归纳，所有 $F_pD$ 无同调；退化复形的任一循环已经落在某个有限 $p$ 中，故本身也是边界。分裂由定理 57.2 和两项都是子复形得到。

因此归一化不仅便于写出更短的链群，也真的保留了同调。与[下一章](58_dold_kan_by_surjection_summands.md)有关的是更强的 (57.2)：链群连同微分足以恢复整个单纯对象。归一化的标准参考是 [Stacks Project，单纯对象和链复形](https://stacks.math.columbia.edu/tag/0194)，其选择保留的面与本文的符号约定须分别核对。

## 练习

[查看本章题解](SOLUTIONS.md#第五十七章)

<div data-mb-exercise="ct-57-1">

**练习 57.1.** 在次数二写出按 $d_2$、再按 $d_1$ 消去余项的投影，检查它把 $s_0X_1$ 和 $s_1X_1$ 都送到零。

</div>

<div data-mb-exercise="ct-57-2">

**练习 57.2.** 把 (57.2) 在 $n=3$ 时写成八项，指出 $s_2s_0C^{\mathrm{nor}}_1(X)$ 所对应的保序满射。

</div>

<div data-mb-exercise="ct-57-3">

**练习 57.3.** 对常单纯阿贝尔群（每层为 $G$，所有结构映射为恒等）分别计算原链与归一化链的微分和同调。

</div>

<div data-mb-exercise="ct-57-4">

**练习 57.4.** 对每个 $\Delta^1$ 的单纯形自由取一个整数基生成元，得到 $X=\mathbb Z[\Delta^1]$。写出归一化零次、一次群与微分，计算其同调。一次的非恒定边 $e$ 是否已经在 $\ker d_1$ 内？

</div>

<div data-mb-exercise="ct-57-5">

**练习 57.5.** 若单纯阿贝尔群的短正合列在每个次数逐项正合，证明式 (57.1) 给出的归一化链复形也逐项正合；重点说明如何把归一化元素沿满射提升。

</div>
