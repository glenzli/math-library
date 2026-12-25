# 第四十五章　从一个域逼近到另一个域，凸包不能越过去

紧集的 Oka–Weil 定理解决了一次逼近。在两个域 $\Omega\subset D$ 中，另一种问题是：$\Omega$ 上的每个函数，能不能都由 $D$ 上的函数在 $\Omega$ 的各个紧集上逼近？例如圆环内的 $1/z$ 无法由整个圆盘上的函数逼近，而挖掉一个孤立点在两复维里却可能毫无影响。要找到正确判据，需要同时检查外域内的凸包与内域本身的全纯性。

## 45.1　把局部凸包装在内域

称包含 $\Omega\subset D$ 具有 **Runge 逼近性质**，如果对每个 $f\in\mathcal O(\Omega)$、每个非空紧 $K\subset\Omega$ 与 $\varepsilon>0$，都有 $F\in\mathcal O(D)$ 使 $\|F-f\|_K<\varepsilon$。这就是说限制 $\mathcal O(D)\to\mathcal O(\Omega)$ 的像，在紧集上一致的拓扑下稠密；有限个紧集上的条件可由并集上的单一条件保证。

**定理 45.1（Runge 包含的凸包判据）。** 设 $\Omega\subset D\subset\mathbb C^n$ 都是拟凸域，则包含具有 Runge 逼近性质当且仅当
$$
            \widehat K_D\subset\Omega
       \qquad\text{对每个非空紧 }K\subset\Omega.
\tag{45.1}
$$

**证明充分性。** 令 $H=\widehat K_D$。由第四十三章，$D$ 全纯凸，所以 $H$ 在 $D$ 内紧。对每个 $g\in\mathcal O(D)$，由定义及 $K\subset H$ 得 $\|g\|_H=\|g\|_K$，故 $\widehat H_D=H$。若 (45.1) 成立，$f\in\mathcal O(\Omega)$ 在 $H$ 的邻域定义，第四十四章 Oka–Weil 定理使它可由 $D$ 上的全纯函数在 $H$ 上一致逼近，当然也在 $K$ 上。$\square$

**证明必要性。** 假定有 Runge 逼近。先有
$$
                 \widehat K_D\cap\Omega=\widehat K_\Omega.
\tag{45.2}
$$
从右到左只需限制 $D$ 上的函数。若 $p\in\widehat K_D\cap\Omega$，对任意 $f\in\mathcal O(\Omega)$，取 $D$ 上的函数在 $K\cup\{p\}$ 上一致逼近 $f$。它们在 $p$ 的模都不超过各自的 $K$ 上界，取极限就得到 $|f(p)|\le\|f\|_K$，即反包含。

现在 $A=\widehat K_\Omega$ 在 $\Omega$ 中紧（这里用到内域也拟凸），$H=\widehat K_D$ 在 $D$ 中紧。由于 (45.2)，$A=H\cap\Omega$ 在 $H$ 内既开又闭。若 $B=H\setminus A$ 不空，则 $A,B$ 是两个不交的紧集，可取互不相交的开邻域。定义一个在 $H$ 附近全纯的函数，在 $A$ 的邻域为零、在 $B$ 的邻域为一。用 Oka–Weil 定理在 $H$ 上以小于 $1/3$ 的误差逼近它，得 $F\in\mathcal O(D)$。因为 $K\subset A$，有 $\|F\|_K<1/3$；在任一点 $p\in B$ 却有 $|F(p)|>2/3$，与 $p\in\widehat K_D$ 矛盾。所以 $H=A\subset\Omega$。$\square$

从 (45.2) 走到 (45.1) 并不是单纯删去交号。它需要排除一种可能性：全纯凸包在内域外还多出一块。这正是用分片全纯函数加 Oka–Weil 逼近完成的。

## 45.2　逼近很好，不代表内域一定拟凸

在一维，令 $D=\{ |z|<1\}$、$\Omega=\{r<|z|<1\}$，其中 $0<r<1$，二者都是全纯域。取 $K=\{|z|=a\}$，$r<a<1$。$D$ 内的凸包是 $\{|z|\le a\}$，由最大模原理和测试函数 $z$ 得到，它越过了 $\Omega$ 的内边界，故没有 Runge 逼近。这里 $1/z$ 由围道积分直接给出一个无法逼近的见证。

相反，在 $n\ge2$ 的单位球 $D$ 中，令 $\Omega=D\setminus\{0\}$。每个 $\Omega$ 上的全纯函数都由 Hartogs 延拓给 $D$ 上的函数，因此限制甚至满射，当然有 Runge 逼近性质。但是任何足够小的以零为心的球面 $K$，都满足 $0\in\widehat K_D$：对每个 $F\in\mathcal O(D)$ 沿一条过零的复直线用最大模原理即可。所以 (45.1) 不成立。这不与定理冲突，因为 $\Omega$ 不是拟凸域（第三十八章有违反连续性原理的圆盘族）。也由这个例子可见，只有外域拟凸并不足以让判据的两个方向都成立。

## 45.3　多个包含可以连起来

若 $\Omega\subset G\subset D$ 且两步都具有 Runge 逼近性质，则合成也有：对 $K\subset\Omega$，先以 $G$ 上的函数把误差压到 $\varepsilon/2$，再以 $D$ 上的函数在同一个 $K$ 上把第二次误差压到 $\varepsilon/2$。对无限个递增的域，要把近似函数拼成一个在并集上的函数，便须在越来越大的紧集上保证误差可求和，而不只是一直盯着最初那个 $K$。这一步会在最后一题明确构造出来。

## 习题

<div data-mb-exercise="ch45-ex01">

**练习 45.1。** 设 $P=\{|z_j|<r_j,\ 1\le j\le n\}$、$Q=\{|z_j|<R_j,\ 1\le j\le n\}$，其中每个坐标 $0<r_j<R_j$。用 (45.1) 证明 $P\subset Q$ 具有 Runge 逼近性质。

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2。** 对 $D=\Delta^2$ 与 $\Omega=(\Delta\setminus\{0\})\times\Delta$，计算 $K=\{(z,0):|z|=a\}$（$0<a<1$）在 $D$ 中的凸包。找一个 $\Omega$ 上不可由 $D$ 上的函数在 $K$ 逼近的函数，并给出明确的最大模误差下界。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3。** 在单位球去心例子中，证明在 $\Omega$ 中计算同一个小球面 $K$ 的凸包，恰为 $D$ 中凸包去掉原点。说明等式 (45.2) 为什么并不需要预先假定内域全纯凸。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4。** 证明两个 Runge 包含的积仍具有 Runge 逼近性质，假设内外各因子都是拟凸域。提示：对积域中的一个紧集先取两个投影，并使用第三十七章的积凸包包含式。

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5。** 设 $D_1\subset D_2\subset\cdots$ 为递增的域，每一步 $D_j\subset D_{j+1}$ 都具有 Runge 逼近性质。证明每个 $D_j$ 到并集 $\bigcup_iD_i$ 的包含也具有 Runge 逼近性质。要求明确构造递增的紧集和一列近似函数，并说明极限为何在并集全纯。

</div>

[本章习题解答](SOLUTIONS.md#第四十五章)
