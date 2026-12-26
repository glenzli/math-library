# 第二章　去掉小容量的开集以后恢复连续性

一个 Sobolev 等价类允许在零测集上任意改值。若要把它代入边界条件，或与另一个函数逐点比较，就需要挑出一个有额外控制的代表。光滑近似在能量范数下收敛，但不能直接保证一致收敛。我们把相邻近似函数相差太大的地点放入异常开集，并用容量给这些开集计价。只要能把尾部异常区的容量压到任意小，余下位置就可以一致取极限，得到连续的限制。对这种代表，容量还给出了恰当的唯一性尺度。

## 2.1 光滑差分的超阈集

若一个性质在某个容量为零的集合之外成立，称它 **$p$-准处处**成立。有限值 Lebesgue 可测函数 $v$ 称为 **$p$-准连续**，若对每个 $\varepsilon>0$，存在开集 $G$，满足 $\operatorname{Cap}_p(G)<\varepsilon$ 且 $v|_{\mathbb R^n\setminus G}$ 在相对拓扑下连续。对一个 Sobolev 等价类，其准连续代表还需要几乎处处等于该等价类。

**引理 2.1（连续函数的容量估计）。** 若 $v\in W^{1,p}(\mathbb R^n)$ 同时有连续代表，取该代表，则对每个 $t>0$，

$$
\operatorname{Cap}_p(\{|v|>t\})\le t^{-p}\|v\|_{1,p}^p.
$$

**证明。** 超阈集本身开，函数 $|v|/t$ 在其上逐点大于一，故是这个开集的可行函数。用引理 1.1 估计能量即可。$\square$

特别地，若 $v_j,v_{j+1}$ 是两个光滑近似，就可以把这一估计用在差分 $v_{j+1}-v_j$ 上。超阈集有明确的开集代表，便于把许多差分的异常集取并。

## 2.2 构造准连续代表

**定理 2.2（存在性）。** 对 $1<p<\infty$，每个 $u\in W^{1,p}(\mathbb R^n)$ 有一个 $p$-准连续代表。

**证明。** 由光滑稠密性选 $u_j\in C_c^\infty$ 使 $\|u_j-u\|_{1,p}\le2^{-2j}$。特别地 $\sum_j\|u_j-u\|_p^p<\infty$，用非负积分换序得 $\sum_j |u_j(x)-u(x)|^p<\infty$ 几乎处处，所以 $u_j\to u$ 几乎处处。对每个 $j\ge1$，定义开集

$$
E_j=\{|u_{j+1}-u_j|>2^{-j}\},\qquad G_m=\bigcup_{j\ge m}E_j.
$$

由三角不等式，$\|u_{j+1}-u_j\|_{1,p}\le(5/4)2^{-2j}$。引理 2.1 与可数次可加性给出

$$
\operatorname{Cap}_p(G_m)\le (5/4)^p\sum_{j\ge m}2^{-jp}\longrightarrow0.
$$

在 $G_m$ 外，每一项 $|u_{j+1}(x)-u_j(x)|$（$j\ge m$）均不超过 $2^{-j}$。故 $u_j$ 在 $G_m$ 的余集上一致 Cauchy，极限在那里连续。令 $Z=\bigcap_m G_m$，由单调性 $\operatorname{Cap}_p(Z)=0$。在 $Z$ 外用逐点极限定义 $\widetilde u$，在 $Z$ 上取 $0$。这给出可测函数，在每个 $G_m$ 外的定义与一致极限相符。由于 $|Z|^*=0$ 且 $u_j\to u$ 几乎处处，$\widetilde u$ 是 $u$ 的代表。异常开集 $G_m$ 的容量趋零，故 $\widetilde u$ 准连续。$\square$

## 2.3 几乎处处一致怎样成为准处处一致

先记录一个开集运算。若 $G,V$ 都开而 $|V\setminus G|=0$，则

$$
\operatorname{Cap}_p(G\cup V)=\operatorname{Cap}_p(G).
$$

因为任何在 $G$ 上几乎处处达到高度一的函数，也在 $G\cup V$ 上几乎处处达到高度一，所以两者有同一族可行函数。这里关键是增添的集合确实形成一个开集上的障碍。

**定理 2.3（准处处唯一性）。** 若两个 $p$-准连续函数 $v,w$ 几乎处处相等，则 $v=w$ $p$-准处处成立。

**证明。** 固定 $t>0$ 和 $\varepsilon>0$。分别对两函数选择容量小于 $\varepsilon/2$ 的异常开集，再取并得到开集 $G$，容量小于 $\varepsilon$。在 $G^c$ 上，$d=v-w$ 相对连续。对每个 $x\in G^c$ 且 $|d(x)|>t$，可取开球 $V_x\ni x$，使得 $|d(y)|>t/2$ 对每个 $y\in V_x\setminus G$ 成立。由于 $d=0$ 几乎处处，每个 $V_x\setminus G$ 都零测。令 $V=\bigcup_x V_x$。Euclidean 空间有可数基，故从这些开球中可取一个可数子覆盖仍覆盖 $V$，得到 $|V\setminus G|=0$。

超阈集 $\{|v-w|>t\}$ 包含于 $G\cup V$，由上面的开集等式，其容量至多 $\operatorname{Cap}_p(G)<\varepsilon$。任意缩小 $\varepsilon$，可知超阈集容量为零。对 $t=1,1/2,\ldots$ 的超阈集取可数并，即得到结论。$\square$

例如 $p\le n$ 时，单点及可数集合都有零容量，故在这些点上改值后仍可有准连续代表。若 $p>n$，定理 1.3 给出每个非空集合的容量都有同一个正下界。于是可以从准连续定义中取一组容量低于这个界的异常开集，此时它只能为空。这个指数范围内，准连续代表就是通常的连续代表。

## 2.4 用能量估计准连续值的超阈集

**定理 2.4（超阈集的容量界）。** 若 $\widetilde u$ 是 $u\in W^{1,p}$ 的准连续代表，$t>0$，则

$$
\operatorname{Cap}_p(\{x:|\widetilde u(x)|>t\})\le t^{-p}\|u\|_{1,p}^p.
$$

**证明。** 令 $A=\{|\widetilde u|>t\}$。给定 $\varepsilon>0$，取开集 $G$ 使 $\operatorname{Cap}_p(G)<\varepsilon$，且 $\widetilde u$ 在余集相对连续。因此可取开集 $V$，使 $A\setminus G=V\setminus G$，例如对 $A\setminus G$ 每点选一个在 $G^c$ 上仍满足阈值条件的开球并取并。取对 $G$ 可行的非负函数 $w$，能量小于 $2\varepsilon$。令 $z=\max\{|u|/t,w\}$。在 $G$ 中，$z\ge1$ 几乎处处。在 $V\setminus G$ 中，由 $u=\widetilde u$ 几乎处处也有 $z\ge1$ 几乎处处。因此 $z$ 在 $A$ 的开邻域 $G\cup V$ 上可行。引理 1.1 给出

$$
\operatorname{Cap}_p(A)\le\mathcal E_p(z)\le t^{-p}\|u\|_{1,p}^p+2\varepsilon.
$$

让 $\varepsilon$ 趋零，得到结论。$\square$

例如若 $p>n$ 且 $c_{n,p}$ 为定理 1.3 的点容量下界，则只要超阈集非空，其容量就不小于 $c_{n,p}$。因此准连续值满足 $\|\widetilde u\|_\infty\le c_{n,p}^{-1/p}\|u\|_{1,p}$。在较低的指数范围，定理 2.4 仍能控制高值发生集合的容量。

## 习题

<div data-mb-exercise="sobcap-02-dense-modification">

**2.1　修改稠密点集以后。** 当 $n\ge2$、$1<p\le n$ 时，设 $D=\mathbb Q^n$。证明 $\mathbf1_D$ 是零 Sobolev 函数的准连续代表，但在每个点都不连续。再解释 $p>n$ 时为什么在单点把零函数改值也不能保持准连续。

</div>

<div data-mb-exercise="sobcap-02-fill-hole">

**2.2　填上开集中的点洞。** 设 $G=B_2\setminus\{0\}$、$V=B_1$。证明 $\operatorname{Cap}_p(G)=\operatorname{Cap}_p(B_2)$，并说明为什么这在单点自身有正容量的指数下仍成立。

</div>

<div data-mb-exercise="sobcap-02-tail-bound">

**2.3　给逼近列一个明确的尾界。** 若光滑函数 $u_j$ 满足 $\|u_{j+1}-u_j\|_{1,p}\le2^{-3j}$，令 $G_m=\bigcup_{j\ge m}\{|u_{j+1}-u_j|>2^{-j}\}$。求 $\operatorname{Cap}_p(G_m)$ 的几何级数上界，并估计在 $G_m$ 外 $|u_k-u_m|$（$k\ge m$）。

</div>

<div data-mb-exercise="sobcap-02-subsequence-convergence">

**2.4　强收敛列的准处处子列。** 设 $u_j\to u$ 于 $W^{1,p}(\mathbb R^n)$，并为所有项和极限选择准连续代表。证明存在子列，使这些代表逐点收敛于 $u$ 的代表，且仅需排除一个容量为零的集合。

</div>

<div data-mb-exercise="sobcap-02-uniform-versus-energy">

**2.5　能量收敛何时迫使一致收敛。** 证明当 $p>n$ 时，$u_j\to u$ 于 $W^{1,p}$ 使其准连续代表在全空间一致收敛。若 $n\ge2$ 且 $1<p\le n$，用第一章的原点截断给出能量趋零而最大值恒为一的连续序列。

</div>
