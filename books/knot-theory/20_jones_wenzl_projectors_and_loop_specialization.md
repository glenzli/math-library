# 第二十章　怎样扣掉所有横弧，留下能重复使用的一块图

在图代数中，只取单位图并不能隔离直通部分；一条横弧接到单位图上仍然保留。真正想找的是一个单位图系数为一的修正，使任何相邻横弧从上、下接入都会被抵消。这个修正由少股的版本递推产生，分母恰是前一级闭迹。由此既能算出头几个幂等元，又能看出为什么有些圆权重允许继续递推，有些到了某一级就不再允许除法。

## 20.1　消去少数横弧，就消去了整个理想

沿用[第十九章](19_temperley_lieb_diagram_basis_and_closure_trace.md)的图基、单位系数 $\varepsilon_n$ 和闭迹 $\operatorname{Tr}_n$，现在把系数域取为 $\mathbb Q(\delta)$。对 $n\ge1$，称 $P_n$ 为本章的 **Jones–Wenzl 幂等元**，若
$$
\varepsilon_n(P_n)=1,\qquad
P_ne_i=e_iP_n=0\quad (1\le i<n).
\tag{20.1}
$$
另取 $P_0=I_0$。在这个系数域中 $\delta$ 可逆，非单位图都可用左边相邻横弧相乘后除以 $\delta$ 来写，也可从右边写，所以式（20.1）两侧消去的是整个 $J_n$。

**引理 20.1（唯一性和消去子空间）。** 若式（20.1）的解存在，则它唯一，且满足 $P_n^2=P_n$。更一般地，若一个图的线性组合 $D$ 两侧均消去 $J_n$，则 $D=\varepsilon_n(D)P_n$。

**证明。** $P_n-I_n$ 属于 $J_n$，所以 $P_n(P_n-I_n)=0$，得到幂等性。若 $D$ 两侧消去 $J_n$，由 $D(P_n-I_n)=0$ 得 $DP_n=D$；又 $D-\varepsilon_n(D)I_n\in J_n$，故 $DP_n=\varepsilon_n(D)P_n$。取 $D$ 为另一解，得唯一性。这个论证没有把“一侧可消去某个生成元”误作“两侧可消去全部图”。

## 20.2　加一条股以后，究竟需要减去什么

记
$$
\Delta_n=\operatorname{Tr}_n(P_n),\qquad
E_n=P_n\otimes I_1,\qquad F_n=E_ne_nE_n\in TL_{n+1}.
$$
$E_n$ 的单位系数为一，且消去前 $n-1$ 种横弧，但一般不消去刚出现的 $e_n$。修正必须保留单位系数，同时在乘 $e_n$ 后刚好抵消 $E_n$ 所留下的项。

**定理 20.2（递推与闭迹）。** 在 $\mathbb Q(\delta)$ 上，所有 $P_n$ 都存在，且
$$
P_{n+1}=E_n-\frac{\Delta_{n-1}}{\Delta_n}F_n,\qquad
\Delta_{n+1}=\delta\Delta_n-\Delta_{n-1},
\qquad \Delta_0=1,\quad\Delta_1=\delta .
\tag{20.2}
$$

**证明。** $P_0,P_1$ 是各自的单位图，初值成立。假设前两级已构造且 $\Delta_n,\Delta_{n-1}$ 非零。先将 $P_n$ 部分闭合：对 $i\le n-2$ 的 $e_i$，它在 $TL_n$ 中只多一条右侧竖线，由式（19.1），$\partial_n(P_n)$ 仍从两侧消去这些横弧。引理 20.1 说明它是 $P_{n-1}$ 的倍数；对两边取总闭迹便得
$$
\partial_n(P_n)=\frac{\Delta_n}{\Delta_{n-1}}P_{n-1}.
\tag{20.3}
$$
这里未归一闭迹很重要：再闭合其它股得到的就是原先的总闭迹，没有额外的归一因子。

接下来检查三块图的接线：
$$
e_nE_ne_n=\bigl(\partial_n(P_n)\otimes I_2\bigr)e_n.
\tag{20.4}
$$
对 $P_n$ 的任一基图观察最右两列：上层 $e_n$ 的下横弧把中层第 $n$ 个上端接到新增的第 $n+1$ 根竖线，该竖线的下端又经下层 $e_n$ 的上横弧返回中层第 $n$ 个下端。这就是在中层基图中部分闭合第 $n$ 股；剩余最外的上横弧与下横弧是右侧的一个 $e_n$。所有内部圆仍用同样的 $\delta$ 因子。故对整个线性组合亦成立。

记 $r_n=\Delta_n/\Delta_{n-1}$ 和 $U=P_{n-1}\otimes I_2$。$U$ 与 $e_n$ 操作的是不相交的股，故可交换。又 $U E_n=E_n U=E_n$：把前 $n-1$ 股上的 $P_{n-1}-I_{n-1}$ 添直股进入 $TL_n$ 后，它还是单位系数为零的组合，被 $P_n$ 从两侧消去。式（20.3）和（20.4）给出
$$
e_nF_n=r_n e_nE_n,\qquad F_ne_n=r_n E_ne_n.
$$
因此 $E_n-r_n^{-1}F_n$ 从两侧消去 $e_n$。它也消去旧的 $e_i$（$i<n$），因为左右最外层都有 $E_n$；$F_n$ 含横弧因子所以单位系数为零。由引理，所得到的组合就是 $P_{n+1}$。

最后用第十九章的迹公式与循环保迹，
$$
\operatorname{Tr}_{n+1}(E_n)=\delta\Delta_n,\qquad
\operatorname{Tr}_{n+1}(F_n)=\operatorname{Tr}_{n+1}(E_n^2e_n)
=\operatorname{Tr}_{n+1}(E_ne_n)=\Delta_n .
$$
故迹按式（20.2）递推。由初值和此递推，$\Delta_j$ 是次数 $j$ 的首一多项式，特别地在 $\mathbb Q(\delta)$ 中都不为零，这正补齐了归纳里允许除法的条件。递推的原始来源可参看 [Wenzl 的论文 On Sequences of Projections](https://mathreports.ca/article/on-sequences-of-projections/)；这里用闭迹与图接线核对比例。

## 20.3　代入数值时，要看哪一级的分母先为零

头几个读数为 $\Delta_2=\delta^2-1$、$\Delta_3=\delta^3-2\delta$，并且 $P_2=I_2-\delta^{-1}e_1$。当 $\delta=2\cos\theta$ 且 $0<\theta<\pi$，用 $\sin((n+2)\theta)=2\cos\theta\sin((n+1)\theta)-\sin(n\theta)$ 与初值比较，得
$$
\Delta_n(2\cos\theta)=\frac{\sin((n+1)\theta)}{\sin\theta}.
\tag{20.5}
$$
若取 $\theta=\pi/(m+1)$，$m\ge1$，则 $\Delta_m$ 首次为零；$P_m$ 可以用前面非零的分母得到，在该点仍然幂等，但闭迹为零。直接套式（20.2）求 $P_{m+1}$ 已经不合法。仅见分母为零不能自动断言任何专门化办法都失败；若要排除解，应回到式（20.1）。例如 $\delta=0$ 时二股上任一单位系数为一的图都形如 $I_2+ae_1$，而 $(I_2+ae_1)e_1=e_1$ 在专门化的图基中非零，因而确实不存在 $P_2$。这把“闭迹为零”和“某一级没有满足原条件的图”区分开来。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 由二股关系独立求 $P_2$，核对它的幂等性、闭迹以及 $\partial_2(P_2)$，与式（20.3）比较。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 把 $P_3$ 写成 $I_3+a e_1+b e_2+c e_1e_2+d e_2e_1$，从两侧的消去条件求四个系数。然后证明在 $\delta=\pm1$ 的图代数里不存在满足式（20.1）的 $P_3$。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 记 $R_{n+1}=r_n^{-1}F_n$。证明 $R_{n+1}$ 幂等，且与 $P_{n+1}$ 的两种次序的乘积都为零。计算 $\operatorname{Tr}_{n+1}(R_{n+1})$。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 算出 $\Delta_4$，再对 $\delta=2$ 和 $\delta=-2$ 分别求通项。说明在这两个专门化下式（20.2）的分母会不会消失。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 取 $\theta=\pi/5$、$\delta=2\cos\theta$。找出首次为零的 $\Delta_n$，指出递推中最后可直接求得的 $P_n$ 及它的闭迹，并说明它为什么仍是非零图。

</div>
