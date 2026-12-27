# #h-036d5deed0e4ae08 零测集与临界点的切片

令 $n\ge2$，$U\subset\mathbb R^n$ 开，$u:U\to\mathbb R$ 为 $L$-Lipschitz 函数。记 $E_t=E\cap u^{-1}(\{t\})$。切片用归一化的 $\mathcal H^{n-1}$，未必本身就是一张光滑曲面。

引理 #h-ddfbf26a88494963（异常部分在几乎每个高度都无面积）： 若 $E$ 是 Lebesgue 零测集，或由 $u$ 的可微而 $\nabla u=0$ 的点组成，则
$\mathcal H^{n-1}(E_t)=0$ 对几乎所有 $t$ 成立。

**证明。** 可以限制 $E$ 有界，再用可数并恢复一般情况。若 $E$ 为零测集，对于任何小尺度 $\delta$，用以 $E$ 中点为中心的球 $B_{r_i}(x_i)$ 覆盖，$r_i<\delta$，且 $\sum_i r_i^n$ 可以任意小。球内 $E$ 上的高度落在以 $u(x_i)$ 为中心、长 $2Lr_i$ 的区间 $I_i$。每个固定 $t$ 的切片用满足 $t\in I_i$ 的那些球覆盖，得到尺度 $2\delta$ 下的 Hausdorff 成本上界
$$
                    A_\delta(t)=C_n\sum_i r_i^{n-1}1_{I_i}(t).
$$
它是可测函数，且积分不超过 $C_n L\sum_i r_i^n$。取一列尺度及总成本均趋零的覆盖，由尺度成本趋于 Hausdorff 测度，切片面积由 $\liminf A_\delta(t)$ 上界；Fatou 引理使这个上界的积分为零。

若 $E$ 由梯度零的可微点组成，对每个 $\varepsilon>0$，可以在每个中心选择任意小的半径，使 $B_{5r}(x)\subset U$ 且 $|u(y)-u(x)|\le5\varepsilon r$ 对 $y\in B_{5r}(x)$ 成立。选互不交的小球而用五倍球覆盖 $E$，如上一章的降秩证明；此时 $\sum_i r_i^n$ 有一个与尺度无关的界。选五倍球的成本上界，高度区间长度至多 $10\varepsilon r_i$；所以 $\int A_\delta\le C\varepsilon$。令尺度趋零，得到一个上界函数，其积分至多 $C\varepsilon$；再对一列 $\varepsilon\downarrow0$ 取这些可测上界的下确界，切片面积只能在零测高度集上非零。$\square$

这不是 Sard 定理：证明不需要临界值集合为零测，只需要在几乎每个高度，临界点所占的该维数面积为零。整张平台落在单个高度，本来也不该给高度积分加入一段正长度。
