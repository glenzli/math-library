# 第二十四章　图形 Lasso 的协方差盒与精确分块

多支仪表同时读数时，样本协方差里一条大边，不一定意味着控制其他仪表后还存在直接联系。若仪表比观测次数还多，连整张样本协方差的逆都可能不存在。本章先用惩罚后的高斯似然估精度矩阵，再寻找一个看似相反的解释：找一张离样本协方差不太远、行列式尽量大的正定矩阵。两种解释给出精确的分块规则，但并不允许用原始协方差阈值逐条替代条件关系。

## 24.1　样本矩阵可以奇异，估计矩阵仍然正定

设 $S\succeq0$ 是 $d$ 维样本协方差，$S_{ii}>0$ 对每个 $i$ 成立。根据[第十四章](14_gaussian_precision_and_partial_correlation.md)，高斯模型中精度矩阵的非零非对角元编码给定其余变量时的联系。取 $\lambda>0$，定义
$$
\widehat\Theta=\mathop{\arg\min}_{\Theta=\Theta^\top\succ0}
\left\{\operatorname{tr}(S\Theta)-\log\det\Theta
+\lambda\sum_{i\ne j}|\Theta_{ij}|\right\}.
\tag{24.1}
$$
这里对角元不惩罚；每个非对角条目按有序下标计入，因此对称位置出现两次。迹配对也按同一约定计算。

**定理 24.1（唯一最优解与协方差盒）。** (24.1) 存在唯一解。其逆 $\widehat W=\widehat\Theta^{-1}$ 是下式的唯一最优解：
$$
\mathop{\arg\max}_{W=W^\top\succ0}
\left\{\log\det W:\ W_{ii}=S_{ii},\quad |W_{ij}-S_{ij}|\le\lambda\ (i\ne j)\right\}.
\tag{24.2}
$$
最优条件可以逐项写成 $\widehat W=S+\lambda Z$，其中 $Z$ 对称、$Z_{ii}=0$，且
$$
Z_{ij}=\operatorname{sign}(\widehat\Theta_{ij})\ \text{若 }\widehat\Theta_{ij}\ne0,
\qquad |Z_{ij}|\le1\ \text{若 }\widehat\Theta_{ij}=0.
\tag{24.3}
$$

**证明。** 先取 $W_\delta=(1-\delta)S+\delta\operatorname{diag}(S)$，其中 $\operatorname{diag}(S)$ 指只保留对角线的矩阵。只要正的 $\delta$ 足够小，$W_\delta$ 正定且落在 (24.2) 的盒内。对任意盒内 $W$，条目约束给 $\operatorname{tr}(W\Theta)\le\operatorname{tr}(S\Theta)+\lambda\sum_{i\ne j}|\Theta_{ij}|$。取 $W_\delta$，设它的最小特征值为 $c>0$，于是 (24.1) 的目标值至少是 $\sum_j(c\theta_j-\log\theta_j)$，其中 $\theta_j$ 是 $\Theta$ 的特征值。单项在 $\theta_j\downarrow0$ 或 $\theta_j\uparrow\infty$ 时都发散，且全局有下界，所以任意非空有界目标子水平集的特征值均留在某个紧正区间内，目标最小值存在。$-\log\det$ 的二阶型 $\operatorname{tr}(\Theta^{-1}D\Theta^{-1}D)$ 对非零对称 $D$ 严格为正，故解唯一。

一阶最优条件是 $0=S-\widehat\Theta^{-1}+\lambda Z$，绝对值项的次梯度正是 (24.3)；反过来满足它的点因凸性也最优。盒内任一 $W$ 给出的目标下界 $\operatorname{tr}(W\Theta)-\log\det\Theta$ 以 $\Theta=W^{-1}$ 最小，值为 $d+\log\det W$。在 $\widehat W=\widehat\Theta^{-1}$ 时，(24.3) 让迹不等式取等，这个下界便达到原最优值。因此 $\widehat W$ 解决 (24.2)，严格凹性又保证其唯一。

这份对偶解释固定了每个变量的样本方差（对角元），允许非对角协方差在宽度 $\lambda$ 的盒内改变。所谓盒只是约束，还需整体正定；不能各条元素独立寻找最大对偶值。

## 24.2　阈值判准的是块，不是每一条边

在所有坐标上构造无向图 $G_\lambda$，当 $i\ne j$ 且 $|S_{ij}|>\lambda$ 时连边。将 $\widehat\Theta$ 的非零非对角元也视为一张图。

**定理 24.2（两张图的连通分量一致）。** 估计精度图恰与 $G_\lambda$ 具有相同的连通分量。因而可以先对样本协方差做阈值并求连通分量，再仅在各块内求解 (24.1)。

**证明。** 先按 $G_\lambda$ 的分量分块，各块独立求图形 Lasso，拼成分块对角的 $\Theta$，它的逆 $W$ 也分块对角。在跨块位置 $\Theta_{ij}=W_{ij}=0$，令 $Z_{ij}=-S_{ij}/\lambda$；由分块定义其绝对值至多一，所以块内、块外同时满足 (24.3)，拼接解就是全局解。反向，若按 $\widehat\Theta$ 的连通分量分块，$\widehat W$ 也没有跨块条目，(24.3) 迫使跨块 $|S_{ij}|\le\lambda$。所以 $G_\lambda$ 不会把两个精度分量连起来。两个分块互相细化，必定相同。

注意阈值是严格大于 $\lambda$ 才连边，恰好等于阈值的协方差允许落在块与块之间。把 $\lambda$ 增大，阈值图的分量只会拆开，从而精度图分块也有这种单调性；这不证明块内每一条精度边都沿整个惩罚路径单调。下一章将从[逐列反解与误差](25_clime_precision_error_and_support.md)出发，另行处理单条边能否被识别。

## 习题

<div data-mb-exercise="ch24-ex01">

令 $d=2$、$S_{11}=S_{22}=1$、$S_{12}=s\in[-1,1]$。求 (24.2) 的 $\widehat W_{12}$；若该值非零，说明估计精度的非对角符号。

</div>

<div data-mb-exercise="ch24-ex02">

若 $S$ 的四项都是一，取 $\lambda=1/4$ 求 $\widehat\Theta$。把惩罚降到零会发生什么？

</div>

<div data-mb-exercise="ch24-ex03">

令 $\lambda=0.1$，$S$ 的对角为一，非对角为 $S_{12}=S_{23}=0.5,\ S_{13}=-0.02$。检验对角为一、非对角为 $W_{12}=W_{23}=0.4,\ W_{13}=0.08$ 的候选对偶矩阵是否最优。比较阈值图和精度图。

</div>

<div data-mb-exercise="ch24-ex04">

若某个 $S_{ii}=0$，说明即使 $\lambda>0$，(24.1) 的目标也可以无下界。指出哪里用到了不惩罚对角线的约定。

</div>

<div data-mb-exercise="ch24-ex05">

若 $|S_{ij}|\le\lambda$ 对每个 $i\ne j$ 成立，求 $\widehat\Theta$；如果某个 $|S_{ij}|$ 恰等于 $\lambda$，对应精度条目是否必为非零？

</div>

## 延伸阅读

[Friedman、Hastie 与 Tibshirani 的图形 Lasso 论文](https://doi.org/10.1093/biostatistics/kxm045) 讨论稀疏逆协方差估计；[Mazumder 与 Hastie](https://arxiv.org/abs/1108.3829) 给出精确连通分量筛选。此处明确采用不惩罚对角线的目标。
